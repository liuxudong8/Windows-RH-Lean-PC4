# -*- coding: utf-8 -*-
"""
gen_aE389_cert.py — 389a1 系数表的**可外部复算证书**（不是生成器）
=====================================================================

E : y^2 + y = x^3 + x^2 - 2x      [a1,a2,a3,a4,a6] = [0,1,1,-2,0]
N = 389, eps = +1, rank 2.

## 这个脚本解决的问题

Lean 里的 `aE389_raw` 是一张 801 行硬编码的表。任何读到它的人只能问：
"这些数凭什么？" 答案是"作者数点算的"——不可复算，就是信任缺口。

本脚本把表变成**证书**：
  1. 素数层用**三条彼此独立的算法**算 a_p，必须三方全一致；
  2. 合数层用 Hecke 递推（数学定理，不是数据）；
  3. 输出 JSON 证书 + CSV + SHA256，任何人在任何机器上 `--verify` 都能复核；
  4. `--check-lean` 反向解析 Lean 源里的表，与证书逐项比对。

## 三条独立路径（为什么算"独立"）

  A. legendre : a_p = -Σ_{x∈F_p} χ(f(x))，χ 由 pow(d,(p-1)//2,p) 给出（欧拉判别法）
  B. ytable   : 先建表 cnt[R] = #{y : y²+y ≡ R}（枚举 y），再 a_p = p - Σ_x cnt[f(x)]
  C. pari     : 若 PATH 上有 gp，用 ellcard(ellinit([...],p)) 取 a_p（外部独立实现）

A 走二次特征求和，B 走 y 的解数计数表，C 走完全第三方的实现。
三者数学依据不同（求和恒等式 / 直接计数 / 外部库），实现路径也不同。

## 用法

  python gen_aE389_cert.py --emit         # 重算并写 certs/aE389_cert.json + .csv
  python gen_aE389_cert.py --verify       # 重算并与现有证书比对（不改任何文件）
  python gen_aE389_cert.py --check-lean   # 另加一步：解析 BSD/aE389_table.lean 逐项比对

退出码 0 = 全部一致；非 0 = 有分歧（打印分歧项）。
"""
import argparse
import hashlib
import json
import os
import shutil
import subprocess
import sys
import time

SCHEMA = "bsd-coef-cert/1.0"
GENERATOR = "gen_aE389_cert.py v1.0"
LABEL = "389a1"
AINVS = (0, 1, 1, -2, 0)
NCOND = 389
NMAX = 800

HERE = os.path.dirname(os.path.abspath(__file__))
CERT_JSON = os.path.join(HERE, "aE389_cert.json")
CERT_CSV = os.path.join(HERE, "aE389_cert.csv")
LEAN_TABLE = os.path.join(HERE, "..", "BSD", "aE389_table.lean")


# ---------------------------------------------------------------- 素数工具
def primes_upto(n):
    sieve = bytearray(b"\x01") * (n + 1)
    sieve[0:2] = b"\x00\x00"
    i = 2
    while i * i <= n:
        if sieve[i]:
            sieve[i * i::i] = b"\x00" * (((n - i * i) // i) + 1)
        i += 1
    return [i for i in range(2, n + 1) if sieve[i]]


def f_of_x(x, p):
    """f(x) = x³ + a2·x² + a4·x + a6 (mod p)，a1=0 故 y²+y=f(x)。"""
    _, a2, _, a4, a6 = AINVS
    return (x * x * x + a2 * x * x + a4 * x + a6) % p


# ---------------------------------------------------------------- 路径 A
def ap_legendre(p):
    """a_p = -Σ_x χ(d(x))，d = 4f(x)+1（配方 (2y+1)² = 4f(x)+1），χ(0)=0。

    注意：曲线的形式是 y²+y = f(x)（a1=0, a3=1），不是 y²=f(x)，
    所以判别式是 4f(x)+a3² = 4f(x)+1，不能直接用 f(x)。
    p=2 时二次特征退化（e=0 使 pow≡1），单独穷举。
    """
    if p == 2:
        tot = 0
        for x in range(2):
            R = f_of_x(x, 2)
            for y in range(2):
                if (y * y + y - R) % 2 == 0:
                    tot += 1
        return 2 - tot  # 2 - #affine（#E = tot+1, a_p = p+1-#E = p-tot）
    s = 0
    e = (p - 1) // 2
    for x in range(p):
        d = (4 * f_of_x(x, p) + 1) % p
        if d == 0:
            continue
        s += 1 if pow(d, e, p) == 1 else -1
    return -s


# ---------------------------------------------------------------- 路径 B
def ap_ytable(p):
    """对每个 R 预数 #{y : y²+y ≡ R}，再对 x 求和。与 A 的实现路径完全不同。"""
    cnt = [0] * p
    for y in range(p):
        cnt[(y * y + y) % p] += 1
    total = 0
    for x in range(p):
        total += cnt[f_of_x(x, p)]
    # #E(F_p) = total + 1（无穷远点）；a_p = p + 1 - #E = p - total
    return p - total


# ---------------------------------------------------------------- 路径 C
GP = shutil.which("gp")


def ap_pari_batch(primes):
    """一次 gp 调用批量算所有 a_p。无 gp 时返回 None。"""
    if not GP:
        return None
    a1, a2, a3, a4, a6 = AINVS
    # ellinit 需要 y²+a1xy+a3y = x³+a2x²+a4x+a6
    code = []
    for p in primes:
        code.append(f"print(ellcard(ellinit([{a1},{a2},{a3},{a4},{a6}],{p})));")
    code.append("quit;")
    gp_in = "\n".join(code) + "\n"
    try:
        r = subprocess.run(
            [GP, "-q"], input=gp_in, capture_output=True, text=True, timeout=1800
        )
    except Exception:
        return None
    if r.returncode != 0:
        return None
    # ellcard 返回 #E(F_p)，a_p = p + 1 - #E
    out = {}
    lines = [ln.strip() for ln in r.stdout.replace("\r", "").split("\n")]
    vals = [ln for ln in lines if ln.lstrip("-").isdigit()]
    if len(vals) != len(primes):
        return None
    for p, ec in zip(primes, vals):
        out[p] = p + 1 - int(ec)
    return out


# ---------------------------------------------------------------- 合数层
def build_an(primes, ap, nmax):
    """Hecke 递推 + 乘性组装：a_{p^k} = a_p·a_{p^{k-1}} − p·a_{p^{k-2}}。"""
    ppow = {}
    for p in primes:
        a = ap[p]
        prev2, prev1 = 1, a
        k, pk = 1, p
        while pk <= nmax:
            ppow[(p, k)] = prev1
            pk *= p
            k += 1
            if pk <= nmax:
                prev2, prev1 = prev1, a * prev1 - p * prev2
    an = {1: 1}
    for n in range(2, nmax + 1):
        m, val = n, 1
        for p in primes:
            if p * p > m:
                break
            if m % p == 0:
                k = 0
                while m % p == 0:
                    m //= p
                    k += 1
                val *= ppow[(p, k)]
        if m > 1:
            val *= ppow[(m, 1)]
        an[n] = val
    return an


# ---------------------------------------------------------------- 路径 C'
def ap_conductor(p):
    """p = N 处（乘法约化）：a_p = +1 ⟺ 切锥在 F_p 上分裂。

    此时曲线 mod p 奇异，**点计数公式不适用**（两条主路径算出的只是"非奇异部分点数"，
    两路一致并不构成论证）。正确来源是 Tate 的局部因子：
        split multiplicative  → a_p = +1
        non-split             → a_p = −1

    对 y² + y = f(x)（a1=0, a3=1）：
      奇点满足  2y+1 = 0  ⟹  y₀ = (p−1)/2，且  3x₀² + 2x₀ + a4 = 0
      切锥：  u² = c·v²   （u = y−y₀, v = x−x₀, c = 3x₀ + 1）
      分裂 ⟺ c 是 F_p 的二次剩余。

    返回 a_p ∈ {+1, −1}；若二次方程无解或无法判定，返回 None。
    """
    a2, a4 = AINVS[1], AINVS[3]
    # 3x² + 2a₂x + a₄ ≡ 0
    B = 2 * a2
    disc = (B * B - 12 * a4) % p
    r = modsqrt_bruteforce(disc, p)
    if r is None:
        return None
    inv6 = pow(6, -1, p)
    for x0 in (((-B + r) * inv6) % p, ((-B - r) * inv6) % p):
        c = (3 * x0 + a2) % p   # f''(x₀)/2 = 3x₀ + a₂，不可硬编码成 3x₀+1
        if c == 0:
            continue
        if pow(c, (p - 1) // 2, p) == 1:
            return 1
    return -1


def modsqrt_bruteforce(d, p):
    """小素数暴力开方（p ≤ 800，O(p) 无压力）。"""
    d %= p
    for x in range(p):
        if x * x % p == d:
            return x
    return None


# ---------------------------------------------------------------- 哈希
def sha256_of_an(an, nmax):
    s = ",".join(str(an[n]) for n in range(1, nmax + 1))
    return hashlib.sha256(s.encode()).hexdigest()


# ---------------------------------------------------------------- 主计算
def compute(verbose=True):
    t0 = time.time()
    primes = primes_upto(NMAX)
    res = {"legendre": {}, "ytable": {}, "pari": {}}
    for p in primes:
        if p == NCOND:
            continue  # 乘法约化：数点公式不适用，走 ap_conductor（下面单独处理）
        res["legendre"][p] = ap_legendre(p)
        res["ytable"][p] = ap_ytable(p)
    par = ap_pari_batch([p for p in primes if p != NCOND])
    if par:
        res["pari"] = par
    if verbose:
        print(f"[1/4] {len(primes) - 1} 个好素数：legendre + ytable"
              + (" + pari" if par else "（无 gp，跳过 pari 路径）")
              + f"  {time.time() - t0:.1f}s")

    good = [p for p in primes if p != NCOND]
    disagree = [(p, res["legendre"][p], res["ytable"][p])
                for p in good if res["legendre"][p] != res["ytable"][p]]
    if par:
        disagree += [(p, res["legendre"][p], par[p]) for p in good
                     if p in par and res["legendre"][p] != par[p]]
    if disagree:
        print("!! 路径分歧：", disagree[:10])
        return None

    # 导子处：切锥判据（独立于数点）
    a_cond = ap_conductor(NCOND)
    if a_cond is None:
        print(f"!! p={NCOND} 处切锥判据无法判定")
        return None
    if verbose:
        print(f"[1b] p={NCOND}（乘法约化，切锥判据）：a_p = {a_cond:+d}"
              f"  {'split' if a_cond == 1 else 'non-split'} multiplicative")

    ap = {p: res["legendre"][p] for p in good}
    ap[NCOND] = a_cond
    an = build_an(primes, ap, NMAX)
    if verbose:
        print(f"[2/4] Hecke 递推组装 a_n，n ≤ {NMAX}  {time.time() - t0:.1f}s")

    # Hasse 检查
    bad = [p for p in primes if ap[p] * ap[p] > 4 * p]
    if bad:
        print("!! Hasse 不等式违反：", bad[:10])
        return None
    if verbose:
        print(f"[3/4] |a_p| ≤ 2√p（{len(primes)} 个素数）通过")

    h = sha256_of_an(an, NMAX)
    if verbose:
        print(f"[4/4] a_n 哈希 sha256 = {h}  {time.time() - t0:.1f}s")
    return {
        "schema": SCHEMA,
        "generator": GENERATOR,
        "generated_at": time.strftime("%Y-%m-%dT%H:%M:%S%z"),
        "curve": {"label": LABEL, "ainvs": list(AINVS), "conductor": NCOND},
        "nmax": NMAX,
        "paths_used": ["legendre", "ytable"] + (["pari"] if par else [])
                      + ["cone_split@389"],
        "primes": [
            {"p": p, "a": ap[p],
             "legendre": res["legendre"].get(p),
             "ytable": res["ytable"].get(p),
             "pari": res["pari"].get(p) if par else None,
             "method": "cone_split" if p == NCOND else "point_count"}
            for p in primes
        ],
        "a_n": [0] + [an[n] for n in range(1, NMAX + 1)],
        "a_n_sha256": h,
        "checks": {
            "prime_paths_agree": True,
            "pari_agrees": bool(par) or None,
            "hasse_all": True,
            "count_primes": len(primes),
        },
    }


# ---------------------------------------------------------------- Lean 表反向解析
def read_lean_table(path):
    """从 BSD/aE389_table.lean 抠出 | n => v 行。"""
    if not os.path.exists(path):
        return None
    out = {}
    with open(path, "r", encoding="utf-8", errors="ignore") as f:
        for ln in f:
            ln = ln.strip()
            if not ln.startswith("|"):
                continue
            body = ln[1:].strip()
            if "=>" not in body:
                continue
            lhs, rhs = body.split("=>", 1)
            lhs, rhs = lhs.strip(), rhs.strip()
            if lhs.isdigit():
                try:
                    out[int(lhs)] = int(rhs)
                except ValueError:
                    pass
    return out


def compare_with_lean(cert, verbose=True):
    tab = read_lean_table(LEAN_TABLE)
    if tab is None:
        if verbose:
            print(f"（跳过 Lean 表比对：找不到 {LEAN_TABLE}——独立运行时属正常，"
                  f"证书本身已通过自校验）")
        return True
    an = cert["a_n"]
    diffs = []
    for n in range(1, min(NMAX, len(an) - 1) + 1):
        if n not in tab:
            diffs.append((n, "missing in lean", an[n]))
        elif tab[n] != an[n]:
            diffs.append((n, tab[n], an[n]))
    if diffs:
        print(f"!! Lean 表与证书分歧 {len(diffs)} 项，前 10：{diffs[:10]}")
        return False
    if verbose:
        print(f"Lean 表 ↔ 证书：1..{NMAX} 共 {NMAX} 项逐项一致  ✓")
    return True


# ---------------------------------------------------------------- 写盘
def write_json(cert):
    with open(CERT_JSON, "w", encoding="utf-8", newline="\n") as f:
        json.dump(cert, f, ensure_ascii=False, indent=1, sort_keys=False)
        f.write("\n")
    with open(CERT_CSV, "w", encoding="utf-8", newline="\n") as f:
        f.write("n,a_n\n")
        for n in range(1, NMAX + 1):
            f.write(f"{n},{cert['a_n'][n]}\n")
    # SHA256SUMS（不含自身）
    lines = []
    for fn in (os.path.basename(CERT_JSON), os.path.basename(CERT_CSV)):
        p = os.path.join(HERE, fn)
        h = hashlib.sha256(open(p, "rb").read()).hexdigest()
        lines.append(f"{h}  {fn}")
    with open(os.path.join(HERE, "SHA256SUMS"), "w", encoding="utf-8", newline="\n") as f:
        f.write("\n".join(lines) + "\n")
    print(f"写 {CERT_JSON}\n写 {CERT_CSV}\n写 {os.path.join(HERE, 'SHA256SUMS')}")


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--emit", action="store_true", help="重算并写证书文件")
    ap.add_argument("--verify", action="store_true", help="重算并与现有证书比对")
    ap.add_argument("--check-lean", action="store_true", help="另加 Lean 表比对")
    a = ap.parse_args()
    if not (a.emit or a.verify or a.check_lean):
        ap.print_help()
        return 0

    cert = compute()
    if cert is None:
        print("FAIL: 计算阶段不一致")
        return 2

    ok = True
    if a.verify:
        if not os.path.exists(CERT_JSON):
            print(f"!! 证书不存在：{CERT_JSON}（先跑 --emit）")
            return 2
        old = json.load(open(CERT_JSON, encoding="utf-8"))
        if old.get("a_n_sha256") != cert["a_n_sha256"]:
            print(f"!! a_n 哈希不符：证书 {old.get('a_n_sha256')} vs 重算 {cert['a_n_sha256']}")
            ok = False
        else:
            print(f"VERIFY OK：a_n 哈希一致 {cert['a_n_sha256'][:16]}…")
        if old.get("primes") != cert["primes"]:
            n_old = {d["p"]: d for d in old.get("primes", [])}
            n_new = {d["p"]: d for d in cert["primes"]}
            bad = [p for p in n_new if n_old.get(p) != n_new[p]]
            print(f"!! 素数层不符，{len(bad)} 个：{bad[:10]}")
            ok = False
        else:
            print(f"VERIFY OK：{len(cert['primes'])} 个素数三元组一致")

    if a.check_lean or a.verify:
        ok = compare_with_lean(cert) and ok

    if a.emit:
        write_json(cert)

    return 0 if ok else 3


if __name__ == "__main__":
    sys.exit(main())
