# -*- coding: utf-8 -*-
"""
gen_aE37_cert.py — 37a1 系数表的可外部复算证书
================================================

E : y^2 + y = x^3 - x          [a1,a2,a3,a4,a6] = [0,0,1,-1,0]
N = 37, eps = -1, rank 1, 记号 37a1

与 `gen_aE389_cert.py` 同一套方法，曲线与规模不同：
  · 素数层：138 个好素数 → 这里 24 个好素数（p ≤ 100，p ≠ 37）
  · 导子处 p = 37：切锥判据（f''(x₀)/2 = 3x₀ + a₂ = 3x₀，因 a₂ = 0）
  · 合数层：Hecke 递推，n ≤ 100
  · Lean 表：BSD/aE_table.lean（`aE_raw : Nat -> Int`，101 项）

三条独立路径与 389a1 完全一致：legendre（二次特征求和）、ytable（y-解数计数表）、
可选 pari（ellcard）。前两条必须逐项相等。

## 用法

  python gen_aE37_cert.py --emit         # 写 aE37_cert.json / .csv / SHA256SUMS
  python gen_aE37_cert.py --verify       # 重算并与证书比对（不改文件）
  python gen_aE37_cert.py --check-lean   # 另加：解析 Lean 表逐项比对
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
GENERATOR = "gen_aE37_cert.py v1.0"
LABEL = "37a1"
AINVS = (0, 0, 1, -1, 0)
NCOND = 37
NMAX = 100

HERE = os.path.dirname(os.path.abspath(__file__))
CERT_JSON = os.path.join(HERE, "aE37_cert.json")
CERT_CSV = os.path.join(HERE, "aE37_cert.csv")
LEAN_TABLE = os.path.join(HERE, "..", "BSD", "aE_table.lean")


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
    """f(x) = x³ + a2·x² + a4·x + a6 (mod p)；曲线是 y²+y = f(x)。"""
    _, a2, _, a4, a6 = AINVS
    return (x * x * x + a2 * x * x + a4 * x + a6) % p


def ap_legendre(p):
    """a_p = -Σ_x χ(4f(x)+a₃²)，χ(0)=0；p=2 单独穷举。"""
    a3 = AINVS[2]
    if p == 2:
        tot = 0
        for x in range(2):
            R = f_of_x(x, 2)
            for y in range(2):
                if (y * y + a3 * y - R) % 2 == 0:
                    tot += 1
        return 2 - tot
    s = 0
    e = (p - 1) // 2
    for x in range(p):
        d = (4 * f_of_x(x, p) + a3 * a3) % p
        if d == 0:
            continue
        s += 1 if pow(d, e, p) == 1 else -1
    return -s


def ap_ytable(p):
    """预数 #{y : y²+a₃y ≡ R}，再对 x 求和。"""
    a3 = AINVS[2]
    cnt = [0] * p
    for y in range(p):
        cnt[(y * y + a3 * y) % p] += 1
    total = 0
    for x in range(p):
        total += cnt[f_of_x(x, p)]
    return p - total


GP = shutil.which("gp")


def ap_pari_batch(primes):
    if not GP or not primes:
        return None
    a1, a2, a3, a4, a6 = AINVS
    code = [f"print(ellcard(ellinit([{a1},{a2},{a3},{a4},{a6}],{p})));" for p in primes]
    code.append("quit;")
    try:
        r = subprocess.run([GP, "-q"], input="\n".join(code) + "\n",
                           capture_output=True, text=True, timeout=1800)
    except Exception:
        return None
    if r.returncode != 0:
        return None
    vals = [ln.strip() for ln in r.stdout.replace("\r", "").split("\n")
            if ln.strip().lstrip("-").isdigit()]
    if len(vals) != len(primes):
        return None
    return {p: p + 1 - int(ec) for p, ec in zip(primes, vals)}


def ap_conductor(p):
    """p = N：切锥分裂判据。

    奇点：2y+1=0 ⟹ y₀=(p−1)/2；f'(x₀)=3x₀²+2a₂x₀+a₄=0
    切锥：u² = c·v²，c = f''(x₀)/2 = 3x₀ + a₂
    c 是 QR ⟺ split ⟹ a_p = +1；否则 non-split ⟹ a_p = −1。
    """
    a2, a4 = AINVS[1], AINVS[3]
    B = 2 * a2
    disc = (B * B - 12 * a4) % p      # 4a₂² − 12a₄，不可写成常数 4
    r = modsqrt_bruteforce(disc, p)
    if r is None:
        return None
    inv6 = pow(6, -1, p)
    for x0 in (((-B + r) * inv6) % p, ((-B - r) * inv6) % p):
        c = (3 * x0 + a2) % p
        if c == 0:
            continue
        if pow(c, (p - 1) // 2, p) == 1:
            return 1
    return -1


def modsqrt_bruteforce(d, p):
    d %= p
    for x in range(p):
        if x * x % p == d:
            return x
    return None


def build_an(primes, ap, nmax):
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


def sha256_of_an(an, nmax):
    s = ",".join(str(an[n]) for n in range(1, nmax + 1))
    return hashlib.sha256(s.encode()).hexdigest()


def compute(verbose=True):
    t0 = time.time()
    primes = primes_upto(NMAX)
    good = [p for p in primes if p != NCOND]
    res = {"legendre": {}, "ytable": {}, "pari": {}}
    for p in good:
        res["legendre"][p] = ap_legendre(p)
        res["ytable"][p] = ap_ytable(p)
    par = ap_pari_batch(good)
    if par:
        res["pari"] = par
    if verbose:
        print(f"[1/4] {len(good)} 个好素数：legendre + ytable"
              + (" + pari" if par else "（无 gp，跳过 pari 路径）")
              + f"  {time.time() - t0:.1f}s")

    disagree = [(p, res["legendre"][p], res["ytable"][p]) for p in good
                if res["legendre"][p] != res["ytable"][p]]
    if par:
        disagree += [(p, res["legendre"][p], par[p]) for p in good
                     if p in par and res["legendre"][p] != par[p]]
    if disagree:
        print("!! 路径分歧：", disagree[:10])
        return None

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
                      + [f"cone_split@{NCOND}"],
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


def read_lean_table(path):
    if not os.path.exists(path):
        return None
    out = {}
    with open(path, "r", encoding="utf-8", errors="ignore") as f:
        for ln in f:
            ln = ln.strip()
            if not ln.startswith("|") or "=>" not in ln:
                continue
            lhs, rhs = ln[1:].split("=>", 1)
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
            print(f"（跳过 Lean 表比对：找不到 {LEAN_TABLE}——独立运行时属正常）")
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


def write_json(cert):
    with open(CERT_JSON, "w", encoding="utf-8", newline="\n") as f:
        json.dump(cert, f, ensure_ascii=False, indent=1)
        f.write("\n")
    with open(CERT_CSV, "w", encoding="utf-8", newline="\n") as f:
        f.write("n,a_n\n")
        for n in range(1, NMAX + 1):
            f.write(f"{n},{cert['a_n'][n]}\n")
    lines = []
    for fn in (os.path.basename(CERT_JSON), os.path.basename(CERT_CSV)):
        h = hashlib.sha256(open(os.path.join(HERE, fn), "rb").read()).hexdigest()
        lines.append(f"{h}  {fn}")
    with open(os.path.join(HERE, "SHA256SUMS.aE37"), "w", encoding="utf-8", newline="\n") as f:
        f.write("\n".join(lines) + "\n")
    print(f"写 {CERT_JSON}\n写 {CERT_CSV}")


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--emit", action="store_true")
    ap.add_argument("--verify", action="store_true")
    ap.add_argument("--check-lean", action="store_true")
    a = ap.parse_args()
    if not (a.emit or a.verify or a.check_lean):
        ap.print_help()
        return 0

    cert = compute()
    if cert is None:
        print("FAIL: 计算阶段不一致")
        return 2

    ok = True
    if a.verify or a.check_lean:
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
            print("!! 素数层与证书不符")
            ok = False
        else:
            print(f"VERIFY OK：{len(cert['primes'])} 个素数条目一致")
        ok = compare_with_lean(cert) and ok

    if a.emit:
        write_json(cert)

    return 0 if ok else 3


if __name__ == "__main__":
    sys.exit(main())
