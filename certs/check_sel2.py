#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""SEL2-389 证书 v0.2：389a1 的 2-Selmer 数据 + 2-cover 四次型的局部可解性见证。

    python certs/check_sel2.py --emit   # 重算并写 certs/SEL2-389.json
    python certs/check_sel2.py          # 只核验：JSON 的 sha256_of_body 必须与本次重算一致

v0.1（已撤）把 389a1 的候选集写成「`d | 2N` 的 8 个 `ℚ*/ℚ*²` 类」。**那是错的**：
`E[2](ℚ) = 0`（389a1 的两分点三次式 `4x³+4x²−8x+1` 无有理根），那套候选集属于
**有有理 2-挠**的曲线（2-同源下降）。`PARI` 自己的口径（`?ell2cover`）是：

    ell2cover(E): returns a basis of the set of every
    locally soluble 2-covers of the curve E. For each cover a pair [R,P]
    is returned where y^2-R(x) is a quartic curve ...

即 2-cover 是**二次四次型** `y² = R(x)`，这一族构成一个 F₂-向量空间，`ell2cover` 给的是**基**。
`#Sel₂ = 2^{#基}`。

本证书做三件事：

1. `#Sel₂(389a1/ℚ)`：两条 PARI 路线互相对表——`ellrank(E,2)` 的第二分量 `s`，
   与 `#ell2cover(E)`（基的个数）；
2. 8 个二次扭 `E^{(d)}`（`d = ±1, ±2, ±389, ±778`）的 `#Sel₂ = 2^{#基}` 与导子；
3. 对记账的全部 2-cover 四次型，在 `∞`、`p = 2`、`p = 389` 三处做**局部可解性见证**：
   给出 `x` 使 `R(x)` 是 `ℚ_p` 的平方（判据：`v_p` 偶 + 单位部 `QR mod p`（`p` 奇）/
   `≡ 1 mod 8`（`p = 2`））。四次型是 PARI 保证「到处局部可解」的，所以这一步同时是
   本脚本 tester 的自检（8 族 × 3 位 = 24 项必须全过）。

**不声称**：反向（"某处不可解"）的完备性。tester 找不到点只说明搜索界内没有，
不构成障碍证明；所以 JSON 里一律记成 `witness_found`，不记 `insoluble`。
"""

import hashlib
import json
import os
import re
import shutil
import subprocess
import sys
from fractions import Fraction
from pathlib import Path

HERE = Path(__file__).resolve().parent
OUT = HERE / "SEL2-389.json"

MODEL = [0, 1, 1, -2, 0]          # y² + y = x³ + x² − 2x
N = 389
# (d, 二次扭的基本判别式 D)
TWISTS = [(-1, -4), (2, 8), (-2, -8), (389, 389), (-389, -1556), (778, 3112), (-778, -3112)]
PRIMES = [2, 389]


# ---------------------------------------------------------------- p-adic 平方判据

def vp(n, p):
    """n ≠ 0 整数或 Fraction 的 p 进赋值。"""
    n = Fraction(n)
    if n == 0:
        raise ValueError("vp(0)")
    v = 0
    a, b = n.numerator, n.denominator
    while a % p == 0:
        a //= p
        v += 1
    while b % p == 0:
        b //= p
        v -= 1
    return v, Fraction(a, b)          # n = p^v * unit


def p_adic_square(val, p, prec=8):
    """val ∈ ℚ_p 是否是平方。返回 (是否平方, v_p, 单位部 mod p^prec)。"""
    v, u = vp(val, p)
    if v % 2:
        return False, v, None
    m = p ** prec
    num = (u.numerator % m) * pow(u.denominator % m, -1, m) % m
    if p == 2:
        ok = num % 8 == 1
    else:
        ok = legende_symbol(num % p, p) == 1
    return ok, v, num


def legende_symbol(a, p):
    return pow(a % p, (p - 1) // 2, p)      # 1 / p−1（即 −1）/ 0


def quad_eval(coeffs, x):
    """coeffs 低次在前；返回 R(x)，Fraction。"""
    acc = Fraction(0)
    for c in reversed(coeffs):
        acc = acc * x + c
    return acc


def parse_quartic(s):
    """把 'x^4 - 4*x^3 - 2*x^2 + 8*x + 1' 解析成低次在前的系数表（有理数）。"""
    s = s.replace(" ", "").replace("-", "+-")
    coeffs = {}
    for term in s.split("+"):
        if not term:
            continue
        m = re.fullmatch(r"(-?\d*\*?)?x\^(\d+)", term)
        if m:
            k, e = m.group(1), int(m.group(2))
            c = -1 if k == "-" else 1 if k in (None, "", "*") else int(k.rstrip("*"))
            coeffs[e] = Fraction(c)
            continue
        m = re.fullmatch(r"(-?\d*\*?)?x", term)
        if m:
            k = m.group(1)
            c = -1 if k == "-" else 1 if k in (None, "", "*") else int(k.rstrip("*"))
            coeffs[1] = Fraction(c)
            continue
        coeffs[0] = Fraction(int(term))
    deg = max(coeffs)
    return [coeffs.get(i, Fraction(0)) for i in range(deg + 1)]


def local_witness(coeffs, p, bound=None):
    """在 ℚ_p 里找 (x, R(x)) 使 R(x) 是平方；返回 dict 或 None。

    搜索范围：
      * x = a，a = 0..p^bound−1（覆盖 ℤ_p 到该精度）；
      * x = 1/p^k（k = 1..bound）覆盖 v(x) < 0 一侧（此时 R(x) 的类由首项决定）。
    """
    lead = coeffs[-1]
    bound = bound or (12 if p == 2 else 2)
    span = p ** bound

    for x in range(span):
        val = quad_eval(coeffs, Fraction(x))
        if val == 0:
            return {"x": str(x), "R_x": "0", "note": "R(x)=0 直接给点"}
        ok, v, unit = p_adic_square(val, p)
        if ok:
            return {"x": str(x), "R_x": str(val), "v_p": v, "unit_mod": str(unit)}

    # x = 1/p^k：R(1/p^k) = (lead + …)/p^{4k}，类由 lead 决定
    ok_lead, v_lead, unit_lead = p_adic_square(lead, p)
    if ok_lead:
        for k in range(1, bound + 1):
            x = Fraction(1, p ** k)
            val = quad_eval(coeffs, x)
            ok, v, unit = p_adic_square(val, p)
            if ok:
                return {"x": str(x), "R_x": str(val), "v_p": v, "unit_mod": str(unit),
                        "note": "v(x)<0 一侧（首项类）"}
    return None


def real_witness(coeffs, span=40):
    """实位：找 x ∈ ℝ 使 R(x) ≥ 0（或 = 0，此时 (x,0) 是点）。

    采样：整数 −span..span、四分之一网格、以及 10^1..10^8 量级。
    找到即给见证（严格）；找不到只说明该网格内没有，**不是**不可解证明。
    """
    cands = [Fraction(x) for x in range(-span, span + 1)]
    cands += [Fraction(4 * x + k, 4) for x in range(-span, span + 1) for k in (1, 2, 3)]
    cands += [Fraction(10 ** k) for k in range(1, 9)]
    cands += [Fraction(-10 ** k) for k in range(1, 9)]
    for x in cands:
        val = quad_eval(coeffs, x)
        if val >= 0:
            return {"x": str(x), "R_x": str(val)}
    # 符号变化 ⟹ 实根 ⟹ R(x)=0 处有实点
    vals = [(x, quad_eval(coeffs, x)) for x in cands]
    vals.sort(key=lambda t: t[0])
    for (x1, v1), (x2, v2) in zip(vals, vals[1:]):
        if v1 * v2 < 0:
            return {"x": f"({x1}, {x2}) 之间的实根", "R_x": "0"}
    return None


# ---------------------------------------------------------------- PARI

def find_gp():
    env = os.environ.get("GP")
    if env and Path(env).exists():
        return env
    for name in ("gp", "gp.exe"):
        p = shutil.which(name)
        if p:
            return p
    raise SystemExit("找不到 gp：请设环境变量 GP 或把 gp 放进 PATH")


def gp_eval(lines, timeout=900):
    exe = find_gp()
    script = "\n".join(lines + ["quit;"])
    proc = subprocess.run([exe, "-q"], input=script, capture_output=True,
                          text=True, timeout=timeout)
    if proc.returncode != 0:
        raise SystemExit(f"gp 失败：\n{proc.stdout}\n{proc.stderr}")
    return [ln.strip() for ln in proc.stdout.splitlines()
            if ln.strip() and not ln.strip().startswith("***")]


def pari_data():
    cur = "E = ellinit([%s]);" % ",".join(str(a) for a in MODEL)
    lines = [
        "default(parisize, 3*10^8);",
        cur,
        'print("cond=", ellglobalred(E)[1]);',
        'print("disc=", E.disc);',
        'print("tors=", elltors(E)[1]);',
        'print("rootno=", ellrootno(E));',
        'print("localred2=", elllocalred(E,2));',
        'print("localred389=", elllocalred(E,389));',
        'print("ellrank2=", ellrank(E,2));',
        'print("Ecovers=", [c[1] | c <- ell2cover(E)]);',
        'print("Ecovcount=", #ell2cover(E));',
        'print("version=", version());',
    ]
    for i, (d, D) in enumerate(TWISTS):
        lines += [
            f'Et{i} = elltwist(E,{D});',
            f'print("tw{i}_cond=", ellglobalred(Et{i})[1]);',
            f'print("tw{i}_covers=", [c[1] | c <- ell2cover(Et{i})]);',
            f'print("tw{i}_count=", #ell2cover(Et{i}));',
        ]
    out = gp_eval(lines)
    rec = {}
    for ln in out:
        k, _, v = ln.partition("=")
        rec[k] = v
    return rec


def split_covers(s):
    """'[q1, q2]' → ['q1', 'q2']（只按顶层逗号切，四次型里没有逗号）。"""
    body = s.strip()
    if body in ("[]", "[ ]"):
        return []
    assert body.startswith("[") and body.endswith("]"), body
    return [t.strip() for t in body[1:-1].split(", ") if t.strip()]


def build():
    rec = pari_data()

    covers_e = split_covers(rec["Ecovers"])
    basis_e = int(rec["Ecovcount"])

    m = re.match(r"\[(-?\d+),\s*(-?\d+),\s*(-?\d+)", rec["ellrank2"])
    if not m:
        raise SystemExit(f"ellrank 输出形态不认识：{rec['ellrank2']}")
    rank_lower, selmer_rank = int(m.group(1)), int(m.group(2))

    # ---- 2-cover 的局部可解性见证
    families = [{"d": "1", "D": "1", "conductor": rec["cond"],
                 "basis_size": basis_e, "selmer_order": 2 ** basis_e,
                 "covers": covers_e}]
    for i, (d, D) in enumerate(TWISTS):
        families.append({
            "d": str(d), "D": str(D), "conductor": rec[f"tw{i}_cond"],
            "basis_size": int(rec[f"tw{i}_count"]),
            "selmer_order": 2 ** int(rec[f"tw{i}_count"]),
            "covers": split_covers(rec[f"tw{i}_covers"]),
        })

    for fam in families:
        rows = []
        for cv in fam["covers"]:
            coeffs = parse_quartic(cv)
            per_place = {}
            for p in PRIMES:
                w = local_witness(coeffs, p)
                per_place[f"p{p}"] = {"witness_found": w is not None, "witness": w}
            rw = real_witness(coeffs)
            per_place["real"] = {"witness_found": rw is not None, "witness": rw}
            rows.append({"quartic": cv, "places": per_place})
        fam["local"] = rows

    # ---- 对照组：自检 tester 会拒绝的东西
    controls = []
    ctrl = {
        "quartic": "-x^4 - 1",
        "expect": "∞ 处不可解（首项 < 0）",
    }
    co = parse_quartic(ctrl["quartic"])
    ctrl["real_witness_found"] = real_witness(co) is not None
    controls.append(ctrl)
    ctrl2 = {"quartic": "3*x^4 + 3", "expect": "p = 2 处查不到点（单位部 3 ≢ 1 mod 8）"}
    co2 = parse_quartic(ctrl2["quartic"])
    ctrl2["p2_witness_found"] = local_witness(co2, 2) is not None
    controls.append(ctrl2)

    all_local_ok = all(r["places"][k]["witness_found"]
                       for fam in families for r in fam["local"]
                       for k in r["places"])

    cert = {
        "schema": "bsd-sel2-2descent/0.2",
        "curve": "389a1",
        "model": "y^2 + y = x^3 + x^2 - 2*x",
        "model_ainvs": MODEL,
        "conductor": N,
        "discriminant": rec["disc"],
        "root_number": rec["rootno"],
        "torsion_order": rec["tors"].lstrip("[").split(",")[0],
        "localred": {"p2": rec["localred2"], "p389": rec["localred389"]},
        "pari": {
            "version": rec["version"],
            "doc_ell2cover": ("returns a basis of the set of every[where] locally soluble "
                              "2-covers of E; each cover [R,P] with y^2-R(x) a quartic"),
            "commands": ["E = ellinit([0,1,1,-2,0])", "ellrank(E,2)", "ell2cover(E)",
                         "elltwist(E,D) + ell2cover", "elllocalred(E,p)"],
            "raw": {"ellrank2": rec["ellrank2"], "Ecovers": rec["Ecovers"]},
        },
        "selmer": {
            "order": 2 ** basis_e,
            "route_basis_size": basis_e,
            "route_ellrank_s": selmer_rank,
            "routes_agree": 2 ** basis_e == 2 ** selmer_rank,
            "implied_rank_bound": basis_e,
            "doc": "两条 PARI 路线：#Sel2 = 2^{#ell2cover 基} 与 2^{ellrank 的第二分量 s}。",
        },
        "families": families,
        "controls": controls,
        "findings": {
            "families": len(families),
            "covers_total": sum(len(f["covers"]) for f in families),
            "all_recorded_covers_locally_soluble": all_local_ok,
            "twist_selmer_orders": {f["d"]: f["selmer_order"] for f in families},
        },
        "retraction": {
            "withdrawn": ("v0.1 把候选集写成 `d | 2N` 的 8 个 ℚ*/ℚ*² 类，并按此做 8 → 4 的表。"
                          "该模型属于有有理 2-挠的曲线的 2-同源下降，对 389a1 不成立。"),
            "reason": ("389a1 的 E[2](ℚ) = 0：2-分点需 4x³+4x²−8x+1 = 0，该三次式无有理根"
                       "（有理根候选 ±1, ±1/2, ±1/4 全不是根）。"),
            "corrected": ("正确的对象是 2-cover 四次型 y² = R(x)，构成 F₂-向量空间，"
                          "ell2cover 给基；#Sel₂ = 2^{#基} = 4。"),
            "lean_impact": ("BSD/DescentBound.lean 的定理都是条件式（假设 ⟹ 结论），不受影响；"
                            "但文档里『389a1 盲候选 = 8 ⟹ rank ≤ 3』不能作为无条件声明，已改口径。"),
        },
        "open": ("未做反向（障碍）判定：tester 给不出点只记 `witness_found: false`，"
                 "不是不可解证明。逐类（哪几个 Selmer 元素）的表需要 2-cover 的群律，"
                 "PARI 未公开该接口。"),
        "lean_module": "BSD/DescentBound.lean",
        "note": "sha256_of_body = 去掉该字段后 json.dumps(sort_keys=True, indent=2) 的 sha256。",
    }
    body = json.dumps(cert, ensure_ascii=False, sort_keys=True, indent=2)
    cert["sha256_of_body"] = hashlib.sha256(body.encode()).hexdigest()
    return cert


def main():
    emit = "--emit" in sys.argv
    cert = build()

    fails = []
    if not cert["selmer"]["routes_agree"]:
        fails.append("ell2cover 基的个数与 ellrank 的 s 不一致")
    if cert["selmer"]["order"] != 4:
        fails.append("389a1 的 #Sel2 不是 4，与 Sha11_389 锚点不符")
    if not cert["findings"]["all_recorded_covers_locally_soluble"]:
        fails.append("PARI 保证到处局部可解的 2-cover，本 tester 却在某处查不到点 ⟹ tester 有错")
    for c in cert["controls"]:
        if c["quartic"].startswith("-x^4") and c["real_witness_found"]:
            fails.append("对照组 1 应在实位被拒（R ≤ −1 恒负）")
        if c["quartic"].startswith("3*x^4") and c["p2_witness_found"]:
            fails.append("对照组 2 应在 p=2 处被拒")

    if emit:
        OUT.write_text(json.dumps(cert, ensure_ascii=False, sort_keys=True, indent=2) + "\n",
                       encoding="utf-8")
        print(f"写出 {OUT}")
    else:
        if not OUT.exists():
            raise SystemExit("没有 SEL2-389.json，先跑 --emit")
        old = json.loads(OUT.read_text(encoding="utf-8"))
        if old.get("sha256_of_body") != cert["sha256_of_body"]:
            fails.append("JSON 的 sha256_of_body 与本次重算不一致")

    print(json.dumps({"selmer": cert["selmer"], "findings": cert["findings"]},
                     ensure_ascii=False, indent=2))
    print(f"\nsha256 = {cert['sha256_of_body'][:32]}…")
    if fails:
        print("FAIL:")
        for f in fails:
            print("  -", f)
        sys.exit(1)
    print("OK（Sel2 两条路线一致 = 4；%d 族 2-cover 全部在 ∞/2/389 找到见证；对照组被拒）"
          % cert["findings"]["families"])


if __name__ == "__main__":
    main()
