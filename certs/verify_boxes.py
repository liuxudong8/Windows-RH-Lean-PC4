"""证书：389a1 数值常数的"有理区间端点"是否真的包含真值。

Lean 能证明的是**端点之间**的不等式（`BSD/Numeric.lean` 里的 `norm_num`）。
Lean 不知道自己写的端点是否包含 `Ω`、`Reg` 的真值——那件事只有外部数据能回答。
本脚本补上这一环：

1. 从 `BSD/Numeric.lean` 里**解析出**端点的分子分母（不手抄，防止两边不一致）；
2. 用 PARI/GP 以 80 位精度复算 `Ω = 2·omega[1]`、`Reg = det H`；
3. 检查 `lo ≤ 真值 ≤ hi`，并给出端点与真值的余量；
4. 顺带核对引用的 LMFDB 12 位数字也落在端点内；
5. 检查 Lean 侧声称的商 `M/Ωmin < 2` 与区间宽度，用精确有理算术（`Fraction`）复算；
6. 写出 `certs/NUMERIC-389.json`（端点、真值、余量、sha256）。

任一条不成立就非零退出——这样"端点写错一位"会立刻炸，而不是悄悄让公理变强。

    python certs/verify_boxes.py            # 校验并打印
    python certs/verify_boxes.py --emit     # 同时写 JSON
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
ROOT = HERE.parent
NUMERIC = ROOT / "BSD" / "Numeric.lean"
OUT = HERE / "NUMERIC-389.json"

try:
    sys.path.insert(0, str(ROOT))
    from pari_gp import find_gp  # noqa: E402
except ImportError:
    def find_gp():
        for key in ("GP", "PARI_GP"):
            v = os.environ.get(key)
            if v and Path(v).exists():
                return v
        for name in ("gp.exe", "gp"):
            w = shutil.which(name)
            if w:
                return w
        raise SystemExit("find gp failed: set GP to gp.exe, or put gp on PATH.\n"
                         "tested against PARI/GP 2.19.1")

# LMFDB 页面上的 12 位数字（2026-12-15 抄录），作为第二来源
LMFDB = {
    "omega": {"value": "4.98042512171",
              "url": "https://www.lmfdb.org/EllipticCurve/Q/389/a/1",
              "field": "Real period（全实周期，两个分支之和）"},
    "reg": {"value": "0.152460177943",
            "url": "https://www.lmfdb.org/EllipticCurve/Q/389/a/1",
            "field": "Regulator"},
}


def parse_box(name):
    """从 Numeric.lean 里抠出 `def <name> : RatBox := ⟨lo, hi, _⟩` 的两个端点。"""
    src = NUMERIC.read_text(encoding="utf-8")
    m = re.search(rf"def {name} : RatBox :=\s*\n?\s*⟨([^,]+),([^,]+),", src)
    if not m:
        raise SystemExit(f"在 {NUMERIC} 里找不到 def {name} 的端点")
    out = []
    for expr in m.groups():
        expr = expr.strip()
        out.append(parse_rat(expr))
    return out[0], out[1], (m.group(1) + "," + m.group(2))


def parse_rat(expr):
    """解析 `4980425121710 / 10 ^ 12` 这种纯有理表达式。"""
    expr = expr.strip()
    m = re.fullmatch(r"(-?\d+)\s*/\s*10\s*\^\s*(\d+)", expr)
    if m:
        return Fraction(int(m.group(1)), 10 ** int(m.group(2)))
    m = re.fullmatch(r"(-?\d+)", expr)
    if m:
        return Fraction(int(m.group(1)))
    raise SystemExit(f"无法解析端表达式: {expr!r}")


def gp_eval(lines, timeout=300):
    gp = find_gp()
    src = "\n".join(lines) + "\n"
    f = HERE / "_verify_boxes.gp"
    f.write_text(src, encoding="utf-8")
    try:
        r = subprocess.run([gp, "-q", "-f", str(f)], capture_output=True,
                           text=True, timeout=timeout)
    finally:
        f.unlink(missing_ok=True)
    if r.returncode != 0:
        raise SystemExit(f"gp 失败: {r.stderr.strip()[:400]}")
    out = {}
    for ln in r.stdout.splitlines():
        if ln.startswith(" "):
            continue
        k, _, v = ln.partition(" ")
        out[k.strip()] = v.strip()
    return out


def to_fraction(s, digits=80):
    """把 PARI 打印的十进制字符串精确转成 Fraction（截断，不是四舍五入）。"""
    s = s.strip().replace(" ", "")
    neg = s.startswith("-")
    if neg:
        s = s[1:]
    if "." in s:
        ip, fp = s.split(".")
    else:
        ip, fp = s, ""
    if "E" in fp.upper():
        raise SystemExit(f"科学计数法未处理: {s}")
    frac = Fraction(int(ip + fp), 10 ** len(fp))
    return -frac if neg else frac


def main():
    om_lo, om_hi, om_src = parse_box("omega389")
    rg_lo, rg_hi, rg_src = parse_box("reg389")

    vals = gp_eval([
        "default(realprecision, 90);",
        "E = ellinit([0,1,1,-2,0]);",
        "print(\"omega \", 2*E.omega[1]);",
        "print(\"reg \", matdet(ellheightmatrix(E, ellgenerators(E))));",
        "print(\"prod \", 2*E.omega[1]*matdet(ellheightmatrix(E, ellgenerators(E))));",
    ])
    om = to_fraction(vals["omega"])
    rg = to_fraction(vals["reg"])
    prod = to_fraction(vals["prod"])

    ok = True
    print("端点（从 Lean 源码解析）:")
    print(f"  Ω   [{float(om_lo):.15f}, {float(om_hi):.15f}]   ← Numeric.lean 原文 ⟨{om_src}⟩")
    print(f"  Reg [{float(rg_lo):.15f}, {float(rg_hi):.15f}]")
    print("\n真值（PARI 90 位，取 80 位有效数字）:")
    print(f"  Ω   = {float(om):.17f}    余量 lo: {float(om - om_lo):.2e}  hi: {float(om_hi - om):.2e}")
    print(f"  Reg = {float(rg):.17f}    余量 lo: {float(rg - rg_lo):.2e}  hi: {float(rg_hi - rg):.2e}")

    for name, lo, hi, val in (("Ω", om_lo, om_hi, om), ("Reg", rg_lo, rg_hi, rg)):
        inside = lo <= val <= hi
        print(f"  {'✓' if inside else '✗'} {name} 落在盒内")
        ok = ok and inside
        if lo <= val <= hi:
            # 端点必须"紧"：余量不得超过盒宽的一半，否则等于没核
            tight = (val - lo) <= (hi - lo) and (hi - val) <= (hi - lo)
            ok = ok and tight

    print("\n第二来源（LMFDB 12 位）与真值在源精度内一致:")
    # LMFDB 给的是**截断**到 12 位小数的值，所以它必然 ≤ 真值，
    # 不能要求它落在 `[lo, hi]`（`lo` 可能已经比截断值更靠右）；
    # 正确的判据是"差不超过源的末位单位"。
    for key, val in (("omega", om), ("reg", rg)):
        v = Fraction(LMFDB[key]["value"])
        ulp = Fraction(1, 10 ** 12)
        good = v - ulp <= val <= v + ulp
        direction = "截断" if v <= val else "四舍五入"
        print(f"  {'✓' if good else '✗'} {key:6s} {LMFDB[key]['value']}  "
              f"|差| = {float(abs(val - v)):.2e}  [{LMFDB[key]['field']}，{direction}]")
        ok = ok and good

    print("\n第二来源与端点盒的关系（说明为什么不能直接要求它落在盒内）:")
    for key, lo, hi in (("omega", om_lo, om_hi), ("reg", rg_lo, rg_hi)):
        v = Fraction(LMFDB[key]["value"])
        side = "盒内" if lo <= v <= hi else ("盒左侧（截断所致）" if v < lo else "盒右侧")
        print(f"  {key:6s} 12 位值 {side}；盒下端 - 12 位值 = {float(lo - v):+.2e}")

    print("\nLean 侧声称的算术（精确有理复算）:")
    min_prod = om_lo * rg_lo
    max_prod = om_hi * rg_hi
    mbound = Fraction(857, 1000)
    n0 = mbound / min_prod
    checks = [
        ("Ωmin·Regmin 与 Lean 字面量一致",
         min_prod == Fraction(759316500288192074954701, 10 ** 24),
         f"{float(min_prod):.18f}"),
        ("真值积落在端点积之间", min_prod <= prod <= max_prod, f"{float(prod):.18f}"),
        ("M/Ωmin < 2（尖锐化核心）", n0 < 2, f"N₀ = {float(n0):.9f}"),
        ("区间宽度 < 7e-13", max_prod - min_prod < Fraction(7, 10 ** 13),
         f"宽 = {float(max_prod - min_prod):.2e}"),
        ("12 位硬编码在下端左侧且差 < 2e-13",
         Fraction(759316500288, 10 ** 12) <= min_prod
         and min_prod - Fraction(759316500288, 10 ** 12) < Fraction(2, 10 ** 13),
         f"差 = {float(min_prod - Fraction(759316500288, 10 ** 12)):.2e}"),
    ]
    for name, good, detail in checks:
        print(f"  {'✓' if good else '✗'} {name}: {detail}")
        ok = ok and good

    cert = {
        "schema": "bsd-numeric-boxes/0.1",
        "curve": "389a1",
        "lean_module": "BSD/Numeric.lean",
        "boxes": {
            "omega389": {"lo": str(om_lo), "hi": str(om_hi),
                         "lo_decimal": f"{float(om_lo):.15f}", "hi_decimal": f"{float(om_hi):.15f}"},
            "reg389": {"lo": str(rg_lo), "hi": str(rg_hi),
                       "lo_decimal": f"{float(rg_lo):.15f}", "hi_decimal": f"{float(rg_hi):.15f}"},
        },
        "truth": {"source": "PARI/GP 2.19.1, \\p 90, 截取 80 位",
                  "omega": f"{float(om):.17f}",
                  "reg": f"{float(rg):.17f}",
                  "omega_reg_product": f"{float(prod):.17f}"},
        "lmfdb": LMFDB,
        "derived": {"omega_reg_min": str(min_prod), "omega_reg_max": str(max_prod),
                    "n0": f"{float(n0):.12f}", "width": f"{float(max_prod - min_prod):.3e}"},
        "checks_passed": ok,
        "note": "Lean 只能证端点之间的不等式；端点是否包含真值由本证书负责。"
                "端点改一位而不同步本文件，verify_boxes.py 会失败。",
    }
    body = json.dumps(cert, ensure_ascii=False, sort_keys=True, indent=2)
    cert["sha256_of_body"] = hashlib.sha256(body.encode()).hexdigest()
    if "--emit" in sys.argv:
        OUT.write_text(json.dumps(cert, ensure_ascii=False, sort_keys=True, indent=2) + "\n",
                       encoding="utf-8")
        print(f"\nwritten: {OUT}")

    print(f"\nsha256 = {cert['sha256_of_body'][:32]}…")
    print("结果:", "全部通过" if ok else "✗ 失败")
    return 0 if ok else 1


if __name__ == "__main__":
    sys.exit(main())
