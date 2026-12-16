#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""SEL2-389 证书：389a1 的 2-Selmer 阶（第三方复算）+ 实位逐类表。

跑法：
    python certs/check_sel2.py --emit     # 重算并写 certs/SEL2-389.json
    python certs/check_sel2.py            # 只核验：JSON 与本次重算逐项一致

本脚本回答三件事，且只回答这三件：

1. `#Sel₂(389a1/ℚ)` 是多少 —— 用 PARI/GP 的 2-下降（`ellrank(E,2)` 的第二个分量 s，
   `#Sel₂ = 2^s`）第三方复算，与 Probe389/G4 的纯 Python 复算对表；
2. 盲候选集有几个 —— `d | 2N` 的无平方因子有符号类，`S = {2, N} ∪ {−1}` ⟹ `2^{3} = 8`；
3. 实位剪掉几个 —— **一个都没剪**。逐个类给出实位见证 `x = d·t²`（`f(x) ≥ 0`），
   所以 8 → 4 这一刀完全落在 `p = 2` 与 `p = 389`。

**没有做**的：`p = 2`、`p = 389` 处逐类的二次特征 / Hilbert 符号表。那需要 2-cover
（`ell2cover` 给出的二院四次型）的局部可解性判据，本脚本只把 `ell2cover` 的原始输出记账，
不解释成逐类判定。`open` 字段里写死了这条。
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
CANDIDATES = [1, -1, 2, -2, 389, -389, 778, -778]


def f(x):
    """y² + y = x³ + x² − 2x 的右端。"""
    return x ** 3 + x ** 2 - 2 * x


def g(x):
    """实点判据：y² + y = f(x) 有实解 ⟺ (2y+1)² = 4f(x)+1 ≥ 0。"""
    return 4 * f(x) + 1


def is_square_rational(q):
    q = Fraction(q)
    if q < 0:
        return False
    n, d = q.numerator, q.denominator
    return int(round(n ** 0.5)) ** 2 == n and int(round(d ** 0.5)) ** 2 == d


def find_gp():
    env = os.environ.get("GP")
    if env and Path(env).exists():
        return env
    for name in ("gp", "gp.exe"):
        p = shutil.which(name)
        if p:
            return p
    raise SystemExit("找不到 gp：请设环境变量 GP 或把 gp 放进 PATH")


def gp_eval(lines, timeout=600):
    exe = find_gp()
    script = "\n".join(lines + ["quit;"])
    proc = subprocess.run([exe, "-q"], input=script, capture_output=True,
                          text=True, timeout=timeout)
    if proc.returncode != 0:
        raise SystemExit(f"gp 失败：\n{proc.stdout}\n{proc.stderr}")
    out = [ln.strip() for ln in proc.stdout.splitlines()
           if ln.strip() and not ln.strip().startswith("***")]
    return out


def real_witness(d):
    """找 x = d·t² 使 f(x) ≥ 0（实位可解见证）。返回 (x, t) 或 None。

    d > 0：取 x = d（`x ≥ 1` 段）或 x = d/4 等；d < 0：x 必须落在 [−2, 0]，
    即 t² ≤ 2/|d|，取分母 20 的有理数扫一遍。
    """
    tries = []
    if d > 0:
        for t in (Fraction(1), Fraction(1, 2), Fraction(2), Fraction(3)):
            tries.append(t)
    else:
        for den in (1, 2, 3, 4, 5, 8, 10, 20, 40, 100):
            for num in range(0, den + 1):
                tries.append(Fraction(num, den))
    for t in tries:
        if t == 0:
            continue
        x = d * t * t
        if g(x) >= 0:
            return x, t
    return None


def build():
    cur = "E = ellinit([%s]);" % ",".join(str(a) for a in MODEL)
    lines = [
        "default(parisize, 2*10^8);",
        cur,
        'print("cond=", ellglobalred(E)[1]);',
        'print("disc=", E.disc);',
        'print("tors=", elltors(E)[1]);',
        'print("rootno=", ellrootno(E));',
        'print("localred2=", elllocalred(E,2));',
        'print("localred389=", elllocalred(E,389));',
        'print("ellrank2=", ellrank(E,2));',
        'print("ell2cover=", ell2cover(E));',
        'print("version=", version());',
    ]
    out = gp_eval(lines)
    rec = {}
    for ln in out:
        k, _, v = ln.partition("=")
        if k in rec:
            rec[k] = rec[k] + "\n" + v
        else:
            rec[k] = v

    rk = rec["ellrank2"]
    m = re.match(r"\[(-?\d+),\s*(-?\d+),\s*(-?\d+)", rk)
    if not m:
        raise SystemExit(f"ellrank 输出形态不认识：{rk}")
    rank_lower, selmer_rank, sha_flag = int(m.group(1)), int(m.group(2)), int(m.group(3))
    sel_order = 2 ** selmer_rank

    rows = []
    for d in CANDIDATES:
        w = real_witness(d)
        if w is None:
            rows.append({"d": str(d), "real": {"soluble": False}})
        else:
            x, t = w
            rows.append({
                "d": str(d),
                "real": {
                    "soluble": True,
                    "x": str(x),
                    "t": str(t),
                    "f_x": str(f(x)),
                    "g_x": str(g(x)),
                    "class_ok": is_square_rational(Fraction(x, 1) / d),
                },
                "p2": None,
                "p389": None,
            })

    cand_count = len(CANDIDATES)
    real_cut = sum(1 for r in rows if not r["real"]["soluble"])

    cert = {
        "schema": "bsd-sel2-2descent/0.1",
        "curve": "389a1",
        "model": "y^2 + y = x^3 + x^2 - 2*x",
        "model_ainvs": MODEL,
        "conductor": N,
        "discriminant": rec["disc"],
        "root_number": rec["rootno"],
        "torsion_order": rec["tors"][0] if rec["tors"].startswith("[") else rec["tors"],
        "localred": {"p2": rec["localred2"], "p389": rec["localred389"]},
        "pari": {
            "version": rec.get("version", "?"),
            "commands": [
                "E = ellinit([0,1,1,-2,0])",
                "ellrank(E,2)",
                "ell2cover(E)",
                "elllocalred(E,2)",
                "elllocalred(E,389)",
            ],
            "raw": {
                "ellrank2": rec["ellrank2"],
                "ell2cover": rec["ell2cover"],
                "localred2": rec["localred2"],
                "localred389": rec["localred389"],
            },
        },
        "selmer": {
            "rank_lower": rank_lower,
            "selmer_rank_s": selmer_rank,
            "order": sel_order,
            "doc": "PARI ellrank 的第二个分量 s 是 2-Selmer 秩；#Sel2 = 2^s。",
            "implied_rank_bound": selmer_rank,
        },
        "candidates": {
            "rule": "d | 2N 的无平方因子有符号类（S = {2, 389} ∪ {-1}）",
            "count": cand_count,
            "list": [str(d) for d in CANDIDATES],
            "rows": rows,
        },
        "findings": {
            "real_place_cut": real_cut,
            "cut_where": ["p=2", "p=389"],
            "eliminated": cand_count - sel_order,
            "consistent": cand_count - sel_order == 4 and sel_order == 4,
        },
        "cross_checks": {
            "sha11_389_anchor": "BSD.Sha11_389.sel2_order_four_389 : SelPOrder Curve389a1 2 = 4",
            "python_g4": "Probe389/G4_Sel2 纯 Python 独立复算（|Sel2| = 4）",
            "numeric_389": "certs/NUMERIC-389.json（Omega、Reg 盒）",
            "agree_with_anchor": sel_order == 4,
        },
        "open": ("p = 2 与 p = 389 处逐类的二次特征 / Hilbert 符号表尚未做；"
                 "本证书只钉 #Sel2 = 2^s = 4、盲候选集 = 8、实位一刀不剪。"
                 "ell2cover 的原始输出已记账，但未解释成逐类局部可解性判定。"),
        "lean_module": "BSD/DescentBound.lean（只吃 order 上界这一侧）",
        "note": ("端点式记账：本文件改一个字段而不同步重算，check_sel2.py 会失败。"
                 "ellrank 的 s 是 Selmer 秩（上界），不是秩本身。"),
    }
    body = json.dumps(cert, ensure_ascii=False, sort_keys=True, indent=2)
    cert["sha256_of_body"] = hashlib.sha256(body.encode()).hexdigest()
    return cert


def main():
    emit = "--emit" in sys.argv
    cert = build()

    fails = []
    if not cert["findings"]["consistent"]:
        fails.append("findings.consistent 为假：候选集 8 与 Sel2 阶 4 对不上")
    if cert["selmer"]["order"] != 2 ** cert["selmer"]["selmer_rank_s"]:
        fails.append("Sel2 阶与 2^s 不一致")
    if cert["candidates"]["count"] != 8:
        fails.append("候选集不是 8 个类")
    if cert["findings"]["real_place_cut"] != 0:
        fails.append("实位据本脚本见证表不应剪掉任何类")
    for r in cert["candidates"]["rows"]:
        if r["real"]["soluble"] and not r["real"]["class_ok"]:
            fails.append(f"d={r['d']} 的实位见证 x 不属于该类")
        if r["real"]["soluble"] and Fraction(r["real"]["g_x"]) < 0:
            fails.append("d={} 的实位见证 4f(x)+1 < 0".format(r["d"]))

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

    print(json.dumps({k: cert[k] for k in
                      ("selmer", "findings")}, ensure_ascii=False, indent=2))
    print(f"\nsha256 = {cert['sha256_of_body'][:32]}…")
    if fails:
        print("FAIL:")
        for f in fails:
            print("  -", f)
        sys.exit(1)
    print("OK（8 类盲候选，实位剪 0，Sel2 阶 4，PARI 复算通过）")


if __name__ == "__main__":
    main()
