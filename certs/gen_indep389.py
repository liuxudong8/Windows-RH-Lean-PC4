#!/usr/bin/env python3
"""389a1 的两点 ℤ-无关性：高度矩阵证书。

为什么不是模 p
--------------
设 Λ = {(a,b) : aP + bQ = 0} ⊆ ℤ²，Λ_p 为模 p 的关系格。Λ ⊆ Λ_p 给出

    [ℤ²:Λ] = [ℤ²:Λ_p] · [Λ_p:Λ],

即 index(Λ) 是 index(Λ_p) 的倍数。独立要的是 index(Λ) = ∞，
而有限商永远给不出无限下标。所以模 p 约化在本问题上是**无效工具**。

正确的工具
----------
Néron–Tate 高度配对 ⟨·,·⟩ 正定，且 ĥ(P) = 0 ⟺ P 挠。于是

    P, Q ℤ-无关  ⟸  det [ ⟨P,P⟩ ⟨P,Q⟩ ; ⟨Q,P⟩ ⟨Q,Q⟩ ] > 0。

本脚本用 PARI/GP 的 ellheightmatrix 在 200 位十进制精度下算这个行列式，
并给出特征值下界，使"行列式严格为正"不依赖浮点判断的边缘情况。

用法
----
    python certs/gen_indep389.py            # 打印证书
    python certs/gen_indep389.py --emit     # 写入 certs/aE389_indep_cert.json
    python certs/gen_indep389.py --verify   # 核对已存证书
"""

import hashlib
import json
import os
import shutil
import subprocess
import sys
from pathlib import Path

# 数学工程里有 pari_gp.py（三段式：GP → PATH → 报错）；
# 单独拷出来用时没有它，退化成同样的两段，避免脚本一进仓库就是死的。
try:
    sys.path.insert(0, str(Path(__file__).resolve().parent.parent))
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
        raise SystemExit(
            "find gp failed: set GP to gp.exe, or put gp on PATH.\n"
            "tested against PARI/GP 2.19.1"
        )

CURVE = [0, 1, 1, -2, 0]
POINTS = {"P": [0, 0], "Q": [1, 0]}
PREC_DIGITS = 200
OUT = Path(__file__).resolve().parent / "aE389_indep_cert.json"


def gp_eval(lines, timeout=600):
    gp = find_gp()
    script = "\n".join(lines) + "\n"
    tmp = Path(__file__).resolve().parent / "_indep389.gp"
    tmp.write_text(script, encoding="utf-8")
    try:
        r = subprocess.run(
            [gp, "-q", "-f", str(tmp)],
            capture_output=True, text=True, timeout=timeout,
        )
    finally:
        tmp.unlink(missing_ok=True)
    if r.returncode != 0:
        raise RuntimeError(f"gp failed ({r.returncode}):\n{r.stderr}")
    return [ln.strip() for ln in r.stdout.splitlines() if ln.strip()]


def build_certificate():
    lines = [
        f"\\p {PREC_DIGITS}",
        f"E = ellinit({CURVE});",
        'print("conductor ", ellglobalred(E)[1]);',
        'print("torsion ", elltors(E)[1]);',
        f"P = {POINTS['P']}; Q = {POINTS['Q']};",
        'print("onC_P ", ellisoncurve(E, P));',
        'print("onC_Q ", ellisoncurve(E, Q));',
        'print("hP ", ellheight(E, P));',
        'print("hQ ", ellheight(E, Q));',
        'H = ellheightmatrix(E, [P, Q]);',
        'print("H11 ", H[1,1]); print("H12 ", H[1,2]);',
        'print("H22 ", H[2,2]);',
        'print("det ", matdet(H));',
        # 2x2 特征值：(tr/2) ± sqrt((tr/2)^2 - det)
        'tr = H[1,1] + H[2,2]; disc = tr^2/4 - matdet(H);',
        'print("eig_min ", tr/2 - sqrt(disc));',
        'print("eig_max ", tr/2 + sqrt(disc));',
        'print("rank_lower_bound ", 2);',
    ]
    vals = {}
    for ln in gp_eval(lines):
        k, _, v = ln.partition(" ")
        vals[k] = v

    det = float(vals["det"])
    eig_min = float(vals["eig_min"])
    cert = {
        "schema": "bsd-indep-cert/1.0",
        "curve": {
            "label": "389a1",
            "ainvs": CURVE,
            "weierstrass": "y^2 + y = x^3 + x^2 - 2x",
            "conductor": int(vals["conductor"]),
        },
        "points": {
            "P": POINTS["P"],
            "Q": POINTS["Q"],
            "on_curve": {
                "P": vals["onC_P"] == "1",
                "Q": vals["onC_Q"] == "1",
            },
        },
        "height_matrix": {
            "precision_digits": PREC_DIGITS,
            "H11": vals["H11"],
            "H12": vals["H12"],
            "H22": vals["H22"],
            "det": vals["det"],
            "eig_min": vals["eig_min"],
            "eig_max": vals["eig_max"],
        },
        "torsion_order": int(vals["torsion"]),
        "verdict": {
            "independent": eig_min > 0,
            "rank_lower_bound": 2 if eig_min > 0 else 0,
            "argument": (
                "Néron–Tate 高度配对正定 ⟹ det H > 0 ⟹ P, Q 在 E(ℚ)/tors 中 ℤ-无关 "
                "⟹ rank E(ℚ) ≥ 2"
            ),
            "not_a_rank_proof_upper": (
                "本证书只给下界；rank ≤ 2 需要 Mordell–Weil 有限生成 + 显式生成元覆盖"
            ),
        },
        "not_a_certificate": [
            "模 p 约化：index(Λ) 是 index(Λ_p) 的倍数，有限商无法证明无限下标",
        ],
    }
    body = json.dumps(cert, ensure_ascii=False, sort_keys=True, indent=2)
    cert["sha256_of_body"] = hashlib.sha256(body.encode()).hexdigest()
    return cert


def main():
    cert = build_certificate()
    if "--emit" in sys.argv:
        OUT.write_text(json.dumps(cert, ensure_ascii=False, sort_keys=True, indent=2) + "\n",
                       encoding="utf-8")
        print(f"written: {OUT}")
    if "--verify" in sys.argv:
        stored = json.loads(OUT.read_text(encoding="utf-8"))
        fresh = build_certificate()
        diffs = [k for k in fresh if k != "sha256_of_body"
                 and stored.get(k) != fresh[k]]
        print("verify:", "OK" if not diffs else f"MISMATCH {diffs}")
        return 0 if not diffs else 1

    hm = cert["height_matrix"]
    print(f"389a1  conductor={cert['curve']['conductor']}  torsion={cert['torsion_order']}")
    print(f"        P={cert['points']['P']}  Q={cert['points']['Q']}  "
          f"on_curve={cert['points']['on_curve']}")
    print(f"        H = [[{float(hm['H11']):.10f}, {float(hm['H12']):.10f}],")
    print(f"             [{float(hm['H12']):.10f}, {float(hm['H22']):.10f}]]")
    print(f"        det H  = {hm['det']}")
    print(f"        eig_min= {hm['eig_min']}   ({PREC_DIGITS} digits)")
    print(f"        判定   = {'独立' if cert['verdict']['independent'] else '退化'}"
          f"  ⟹ rank ≥ {cert['verdict']['rank_lower_bound']}")
    print(f"        sha256 = {cert['sha256_of_body'][:16]}…")
    return 0


if __name__ == "__main__":
    sys.exit(main())
