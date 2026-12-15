"""证书：M(10⁷) 的数值，以及经验容许常数 C₁。

`BSD/MellinTail.lean` 里的 `Mnum389 = 76122/100000` 是 `M(t₀)` 的上取整。
`M(t₀)` 本身是一个 10⁷ 项的加权和：

    M(t₀) = ½ Σ_{n=1}^{t₀−1} S(n)·w(n),   w(n) = (log n)²/n − (log(n+1))²/(n+1),
    S(n) = Σ_{m≤n} a_m.

kernel 不可能求这个和（10⁷ 项），所以它必须由证书负责。本脚本：

1. 用 PARI 的 `lfunan` 取 389a1 的 `a_n`（`n ≤ 10⁷`，8 秒级）；
2. 用分部求和把加权和化成 **一次** 扫描：
       Σ_n S(n)w(n) = Σ_m a_m (f(m) − f(t₀)),  f(x) = (log x)²/x
   （因为 `w(n) = f(n) − f(n+1)` 望远镜），所以每个 `m` 只需一次 `log`；
3. 在 `t₀ = 10⁵, 10⁶, 10⁷` 三个点打印 `M(t₀)`、`S(t₀−1)`、以及
   `C₁^emp := max_{3≤m≤10⁷} |S(m)| / (√m log²m)`；
4. 校验：`M(10⁷)` 与 Lean 侧上取整 `0.76122` 相容（`M < 0.76122`），
   且 `M + E(5) < 2·Ω·Reg_min`（即 `#Ш ≤ 1` 的链仍成立）；
5. 写出 `certs/MELLIN-389.json`。

`--skip-compute` 复用上次的 `certs/MELLIN-389.raw.txt`（45 秒的计算不必每次重跑）。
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
OUT = HERE / "MELLIN-389.json"
RAW = HERE / "MELLIN-389.raw.txt"
T0 = 10 ** 7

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
        raise SystemExit("find gp failed: set GP to gp.exe, or put gp on PATH.")

GP_PRELUDE = r"""
default(parisizemax, 6G);
E = ellinit([0,1,1,-2,0]);
L = lfuncreate(E);
v = lfunan(L, 10^7);
N = 10^7-1;
acc1 = 0.0; acc2 = 0; c1max = 0.0;
"""

# GP 的 `for(...)` 必须写在一行内（换行会被当成语句结束），所以这里拼成单行。
GP_LOOP = (
    "for(m=1, N, "
    "acc2 += v[m]; "
    "acc1 += v[m]*log(m)^2/m; "
    "if(m>=3, r = abs(acc2)/(sqrt(m)*log(m)^2); if(r>c1max, c1max=r)); "
    "if(m==10^5-1, print(\"MARK \", m+1, \" \", (acc1-(log(m+1))^2/(m+1)*acc2)/2, \" \", acc2, \" \", c1max)); "
    "if(m==10^6-1, print(\"MARK \", m+1, \" \", (acc1-(log(m+1))^2/(m+1)*acc2)/2, \" \", acc2, \" \", c1max)); "
    "if(m==N,      print(\"MARK \", m+1, \" \", (acc1-(log(m+1))^2/(m+1)*acc2)/2, \" \", acc2, \" \", c1max)));"
)

GP_CODE = GP_PRELUDE + GP_LOOP + "\n"

# Lean 侧常数（改 Lean 必须同步这里，反之亦然）
LEAN_MNUM = Fraction(76122, 100000)      # BSD/MellinTail.lean: Mnum389
LEAN_C1 = Fraction(5)
E_C1_BOUND = Fraction(6073, 10000)       # MellinTail.E389_five_le
OMEGA_REG_MIN = Fraction(759316500288192074954701, 10 ** 24)
G5_TABLE_M = Fraction(76121, 100000)     # g5 判定表里的 0.76121


def run_gp():
    gp = find_gp()
    f = HERE / "_mellin389.gp"
    f.write_text(GP_CODE, encoding="utf-8")
    try:
        r = subprocess.run([gp, "-q", "-f", str(f)], capture_output=True,
                           text=True, timeout=1800)
    finally:
        f.unlink(missing_ok=True)
    if r.returncode != 0:
        raise SystemExit(f"gp 失败: {r.stderr.strip()[:500]}")
    rows = [ln for ln in r.stdout.splitlines() if ln.startswith("MARK")]
    if not rows:
        raise SystemExit("gp 没有输出 MARK 行")
    RAW.write_text("\n".join(rows) + "\n", encoding="utf-8")
    return rows


def parse(rows):
    out = []
    for ln in rows:
        _, t0, m, s, c1 = ln.split()
        out.append({"t0": int(t0), "M": m, "S": int(s), "c1_emp": float(c1)})
    return out


def main():
    if "--skip-compute" in sys.argv:
        if not RAW.exists():
            raise SystemExit(f"没有缓存 {RAW}，去掉 --skip-compute 先算一次")
        rows = RAW.read_text(encoding="utf-8").splitlines()
        print(f"复用缓存: {RAW}")
    else:
        print("跑 PARI（lfunan 10⁷ + 一次扫描，约 45 秒）…")
        rows = run_gp()
    marks = parse(rows)

    ok = True
    print("\nM(t₀)（PARI，38 位十进制）：")
    for mk in marks:
        print(f"  t₀ = {mk['t0']:>9,}   M = {mk['M'][:22]}   S(t₀−1) = {mk['S']:>8,}")

    m17 = marks[-1]
    assert m17["t0"] == T0
    mval = Fraction(m17["M"][:20])   # 20 位足够判断 1e-8 量级的比较

    print("\n与 Lean / g5 的对账：")
    checks = [
        ("M(10⁷) < Lean 上取整 0.76122", mval < LEAN_MNUM, f"{float(mval):.12f}"),
        ("与 g5 表 0.76121 差 < 1e-5", abs(mval - G5_TABLE_M) < Fraction(1, 10 ** 5),
         f"差 = {float(mval - G5_TABLE_M):+.2e}"),
        ("M + E(5) < 2·Ω·Reg_min（#Ш ≤ 1）",
         mval + E_C1_BOUND < 2 * OMEGA_REG_MIN,
         f"M+E ≤ {float(mval + E_C1_BOUND):.6f} < {float(2 * OMEGA_REG_MIN):.6f}"),
        ("经验 C₁ < 5（Lean 用的上界）",
         Fraction(marks[-1]["c1_emp"]) < LEAN_C1,
         f"sup|S|/(√x log²x) = {marks[-1]['c1_emp']:.6f}"),
    ]
    for name, good, detail in checks:
        print(f"  {'✓' if good else '✗'} {name}: {detail}")
        ok = ok and good

    # 收敛性：t₀ 越大不该有系统漂移
    print("\n收敛性（相邻 t₀ 的差，应当 O((log t₀)²/√t₀) 量级）：")
    for a, b in zip(marks, marks[1:]):
        d = float(Fraction(b["M"][:20]) - Fraction(a["M"][:20]))
        print(f"  M({b['t0']:.0e}) − M({a['t0']:.0e}) = {d:+.6f}")

    cert = {
        "schema": "bsd-mellin-m/0.1",
        "curve": "389a1",
        "definition": "M(t₀) = ½ Σ_{n=1}^{t₀−1} S(n) w(n), w(n) = (log n)²/n − (log(n+1))²/(n+1)",
        "method": "PARI lfunan 取 a_n；w 望远镜 ⟹ 分部求和化为单次扫描 Σ a_m (f(m) − f(t₀))",
        "marks": marks,
        "chosen_t0": T0,
        "chosen_M": m17["M"],
        "lean_Mnum389": str(LEAN_MNUM),
        "lean_C1": str(LEAN_C1),
        "E_C1_bound": str(E_C1_BOUND),
        "omega_reg_min": str(OMEGA_REG_MIN),
        "c1_empirical": marks[-1]["c1_emp"],
        "checks_passed": ok,
        "note": "M 是外部数值（kernel 不可求和 10⁷ 项）；Lean 侧取上取整 0.76122，"
                "并用证书核对 M < 0.76122。C1^emp 是最小观测上界，不是证明。",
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
