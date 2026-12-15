"""Numerical check of the sharp bidegree-(1,1) estimate

    logHeight ![a*b, a+b, 1]  <=  log 2 + h1(a) + h1(b)          (K = Q, totalWeight = 1)

and of its sharpness: the constant log 2 must really be there (the pure
h1(a)+h1(b) bound must fail for some pair).

h1(x) for x = num/den in lowest terms:  h1(x) = log max(|num|, den)
logHeight of a 3-tuple [p:q:1]:  max(1,|p|,|q|) * prod_p p^{-min(0,vp, vq)}

Pairs used: (i) random small rationals; (ii) x-coordinates of explicit points on
389a1 and their sums/differences (so the test is about the points we will feed in).

Exit 0 iff the bound holds on every sample and the bare bound fails somewhere.
"""

import sys
import math
import random
from fractions import Fraction as F

LOG2 = math.log(2.0)

TWO_PI_ACC = 1e-12


def height1(x: F) -> float:
    num, den = abs(x.numerator), x.denominator
    return math.log(max(num, den))


def valuation(x: F) -> dict:
    """p -> v_p(x) for primes p | den(x) (only negative valuations matter)."""
    out = {}
    d = x.denominator
    p = 2
    while p * p <= d:
        if d % p == 0:
            e = 0
            while d % p == 0:
                d //= p
                e += 1
            out[p] = -e
        p += 1
    if d > 1:
        out[d] = -1
    return out


def logHeight_three(p: F, q: F):
    """log of the multiplicative height of the projective point [p : q : 1] over Q.
    Returns None when a denominator is too large for exact trial division."""
    if p.denominator > 10**6 or q.denominator > 10**6:
        return None
    m = max(1.0, abs(float(p)), abs(float(q)))
    logm = math.log(m) if m > 0 else 0.0
    vp, vq = valuation(p), valuation(q)
    tot = 0.0
    for prime in set(vp) | set(vq):
        e = min(0, vp.get(prime, 0), vq.get(prime, 0))
        if e < 0:
            tot += -e * math.log(prime)
    return logm + tot


# --- 389a1: y^2 + y = x^3 + x^2 - 2x,  a1=0 a2=1 a3=1 a4=-2 a6=0 ---
A1, A2, A3, A4, A6 = 0, 1, 1, -2, 0


def neg(P):
    x, y = P
    return (x, -y - A1 * x - A3)


def add(P, Q):
    if P is None:
        return Q
    if Q is None:
        return P
    x1, y1 = P
    x2, y2 = Q
    if x1 == x2:
        if y1 + y2 + A1 * x2 + A3 == 0:
            return None
        lam = (3 * x1 * x1 + 2 * A2 * x1 + A4 - A1 * y1) / (2 * y1 + A1 * x1 + A3)
    else:
        lam = (y2 - y1) / (x2 - x1)
    x3 = lam * lam + A1 * lam - A2 - x1 - x2
    y3 = -(lam + A1) * x3 - A3 - lam * x1 - y1
    return (x3, y3)


def mul(P, n):
    R = None
    Q = P
    while n:
        if n & 1:
            R = add(R, Q)
        Q = add(Q, Q)
        n >>= 1
    return R


P0 = (F(0), F(0))
G1 = (F(1), F(0))
assert add(P0, neg(P0)) is None

samples = []
# (i) random small rationals
random.seed(20261216)
for _ in range(4000):
    a = F(random.randint(-40, 40), random.randint(1, 40))
    b = F(random.randint(-40, 40), random.randint(1, 40))
    if a + b == 0:
        continue
    samples.append((a, b))

# (ii) x-coordinates of explicit points on 389a1
xs = []
for n in range(1, 9):
    for base, tag in ((P0, "P"), (G1, "Q")):
        R = mul(base, n)
        if R is not None:
            xs.append(R[0])
for i in range(len(xs)):
    for j in range(i + 1, len(xs)):
        a, b = xs[i], xs[j]
        if a + b != 0:
            samples.append((a, b))

worst = -1e9
worstpair = None
bare_fails = []
skipped = 0
for a, b in samples:
    lhs = logHeight_three(a * b, a + b)
    if lhs is None:
        skipped += 1
        continue
    rhs = LOG2 + height1(a) + height1(b)
    d = lhs - rhs
    if d > worst:
        worst, worstpair = d, (a, b)
    if lhs > height1(a) + height1(b) + TWO_PI_ACC:
        bare_fails.append((a, b, lhs, height1(a) + height1(b)))

print(f"samples tested                     : {len(samples) - skipped}")
print(f"samples skipped (huge denominators): {skipped}")
print(f"max ( logHeight[ab,a+b,1] - (log 2 + h1 a + h1 b) ) = {worst:.6f}   (<= 0 required)")
print(f"worst pair                         : {worstpair[0]} , {worstpair[1]}")
print(f"log 2                              : {LOG2:.6f}")
print(f"bare bound h1 a + h1 b fails for   : {len(bare_fails)} sample(s)")
for a, b, l, r in bare_fails[:5]:
    print(f"   a={a}  b={b}   lhs={l:.6f} > h1a+h1b={r:.6f}  (excess {l - r:.6f})")

ok_slack = worst <= 1e-9            # the log2 bound holds
ok_sharp = len(bare_fails) > 0      # the log2 really cannot be dropped

# ---- 反向界（§六）：h1 a <= log 2 + logHeight[ab,a+b,1]，对 a 和 b 都查 ----
rev_worst = -1e9
rev_worstpair = None
sand_worst = -1e9
skipped_rev = 0
for a, b in samples:
    h = logHeight_three(a * b, a + b)
    if h is None:
        skipped_rev += 1
        continue
    for x in (a, b):
        d = height1(x) - (LOG2 + h)
        if d > rev_worst:
            rev_worst, rev_worstpair = d, (a, b, x)
    d2 = (height1(a) + height1(b)) - (2 * h + 2 * LOG2)
    if d2 > sand_worst:
        sand_worst = d2

print()
print(f"reverse: max ( h1 x - (log 2 + h[ab,a+b,1]) ) = {rev_worst:.6f}   (<= 0 required)")
print(f"reverse worst                     : a={rev_worstpair[0]} b={rev_worstpair[1]} x={rev_worstpair[2]}")
print(f"sandwich: max ( h1a+h1b - (2h + 2 log 2) ) = {sand_worst:.6f}   (<= 0 required)")
print(f"reverse samples skipped           : {skipped_rev}")
ok_rev = rev_worst <= 1e-9
ok_sand = sand_worst <= 1e-9

print()
print("SHARP BOUND HOLDS" if ok_slack else "SHARP BOUND VIOLATED")
print("CONSTANT log 2 IS NECESSARY" if ok_sharp else "constant log 2 seems unnecessary on this sample")
print("REVERSE BOUND HOLDS" if ok_rev else "REVERSE BOUND VIOLATED")
print("SANDWICH HOLDS" if ok_sand else "SANDWICH VIOLATED")
sys.exit(0 if (ok_slack and ok_sharp and ok_rev and ok_sand) else 1)
