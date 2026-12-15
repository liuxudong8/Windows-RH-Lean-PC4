"""Verify the addSubMap/sym2x geometric identity symbolically (sympy).

Setting as in Stoll's TODO (Mathlib/.../AddSubMap.lean): for P=(x1,y1), Q=(x2,y2)
nonsingular on  y^2 + a1*x*y + a3*y = x^3 + a2*x^2 + a4*x + a6,  with d = x2-x1,
l = (y2-y1)/d, l' = (-y2-a1*x2-a3-y1)/d and

    A = x(P+Q)*d^2 = (y2-y1)^2 + a1*(y2-y1)*d - (a2+x1+x2)*d^2
    B = x(P-Q)*d^2 = (-y2-a1*x2-a3-y1)^2 + a1*(...)*d - (a2+x1+x2)*d^2

the three addSubMap components evaluated at sym2x = (x1*x2, x1+x2, 1) are
    c0 = v^2 - b4*v - b6*t - b8,  c1 = 2*t*v + b2*v + b4*t + b6,  c2 = t^2-4*v = d^2
and the identity is
    A*B = c0*c2      (i.e. x(P+Q)*x(P-Q) = c0/c2)
    A+B = c1         (i.e. x(P+Q)+x(P-Q) = c1/c2)
modulo the two curve equations.  Exit 0 iff both hold; also prints the cofactors
p, q with  G = p*h1 + q*h2  (needed for Lean's `linear_combination`).
"""

import sys
import sympy as sp

x1, y1, x2, y2, a1, a2, a3, a4, a6 = sp.symbols("x1 y1 x2 y2 a1 a2 a3 a4 a6")
b2 = a1**2 + 4 * a2
b4 = 2 * a4 + a1 * a3
b6 = a3**2 + 4 * a6
b8 = a1**2 * a6 + 4 * a2 * a6 - a1 * a3 * a4 + a2 * a3**2 - a4**2

h1 = y1**2 + a1 * x1 * y1 + a3 * y1 - (x1**3 + a2 * x1**2 + a4 * x1 + a6)
h2 = y2**2 + a1 * x2 * y2 + a3 * y2 - (x2**3 + a2 * x2**2 + a4 * x2 + a6)

d = x2 - x1
l = (y2 - y1) / d
lp = (-y2 - a1 * x2 - a3 - y1) / d
A = sp.expand(sp.simplify((l**2 + a1 * l - a2 - x1 - x2) * d**2))
B = sp.expand(sp.simplify((lp**2 + a1 * lp - a2 - x1 - x2) * d**2))
# cross-check A, B against their closed forms
assert sp.expand(A - ((y2 - y1) ** 2 + a1 * (y2 - y1) * d - (a2 + x1 + x2) * d**2)) == 0
Bc = (-y2 - a1 * x2 - a3 - y1) ** 2 + a1 * (-y2 - a1 * x2 - a3 - y1) * d - (a2 + x1 + x2) * d**2
assert sp.expand(B - Bc) == 0

t = x1 + x2
v = x1 * x2
c0 = v**2 - b4 * v - b6 * t - b8
c1 = 2 * t * v + b2 * v + b4 * t + b6
c2 = t**2 - 4 * v
assert sp.expand(c2 - d**2) == 0

G1 = sp.expand(A * B - c0 * c2)
G2 = sp.expand(A + B - c1)

ok = True
for name, G in (("G1 (product)", G1), ("G2 (sum)", G2)):
    cof, rem = sp.reduced(G, [h1, h2], y1, y2)
    rem = sp.expand(rem)
    print(f"{name}: remainder after reduction = {rem}")
    if rem == 0:
        print(f"  cofactor of h1: p = {sp.factor(sp.expand(cof[0]))}")
        print(f"  cofactor of h2: q = {sp.factor(sp.expand(cof[1]))}")
    else:
        ok = False
    print()

print("IDENTITY HOLDS" if ok else "IDENTITY FAILS")
sys.exit(0 if ok else 1)
