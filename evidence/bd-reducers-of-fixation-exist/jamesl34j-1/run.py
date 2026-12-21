"""Independent labelled Bd check for the weighted diamond (biology PRs 164, 288).
All coefficients in ascending order. No floating point and no quotient chain.
"""
from fractions import Fraction as Q
from math import comb
from random import Random
import json

WEIGHT = ((0, 0, 1, 1), (0, 0, 1, 1), (1, 1, 0, 6), (1, 1, 6, 0))
D = [9856,37568,104168,109848,109848,104168,37568,9856]
P = [0,0,0,8020,31384,53748,27712,9856]
# Coefficients of the multiplier of each state's residual.
MULT = {
    (1, 2,): [4928, 17632, 48868, 38968, 25369, 5788, 1232],
    (3,): [0, 0, 1392, 1116, 567, 60, 0],
    (4, 8,): [704, 2848, 7900, 8980, 7585, 6376, 1232],
    (5, 6, 9, 10,): [0, 1856, 6592, 17840, 12575, 5512, 560],
    (7, 11,): [0, 0, 464, 2228, 1677, 776, 80],
    (12,): [0, 528, 2004, 5424, 5379, 4344, 3696],
    (13, 14,): [0, 0, 4772, 15788, 42009, 22280, 9296],
}


def check(ok):
    if not ok:
        raise ValueError("certificate check failed")


def poly(p, x):
    return sum(a*x**i for i, a in enumerate(p))


def residuals(r):
    # Row s of 8 * (total fitness) * (I - transition), labels are bit masks.
    a = [[Q(0)]*16 for _ in range(16)]
    for s in range(16):
        fitness = [r if s >> i & 1 else 1 for i in range(4)]
        for i, row in enumerate(WEIGHT):
            for j, w in enumerate(row):
                t = s & ~(1 << j) | (s >> i & 1) << j
                rate = fitness[i]*Q(8*w, sum(row))
                a[s][s] += rate
                a[s][t] -= rate
    return a


def dual_check():
    # Degree <= 7 for every component, hence eight points prove the identity.
    for r in range(1, 9):
        a = residuals(r)
        lhs = [Q(0)]*16
        for group, p in MULT.items():
            m = poly(p, r)
            for s in group:
                for t in range(16):
                    lhs[t] += m*a[s][t]
        for t in range(1, 15):
            check(lhs[t] == (poly(D, r) if t in (1, 2, 4, 8) else 0))
        check(lhs[15] == -4*poly(P, r))
        check(sum(lhs) == 0)


def direct(r):
    # Solve all 14 transient first-step equations, f(0)=0 and f(15)=1.
    b = [row[1:15] + [-row[15]] for row in residuals(r)[1:15]]
    for k in range(14):
        t = next(i for i in range(k, 14) if b[i][k])
        b[k], b[t] = b[t], b[k]
        b[k] = [x/b[k][k] for x in b[k]]
        for i in range(14):
            if i != k and b[i][k]:
                b[i] = [x - b[i][k]*y for x, y in zip(b[i], b[k])]
    return sum(b[i-1][-1] for i in (1, 2, 4, 8))/4


def signs():
    check(all(c > 0 for c in D))
    # r^3*D - (1+r+r^2+r^3)*P = r^3*(r-1)^2*H.
    h = [1836, 1836, 12852, 12852]
    left = [0]*3 + D
    right = [0]*11
    for i, c in enumerate(P):
        for j in range(4):
            right[i+j] += c
    for i, c in enumerate(h):
        for j, a in enumerate([1, -2, 1]):
            right[3+i+j] += c*a
    check(left == right)
    # Bernstein coefficients of H(x) on [0,1] and x^3 H(1/x) there.
    for p in (h, h[::-1]):
        for k in range(4):
            check(sum(p[i]*Q(comb(k, i), comb(3, i)) for i in range(k+1)) > 0)


def main():
    dual_check()
    signs()
    rng = Random(310164)
    tests = {Q(1)}
    while len(tests) < 41:
        x = Q(rng.randrange(1, 1000), 1000)
        tests.update([x, 1/x])
    for r in sorted(tests):
        check(direct(r) == Q(poly(P, r), poly(D, r)))
    print(json.dumps({"interval": ["1", "1"]}))


if __name__ == "__main__":
    main()
