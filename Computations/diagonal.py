"""Exact finite verification for binomial coefficients with equal displacements.

Run with Python 3.9 or newer. Only standard-library integer arithmetic is used.
The variables satisfy binom(n,m) = binom(X,d), X = n+c, d = m-c.
"""
from math import comb, isqrt


def compare_binomial(n, m, target):
    """Return the sign of binom(n,m) - target for target > 0."""
    r = min(m, n - m)
    if r >= target.bit_length():
        # binom(n,r) >= 2**r when 2*r <= n
        return 1
    value = comb(n, r)
    return int(value > target) - int(value < target)


def fixed_c(X, c):
    """The ratio of the two products is strictly decreasing in m."""
    n = X - c
    G = comb(2*c, c)
    H = comb(X, c)
    lo, hi = c + 1, n - 1
    while lo <= hi:
        m = (lo + hi) // 2
        a = n - m
        diff = comb(a + 2*c, 2*c)*G - H*comb(m, c)
        if diff == 0:
            return (n, m, c)
        if diff > 0:
            lo = m + 1
        else:
            hi = m - 1
    return None


def fixed_d(X, d):
    """Find the last m >= d with binom(X+d-m,m) >= binom(X,d)."""
    W = X + d
    target = comb(X, d)
    lo, hi = d, W // 2
    while lo < hi:
        m = (lo + hi + 1) // 2
        if compare_binomial(W - m, m, target) >= 0:
            lo = m
        else:
            hi = m - 1
    if lo >= d + 2 and compare_binomial(W - lo, lo, target) == 0:
        return (W - lo, lo, lo - d)
    return None


def verify(limit=4_000_000):
    primes = bytearray([1]) * (limit + 1)
    primes[0] = primes[1] = 0
    for r in range(2, isqrt(limit) + 1):
        if primes[r]:
            for j in range(r*r, limit + 1, r):
                primes[j] = 0

    count_c = count_d = largest_c_row = largest_d_row = 0
    for X in range(2, limit + 1):
        if primes[X]:
            previous = X
        gap = X - previous
        # Either c <= gap and X < 2*c*c + c,
        # or d <= gap and X < 1204*d.
        for c in (range(2, gap + 1) if X < 2*gap*gap + gap else ()):
            if X >= 2*c*c + c:
                continue
            count_c += 1
            largest_c_row = X
            hit = fixed_c(X, c)
            if hit is not None:
                raise ArithmeticError(hit)
        for d in range(X // 1204 + 1, gap + 1):
            count_d += 1
            largest_d_row = X
            hit = fixed_d(X, d)
            if hit is not None:
                raise ArithmeticError(hit)
    print("Row limit", limit)
    print("Fixed c tests", count_c, "Largest row", largest_c_row)
    print("Fixed d tests", count_d, "Largest row", largest_d_row)
    print("No nontrivial equal displacement with c >= 2 in the candidate set.")


if __name__ == "__main__":
    if fixed_c(15, 1) != (14, 6, 1):
        raise ArithmeticError("Fibonacci control failed")
    verify()
