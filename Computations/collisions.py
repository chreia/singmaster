"""Check the collision diagram using only the Python standard library.

Usage: python3 Computations/collisions.py [path-to-figure]
With --write, replace only the plotted coordinates in the TikZ source.
Enumeration uses integers. The contour drawing uses log gamma.
"""

import argparse
from collections import defaultdict
from math import comb, lgamma, log, log10
from pathlib import Path
import re


def collisions(limit):
    first, multiple = {}, defaultdict(list)
    for n in range(4, limit + 1):
        t = n
        for m in range(2, n // 2 + 1):
            t = t * (n - m + 1) // m
            if t in first:
                if not multiple[t]:
                    multiple[t].append(first[t])
                multiple[t].append((n, m))
            else:
                first[t] = (n, m)
    return dict(sorted(multiple.items()))


def logbinom(n, m):
    return lgamma(n + 1) - lgamma(m + 1) - lgamma(n - m + 1)


def solve(fun, target, lo, hi):
    if not fun(lo) <= target <= fun(hi):
        raise ValueError((target, lo, hi))
    for _ in range(60):
        mid = (lo + hi) / 2
        if fun(mid) < target:
            lo = mid
        else:
            hi = mid
    return (lo + hi) / 2


def curve(t):
    """Trace the left half of the indicated contour in log coordinates."""
    h = log(t)
    end = solve(lambda m: logbinom(2*m, m), h, 2, 1000)
    start = 2
    if logbinom(8000, 2) < h:
        start = solve(lambda m: logbinom(8000, m), h, 2, end)
    y, ymax = log10(start), log10(end)
    points = []
    step = 0.01
    while y < ymax - step / 2:
        m = 10**y
        n = solve(lambda x: logbinom(x, m), h, 2*m, 9000)
        points.append((log10(n), y))
        y += step
    points.append((log10(2*end), ymax))
    return points


def coordinates(t):
    return " ".join(f"({x:.6f},{y:.6f})" for x, y in curve(t))


def drawing(source, values):
    fib = {3003, comb(104, 39), comb(714, 272)}
    if set(values) != fib | {120, 210, 1540, 7140, 11628, 24310}:
        raise ValueError("Unexpected set of repeated values")
    ordered = sorted(set(values) - fib) + sorted(fib)
    lines = iter(ordered)

    def replace_curve(match):
        body = coordinates(next(lines)).split()
        return "coordinates {" + "\n      ".join(
            " ".join(body[j:j+4]) for j in range(0, len(body), 4)
        ) + "};"

    data, count = re.subn(r"coordinates \{[^}]*\};", replace_curve, source)
    if count != len(ordered):
        raise ValueError("Unexpected number of level curves")
    nodes = []
    for t in ordered:
        for n, m in values[t]:
            assert comb(n, m) == t
            symbol = "dot" if t in fib and (n, m) != (78, 2) else "ring"
            nodes.append(f"  \\node[{symbol}] at ({log10(n):.6f},{log10(m):.6f}) {{}};")
    first = data.index(r"  \node[ring]")
    last = data.index(r"  \node[tag,anchor=base east]", first)
    return data[:first] + "\n".join(nodes) + "\n" + data[last:]


def check(source, values):
    """Allow a single final decimal of platform-dependent rounding."""
    expected = drawing(source, values)
    def split(text):
        return re.split(r"([0-9]+\.[0-9]{6})", text)
    left, right = split(source), split(expected)
    if left[::2] != right[::2] or any(abs(float(a) - float(b)) > 1.01e-6
                                      for a, b in zip(left[1::2], right[1::2])):
        raise ValueError("The plotted coordinates differ from the recomputed data")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("figure", nargs="?", type=Path,
                        default=Path(__file__).resolve().with_name("collisions.tex"))
    parser.add_argument("--write", action="store_true")
    args = parser.parse_args()
    values = collisions(1000)
    if sorted(map(len, values.values())) != [2]*8 + [3]:
        raise ValueError("Unexpected multiplicities")
    data = args.figure.read_text()
    if args.write:
        data = drawing(data, values)
        args.figure.write_text(data)
    check(data, values)
    for t, points in values.items():
        print(f"{t if t < 10**6 else 'C' + str(points[-1])}  {points}")
    print("Checked rows through 1000. 9 repeated values, 19 positions, 9 contours.")


if __name__ == "__main__":
    main()
