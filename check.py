"""Direct integer evaluation of the certificate in sections 5 and 6."""
import csv
from pathlib import Path


def rows():
    with Path(__file__).with_name("certificate.csv").open(newline="") as data:
        reader = csv.reader(data)
        if next(reader) != ["p", "lo", "hi", "a", "b", "min_W"]:
            raise ValueError("unexpected certificate header")
        return [tuple(map(int, row)) for row in reader]


def miss(m, s):
    d = s % 2
    k = m - s // 2 - d
    if k == 0:
        return 2
    u, w = divmod(m - d, k)
    return (u + 1) ** (k - w) * (u + 2) ** w


def surplus(p, q, a, b):
    m = p + 1
    M, H = 2 * m, 2 ** m

    def g(lo, hi):
        return min(1000 * (H - miss(m, s)) - H * (a * s + b * (s % 2))
                   for s in range(lo, hi + 1))

    tail = g(1, q)
    if tail < 0:
        raise ValueError(("negative last block", p, q))
    return ((p - 1) * g(q, M - 1) + 2 * g(q, q)
            + (2 * p - 2) * g(max(1, 2 * q - M), q) + 2 * p * tail
            + H * (a * M * (M - 1) + b * M - 1000 * (3 * p - 1)))


def check():
    remaining = {(p, q) for p in (5, 7, 11, 13) for q in range(1, 2*p+2)}
    for p, lo, hi, a, b, target in rows():
        vals = []
        for q in range(lo, hi + 1):
            remaining.remove((p, q))
            vals.append(surplus(p, q, a, b))
        if min(vals) != target or target <= 0:
            raise ValueError(("invalid surplus", p, lo, hi, min(vals), target))
        print(f"p={p:2} q={lo:2}..{hi:2}   minimum W={target}")
    if remaining:
        raise ValueError(("missing cases", remaining))


if __name__ == "__main__":
    check()
