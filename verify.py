"""Independent rational check of the proof inequalities. Standard library only."""
from fractions import Fraction as Q
from functools import lru_cache
from pathlib import Path
import csv


def require(condition, detail):
    if not condition:
        raise ValueError(detail)


@lru_cache(None)
def path_product(vertices, paths):
    """Maximum number of avoiding choices on paths, allowing spare vertices."""
    if paths == 0:
        return 1
    return max(((size+1) * path_product(vertices-size, paths-1)
                for size in range(1, vertices+1)), default=0)


def failure_bound(p, multiplicity):
    # Count components by edges. Try all cycle and marked-path lengths.
    vertices = p+1
    edges, mark = divmod(multiplicity, 2)
    possibilities = []
    for cycles in range(1+edges//p):
        spare = vertices - cycles*p
        for marked in (range(1, spare+1) if mark else (0,)):
            free = spare - marked
            free_edges = edges - p*cycles - max(0, marked-1)
            if not 0 <= free_edges <= free:
                continue
            paths = free - free_edges
            if free and not paths:
                continue
            possibilities.append((2 ** cycles) * path_product(free, paths))
    # A multiplicity can be impossible. Keeping it with hit probability
    # one in a relaxed block cannot remove any feasible assignment.
    return Q(max(possibilities, default=0), 2**vertices)


def verify_certificate():
    # Directly price each of the first 5p-1 sorted positions in probability
    # units. Use independent input parsing and no claimed row minima.
    table = {}
    with Path(__file__).with_name("certificate.csv").open() as stream:
        for item in csv.DictReader(stream):
            for q in range(int(item["lo"]), int(item["hi"])+1):
                key = int(item["p"]), q
                require(key not in table, key)
                table[key] = Q(int(item["a"]),1000), Q(int(item["b"]),1000)

    worst = []
    for p in (5,7,11,13):
        M = 2*(p+1)
        prob = {s: 1 - failure_bound(p, s) for s in range(1, M)}
        for q in range(1, M):
            x, y = table.pop((p,q))
            net = {s: value-x*s-y*(s%2) for s,value in prob.items()}
            require(all(net[s] >= 0 for s in net if s<=q), ("tail",p,q))
            E = x*(M*M-M)+y*M
            for position in range(1, 5*p):
                allowed = [s for s in net
                           if (position > p+1 or s >= q)
                           and (position < p or s <= q)
                           and (position >= 3*p or s >= 2*q-M)]
                E += min(net[s] for s in allowed)
            require(E > 3*p-1, ("expectation",p,q,E))
            worst.append((E-(3*p-1),p,q))
    require(not table and len(worst)==76, "coverage")
    margin,p,q = min(worst)
    print(f"Independent path recursion passed 76 cutoffs. Least excess {margin} at p={p}, q={q}.")


def verify_estimates():
    # Check the constant rational inequalities. The noninteger exponents
    # in the proof are rounded down for these bounds.
    r = Q(3,4)
    require(r**12 < Q(1,30) and r**11 < Q(1,20), "chords")
    for power,pct in [(7,86),(8,89),(11,95)]:
        require(1-r**power >= Q(pct,100), ("popular",power))
    require(14*3 < 50 and 11*5 < (6+25)*2, "popular surplus")
    # Quadratic identities checked on interpolation grids in P and z=cP.
    # Denominators have been cleared. Each variable has degree at most 2.
    for P in (17,18,19):
        for z in (P,2*P,3*P,4*P):
            M, T = 2*z+2, 2*z+P
            if z==P:
                L,R,a = 5*P,Q(2*M,3),Q(43,60)
                poly = Q(10*P**2-126*P+512,180)
            else:
                L,R,a = 3*z+P,Q(3*M,4),Q(7,10)
                poly = Q(23*z*z+70*z-45*z*P+111-41*P,40)
            delta = (Q(L-1,4)-T+1)*(R-2) + a*(M*(M-1)-2*(L-1)-(z-1)*(M-R))
            require(poly==delta, ("chord identity",P,z))
    require(126**2 < 4*10*512 and 23*2>45 and 70*2>41, "positivity")
    print("General estimate constants and polynomial identities passed.")


if __name__ == "__main__":
    verify_certificate()
    verify_estimates()
