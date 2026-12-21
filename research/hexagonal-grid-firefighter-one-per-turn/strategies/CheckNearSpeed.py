"""Finite checks for 'A speed obstruction for bounded-strip escapes'.

Run with Python 3, without -O. Standard library only. These checks cover
the exact spiral on all abstract profiles through width 11, selected
irregular rows, and the clock/label calculations. They do not prove the
theorem or exhibit a one-firefighter escape from the origin.
"""
from heapq import heappop, heappush
from itertools import product
from random import Random

if not __debug__:
    raise RuntimeError("Use Python without -O")


def A(x, s):
    return (x, s, 0)


def B(x, s):
    return (x, s, 1)


def neighbours(v):
    x, s, c = v
    if c:
        return A(x, s), A(x, s-1), A(x-1, s-1)
    return B(x, s), B(x, s+1), B(x+1, s+1)


def clocks(v, d):
    x, s, c = v
    return 2*x-c, 2*(x-s)+c+2*d, c-2*s, -2*x+c-2*d


def spiral(w, d):
    x, s = 0, w
    for leg, (n, dx, ds, bx, bs) in enumerate([
        (w-d, 1, -1, 0, 1), (w, -1, -2, 1, 2),
        (2*w-d, -2, -1, 1, 1), (4*w-2*d, -1, 1, 1, 0)
    ]):
        for i in range(n):
            x, s = x+dx, s+ds
            yield leg, B(x+bx, s+bs)
            if leg == 3 and i+1 == n:
                return
            yield leg, A(x, s)


def same_face(p, q):
    if p[2]:
        p, q = q, p
    assert (p[2], q[2]) == (0, 1)
    dx, ds = q[0]-p[0], q[1]-p[1]
    return sorted([dx, ds-dx, 1-ds]) in ([0, 0, 1], [-1, 1, 1])


def check_spiral(w, ds):
    d = ds[0]
    m = 10*w
    wave = {A(-ds[s], s) for s in range(w)}
    assert all(max(clocks(p, d)) <= 0 for p in wave)
    burnt = {A(x, s) for s in range(w) for x in range(-m, 1-ds[s])}
    burnt |= {v for p in burnt-wave for v in neighbours(p)
              if v[2] and 1 <= v[1] <= w}
    guards = {A(x, w) for x in range(-m, 1)}
    guards |= {B(x, 0) for x in range(-m, -d)}
    # Suppress the cut edges already traversed by the old burn.
    assert all(B(-m, s+1) in burnt for s in range(w))
    guards |= {A(-m-1, s) for s in range(w)}
    assert not (burnt & guards)
    fixed = burnt | guards
    assert all(v in fixed for u in burnt-wave for v in neighbours(u))

    def advance(front):
        new = {v for u in front for v in neighbours(u)
               if v not in burnt and v not in guards}
        assert all(v[0] >= -m for v in new)
        burnt.update(new)
        assert len(burnt) < 300*w*w
        return new

    prev = A(0, w)
    for t, (j, g) in enumerate(spiral(w, d), 1):
        assert same_face(prev, g)
        assert clocks(g, d)[j] == t
        assert g not in burnt, (w, ds, g, t)
        guards.add(g)
        wave = advance(wave)
        prev = g
    assert prev == B(3*d-8*w+1, 0)
    assert t <= 16*w
    while wave:
        wave = advance(wave)


def distances(region, seeds):
    # Compute actual earliest times on the finite induced graph.
    result = {}
    heap = []
    for p, t in seeds.items():
        heappush(heap, (t, p))
    while heap:
        t, u = heappop(heap)
        if u in result:
            continue
        result[u] = t
        for v in neighbours(u):
            if v in region and v not in result:
                heappush(heap, (t+1, v))
    assert set(result) == region
    return result


def check_band(w, k, absent_a, absent_b, rng):
    # The known track k remains present. Rows 0..n use arbitrary omissions
    # among the optional sites permitted by the known track.
    n = 16*w
    rows = range(n+1)
    a = {x for x in absent_a if k != 0}
    b = {x for x in absent_b if k != w-1}
    region = {A(x, s) for x in rows for s in range(w) if s or x not in a}
    region |= {B(x, s) for x in rows for s in range(1, w+1)
               if s < w or x not in b}
    seeds = {A(0, s): 2*rng.randrange(0, w+1) for s in range(w)
             if A(0, s) in region}
    seeds[A(0, k)] = 0
    t = distances(region, seeds)
    m = 2*w
    ra = min((j for j in a if j >= m), default=n+1)
    rb = min((j for j in b if j >= m), default=n+1)
    last = {}
    additions = {}

    def formula(start, x, j):
        return min(t[A(start, r)]+2*(x-start)+2*max(0, r-j)
                   for r in range(w) if A(start, r) in region)

    for x in range(2*w, n+1):
        for j in set(range(1, w-1)) | {k}:
            v = formula(0, x, j)
            assert t[A(x, j)] == v == t[B(x, j+1)] + 1

    for x in range(4*w, n-4*w+1):
        if x in (ra, rb):
            continue
        lower = (formula(m, x, 0)-1 if x < ra else t[A(x, 1)]+1)
        upper = (formula(m, x, w-1) if x < rb else t[B(x, w-1)]+1)
        assert t[B(x, 1)] == lower
        assert t[A(x, w-1)] == upper
        key = (x < ra, x < rb)
        offsets = (lower-2*x, upper-2*x)
        assert last.setdefault(key, offsets) == offsets
        if x-1 in (ra, rb) or x+1 in (ra, rb):
            continue
        if x in a:
            additions[A(x, 0)] = lower+1
        if x in b:
            additions[B(x, w)] = upper-1
    combined = t.copy()
    combined.update(additions)
    assert distances(set(combined), seeds) == combined


def main():
    rng = Random(20261221)
    count = 0
    for w in range(1, 12):
        for diffs in product([0, 1], repeat=w-1):
            ds = [sum(diffs[s:]) for s in range(w)]
            check_spiral(w, ds)
            count += 1
    print("Spiral profiles passed", count)
    count = 0
    for w in range(1, 9):
        for k in range(w):
            patterns = [set(), set(range(16*w+1)), {7*w}, {0, 5*w, 11*w}]
            for a, b in product(patterns, repeat=2):
                check_band(w, k, a, b, rng)
                count += 1
            for _ in range(6):
                a, b = [{i for i in range(16*w+1) if not rng.randrange(4)}
                        for _ in range(2)]
                check_band(w, k, a, b, rng)
                count += 1
    print("Irregular bands passed", count)


if __name__ == "__main__":
    main()
