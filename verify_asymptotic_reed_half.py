"""Exact finite checks for Reed's colouring conjecture up to a sublinear error.

The graph sweeps, constructed paths, moments, parameter tests and
permutation checks use only integers and rational numbers. The general
graph arguments and probability bounds are proved in the paper.
"""
import ast
from collections import Counter, defaultdict
from fractions import Fraction as Q
from itertools import combinations, permutations, product
from math import isqrt
from pathlib import Path


class Rejected(ValueError):
    pass


def need(test, reason):
    if not test:
        raise Rejected(reason)


def audit():
    tree = ast.parse(Path(__file__).read_text(encoding="utf-8"))
    allowed = {"ast", "collections", "fractions", "itertools", "math", "pathlib"}
    ban = {"exec", "eval", "compile", "__import__", "float", "complex", "import_module"}
    for n in ast.walk(tree):
        need(not isinstance(n, (ast.Assert, ast.Div)), "unsafe syntax")
        if isinstance(n, ast.Import):
            need(all(a.name in allowed for a in n.names), "imports")
        if isinstance(n, ast.ImportFrom):
            need(n.level == 0 and n.module in allowed, "imports")
        if isinstance(n, ast.Constant):
            need(type(n.value).__name__ not in ("float", "complex"), "inexact")
        if isinstance(n, ast.Name):
            need(n.id not in ban, "dynamic operation")
        if isinstance(n, ast.Attribute):
            need(n.attr not in ban, "dynamic operation")


def graph(n, edges):
    a = [set() for _ in range(n)]
    for x, y in edges:
        need(0 <= x < n and 0 <= y < n and x != y, "simple graph")
        a[x].add(y)
        a[y].add(x)
    return tuple(map(frozenset, a))


def clique(a, vs):
    return all(y in a[x] for x, y in combinations(vs, 2))


def omega(a):
    for j in range(len(a), 0, -1):
        if any(clique(a, vs) for vs in combinations(range(len(a)), j)):
            return j
    return 0


# Zero is uncoloured. Positive labels are ordered by first occurrence.
def partitions(n, row=(), used=0):
    if len(row) == n:
        yield row
        return
    for c in range(used + 2):
        yield from partitions(n, row + (c,), max(used, c))


def proper(a, f):
    return all(not c or all(y < x or f[y] != c for y in a[x])
               for x, c in enumerate(f))


def holes(f):
    return [x for x, c in enumerate(f) if c == 0]


def maxima(a, states):
    best = {}
    for f in states:
        k = max(f)
        if k == 0 or not proper(a, f):
            continue
        h = f.count(0)
        if k not in best or h < best[k][0]:
            best[k] = h, []
        if h == best[k][0]:
            best[k][1].append(f)
    # A maximum with a hole uses every palette colour.
    for k, (h, rows) in sorted(best.items()):
        if h:
            for f in rows:
                yield k, f


def arrows(a, f, x):
    occ = Counter(f[y] for y in a[x])
    return {f[y]: y for y in a[x] if f[y] and occ[f[y]] == 1}


def assignments(f, path):
    return tuple((x, f[y]) for x, y in zip(path, path[1:]))


def check_path(a, f, path):
    need(not f[path[0]] and all(f[y] for y in path[1:]), "path roles")
    need(len({f[y] for y in path[1:]}) == len(path)-1, "rainbow")
    for x, y in zip(path, path[1:]):
        need([v for v in a[x] if f[v] == f[y]] == [y], "unique neighbour")


def shift(a, f, paths, decrease=0):
    g = list(f)
    for path in paths:
        g[path[-1]] = 0
        for x, c in assignments(f, path):
            g[x] = c
    need(proper(a, g), "shift conflict")
    need(g.count(0) == f.count(0)-decrease, "hole count")
    return tuple(g)


def clash(a, f, left, right):
    return (not set(left).isdisjoint(right) or
            any(c == d and y in a[x] for x, c in assignments(f, left)
                for y, d in assignments(f, right)))


def independent_shifts(a, f, paths):
    need(not any(clash(a, f, x, y) for x, y in combinations(paths, 2)),
         "simultaneous conflict")
    return shift(a, f, paths)


def fork(a, f, left, right, i):
    """Test the two-shift construction, through the first meeting only."""
    check_path(a, f, left)
    check_path(a, f, right)
    need(left[0] != right[0], "distinct starts")
    need(len(left) == len(right) and left[-1] == right[-1], "common end")
    need(tuple(f[x] for x in left[i+1:]) == tuple(f[x] for x in right[i+1:]),
         "suffix")
    need(set(f[x] for x in left[1:i+1]).isdisjoint(f[x] for x in right[1:i+1]),
         "separate prefixes")
    need(right[i] not in a[left[i]], "adjacent recipients")
    m = next(j for j in range(i+1, len(left)) if left[j] == right[j])
    need(left[m:] == right[m:], "coalescence")
    need(set(left[:m+1]).intersection(right[:m+1]) == {left[m]}, "intersection")
    return shift(a, f, (left[:m+1], right[:m+1]), 1)


def count_suffixes(a, f, rows, w):
    j = len(rows[0])-1
    need(len(rows) <= w**j, "arrival count")
    starts, positions = Counter(), Counter()
    groups = defaultdict(dict)
    keys = set()
    for row in rows:
        seq = tuple(f[x] for x in row[1:])
        key = row[0], seq
        need(key not in keys, "determined path")
        keys.add(key)
        starts[row[0]] += 1
        for i in range(1, j):
            positions[i, seq[i-1]] += 1
        for i in range(j):
            label = f[row[i]] if i else row[i]
            groups[i, seq[i:]].setdefault(label, set()).add(row[i])
    for key, sets in groups.items():
        need(len(sets) <= w, "backward branching")
        for xs, ys in combinations(sets.values(), 2):
            need(all(y in a[x] for x in xs for y in ys), "representatives")
    need(max(starts.values()) <= w**(j-1), "per start")
    need(all(c <= w**(j-1) for c in positions.values()), "per colour")


def rich(f, arrivals, T):
    # Exact hitting-set dual of the continuation test. A single
    # forbidden start suffices, as removing more options only hurts.
    j = len(arrivals[0])-1
    sources = {r[0] for r in arrivals}
    if j == 1:
        return len(sources) >= 2
    colours = set(f[x] for r in arrivals for x in r[1:-1])
    if len(colours) <= 2*T:
        return False
    # Every smaller forbidden set extends to one of size 2T.
    by_source = defaultdict(set)
    for r in arrivals:
        by_source[r[0]].add(frozenset(f[x] for x in r[1:-1]))
    for forbidden in combinations(sorted(colours), 2*T):
        ok = sum(any(seq.isdisjoint(forbidden) for seq in options)
                 for options in by_source.values())
        if ok < 2:
            return False
    return True


def path_law(a, f, k, w, T, stats, R=None, forward=False):
    # R=None tests all extensions, with variable branching. For the theorem
    # and fixed-branching tests, every continued prefix uses exactly R.
    D = max(map(len, a))+1
    sources = holes(f)
    live = {(x,): Q(1) for x in sources}
    terminal = defaultdict(dict)
    for j in range(1, T+1):
        arrivals = defaultdict(dict)
        assignment_mass = Counter()
        for row, mass in live.items():
            g = shift(a, f, (row,))
            x = row[-1]
            need({g[z] for z in a[x] if g[z]} == set(range(1, k+1)), "missing colour")
            before = arrows(a, f, x)
            after = arrows(a, g, x)
            used = {f[z] for z in row}
            avail = sorted(set(after) - used)
            need(len(avail) >= 2*k-D+1-(j-1), "forward count")
            need(avail == sorted(set(before) - used), "extension classes")
            if R is not None:
                need(len(avail) >= R, "branch supply")
                if forward:
                    avail.sort(key=lambda colour: -before[colour])
                avail = avail[:R]
            if not avail:
                terminal[row[0]][row] = mass
                continue
            unit = mass * Q(1, len(avail))
            for c in avail:
                y = before[c]
                need(y == after[c], "new owner")
                extended = row+(y,)
                check_path(a, f, extended)
                shift(a, f, (extended,))
                arrivals[y][extended] = unit
                assignment_mass[x, c] += unit
                stats["paths"] += 1
        live = {}
        for y, data in arrivals.items():
            rows = list(data)
            count_suffixes(a, f, rows, w)
            if R is not None:
                need(all(q == Q(1, R**j) for q in data.values()), "arrival mass")
                need(sum(data.values()) <= Q(w**j, R**j), "position load")
            if j < T and rich(f, rows, T):
                stats["continued"] += len(data)
                live.update(data)
            else:
                if j < T:
                    stats["stopped"] += len(data)
                    need(len(data) <= 2*T*T*w**(j-1), "early mass")
                for path, unit in data.items():
                    terminal[path[0]][path] = unit
        if R is not None:
            need(all(q <= Q(w**(j-1), R**j) for q in assignment_mass.values()),
                 "assignment load")
    endpoint = Counter()
    for x in sources:
        need(sum(terminal[x].values()) == 1, "law mass")
        for path, q in terminal[x].items():
            endpoint[path[-1]] += q
    if R is not None:
        cap = Q(w**T, R**T) + sum(Q(2*T*T*w**(j-1), R**j) for j in range(1, T))
        need(all(q <= cap for q in endpoint.values()), "terminal mass")
    return terminal


def graph_sweep(stats):
    for n in range(1, 6):
        edges = list(combinations(range(n), 2))
        states = list(partitions(n))
        for mask in range(1 << len(edges)):
            a = graph(n, (e for i, e in enumerate(edges) if mask & (1 << i)))
            w = omega(a)
            stats["graphs"] += 1
            for k, f in maxima(a, states):
                stats["maxima"] += 1
                terminal = path_law(a, f, k, w, 3, stats)
                hs = holes(f)
                choices = [[None] + list(terminal[h]) for h in hs]
                probability = Q(0)
                for pattern in product(*choices):
                    active = [p for p in pattern if p is not None]
                    kept = [p for p in active if all(p == r or not clash(a, f, p, r)
                                                   for r in active)]
                    result = independent_shifts(a, f, kept)
                    need(set(holes(result)) == ((set(hs)-{p[0] for p in kept}) |
                                                {p[-1] for p in kept}), "parallel balance")
                    mass = Q(1, 2**len(hs))
                    for p in active:
                        mass *= terminal[p[0]][p]
                    probability += mass
                    stats["patterns"] += 1
                need(probability == 1, "round mass")
    need(stats["graphs"] == 1099, "orders one to five")


def branch_case(i, m, length, blocked=False):
    # Two branches share colours starting just after i, with first common
    # vertex at m. This deliberately need not be an optimal colouring.
    left = tuple(range(length+1))
    right = tuple(range(length+1, length+1+m)) + left[m:]
    labels = [0]+list(range(1, length+1)) + [0]
    labels.extend(length+j if j <= i else j for j in range(1, m))
    edges = list(zip(left, left[1:])) + list(zip(right, right[1:]))
    if blocked:
        edges.append((left[i], right[i]))
    a = graph(len(labels), edges)
    need(proper(a, labels), "branch input")
    return a, tuple(labels), left, right, i


def structured():
    merges = 0
    for length in range(1, 15):
        for m in range(1, length+1):
            for i in range(m):
                fork(*branch_case(i, m, length))
                merges += 1
    stats = Counter()
    # The clique certifies maximum cardinality even with three holes.
    for k, t, r in [(4, 3, 2), (9, 3, 7), (13, 4, 10)]:
        n = k+3
        a = graph(n, combinations(range(n), 2))
        f = (0,)*3 + tuple(range(1, k+1))
        data = path_law(a, f, k, n, t, stats, r)
        if t == 4:
            need(any(len(row) == 5 for row in data[0]), "deep continuation")
    need(stats["stopped"] and stats["continued"], "both decisions")
    return merges, stats


def layered():
    # A finite local test with R>W. This colouring is not assumed maximum.
    # Every forward *extension used* is checked directly. There are two
    # adjacent starts and three disjoint cliques in the next layer. At
    # depth two, one family has seven prefix colours, another has five.
    k, w, R, T = 21, 9, 12, 3
    f = [0, 0] + list(range(1, k+1))
    edges = [(0, 1)] + [(h, v) for h in (0, 1) for v in range(2, k+2)]
    for b in (2, 9, 16):
        block = list(range(b, b+7))
        edges.extend(combinations(block, 2))
        colours = {f[x] for x in block}
        for c in range(1, k+1):
            if c in colours:
                continue
            y = len(f)
            f.append(c)
            edges.extend((x, y) for x in block)
            # Each private leaf duplicates its colour at y if the same
            # colour occurs in the block, so that a prefix can move it.
            for d in range(1, k+1):
                if d != c:
                    edges.append((y, len(f)))
                    f.append(d)
    a = graph(len(f), edges)
    need(proper(a, f) and clique(a, range(9)), "layered input")
    # Later vertices each have at most eight earlier neighbours.
    need(all(sum(y < x for y in row) < w for x, row in enumerate(a)), "clique order")
    check_branch(max(map(len, a))+1, w, k, T, R)
    stats = Counter()
    law = path_law(a, f, k, w, T, stats, R, True)
    need(stats["stopped"] == 2*5*R and stats["continued"] == 2*R+2*7*R,
         "layered continuation")
    visits = [Counter() for _ in range(T+1)]
    for rows in law.values():
        for path, q in rows.items():
            for i, v in enumerate(path):
                visits[i][v] += q
    peaks = tuple(max(row.values()) for row in visits)
    need(peaks == (1, Q(2, R), Q(14, R**2), Q(14, R**3)), "layered loads")
    need(all(peak <= Q(w, R)**i for i, peak in enumerate(peaks)), "load decay")
    return stats["paths"], " ".join(map(str, peaks))


def forest_bound(rate):
    need(0 <= rate and 8*rate < 1, "forest series")
    v = Q(16*rate, 1-8*rate)
    need(v <= Q(1, 16), "forest exponent")
    return v


def forest_checks():
    # For every conflict graph through order five, an active set is a
    # Bernoulli sample. Enumerate all distinguished sets X. Upper-bound
    # the claimed exponential moment by checking the stronger 1+x bound
    # in these tests, via integer cross multiplication.
    pden = 2048
    count = 0
    for n in range(1, 6):
        edges = list(combinations(range(n), 2))
        weights = [(pden-1)**(n-bin(mask).count("1")) for mask in range(1 << n)]
        for bits in range(1 << len(edges)):
            pairs = [(1 << x) | (1 << y) for i, (x, y) in enumerate(edges)
                     if bits & (1 << i)]
            degree = max(sum(bool(e & (1 << x)) for e in pairs) for x in range(n))
            need(Q(degree, pden) <= Q(1, 512), "test density")
            z = []
            for mask in range(1 << n):
                bad = 0
                for pair in pairs:
                    if mask & pair == pair:
                        bad |= pair
                z.append(bad)
            for X in range(1 << n):
                m = bin(X).count("1")
                total = sum(w << bin(X & b).count("1") for w, b in zip(weights, z))
                need((total-pden**n)*16 <= m*pden**(n-1), "conflict moment")
                count += 1
    need(forest_bound(Q(1, 512)) == Q(2, 63), "forest endpoint")
    # Ordered rooted trees by first child and remaining forest at the root.
    trees = [1]
    for j in range(1, 65):
        trees.append(sum(trees[i]*trees[j-1-i] for i in range(j)))
        need(trees[j] <= 4**j, "shape count")
    return count


def ceil_root4(x):
    v = isqrt(isqrt(x))
    return v + (v**4 < x)


def budget(D):
    return 128*(D-1).bit_length()*ceil_root4(D**3)


def check_load(D, B, T):
    need(128*B + 256*T*T*D <= B*B, "terminal budget")


def check_branch(D, W, k, T, R):
    need(W < R <= 2*k-D+1-T, "extension budget")


def parameters():
    need(5*512 < 4096 and 128*2 <= 256, "collision coefficient")
    need(Q(128, 256) + Q(256, 4096*128**2) < 1, "arrival coefficient")
    need(Q(1, 128)-Q(1, 32) <= -Q(1, 64), "upper exponent")
    need(Q(1, 4)*Q(1, 2)-Q(1, 16) >= Q(1, 16), "conflict exponent")
    need(Q(1, 8)-Q(1, 16) >= Q(1, 16), "round progress")
    need(12 <= 2**(2*256-10*4), "local lemma base")
    cases, active = 0, 0
    for e in range(1, 221):
        for D in ((1 << e)-1, 1 << e, (1 << e)+1):
            ell = (D-1).bit_length()
            B = budget(D)
            if D == 1:
                need(B == 0, "base")
                continue
            need(1 << (ell-1) < D <= 1 << ell, "log ceiling")
            y = ceil_root4(D**3)
            need((y-1)**4 < D**3 <= y**4, "root ceiling")
            for W in sorted({1, 2, D//4, D//2, D-2*B-2, D-2*B-1, D-2*B, D-1, D}):
                if not 1 <= W <= D:
                    continue
                k0 = (D+W+1)//2
                need(k0 == D-(D-W)//2, "rounding")
                cases += 1
                k = k0+B
                if k >= D:
                    continue
                R = W+B
                T = (R*ell+B-1)//B
                check_branch(D, W, k, T, R)
                need(D > 256**4 and (64*T)**4 <= D and T <= B, "path length")
                need((T-1)*B < R*ell <= T*B, "time rounding")
                need(4096**2*T**4*D <= R*R, "interference scale")
                need((512*((T+1)**2*R+T*T*D))**2 <= R*R*D, "conditional rate")
                check_load(D, B, T)
                need((64*(10*T+4)*ell)**2*D <= B**2, "dependency exponent")
                need(2**ell >= D, "survival scale")
                active += 1
    need(active > 1000, "nontrivial cases")
    # Verify the finite geometric sum replacing all early stops.
    for w in range(1, 13):
        for R in range(w+1, w+11):
            for t in range(1, 14):
                v = sum(Q(w**(j-1), R**j) for j in range(1, t))
                need(v*(R-w) == 1-Q(w, R)**(t-1), "early sum")
    for g in range(1, 10001):
        n = 98*g+1
        need(4*(2*n*g+1) < n*n, "transversal margin")
        for d in (100*g, 100*g+1, 101*g+7):
            w = d-g
            need(d-g//2 == (d+w+1)//2, "gap invariant")
    return cases, active


def core(g, s, h, t, u, E):
    N = 100*(g+1)
    need(2 <= g <= s and 0 <= h*(N-1) <= s*N, "core domain")
    need(0 <= t <= h and 0 <= u and 0 <= h-t-2*u <= t, "maximal matching")
    ell = s+t+u-h
    m = ell-E
    need(0 <= m <= ell <= s, "core palette")
    rN = s*N-(N-2)*h
    need(2*rN-2*m*N <= 2*E*N-(N-4)*h, "heavy excess")
    need((2*N-1)*(m+1)-rN > N, "heavy margin")
    return m


def core_checks():
    cnt, tight = 0, 0
    for s in range(2, 65):
        for g in sorted({2, max(2, s//2), max(2, s-1), s}):
            den = 100*(g+1)
            for h in range(den*s//(den-1)+1):
                for t in range(h+1):
                    for u in range(max(0, (h-2*t+1)//2), (h-t)//2+1):
                        m = core(g, s, h, t, u, g//2)
                        cnt += 1
                        tight += m == 0
    for g in [2, 3, 4, 7, 11, 100, 1024]:
        eta = Q(1, 100*(g+1))
        for s in (g, 100*(g+1), 10000*(g+1)):
            h = s*100*(g+1)//(100*(g+1)-1)
            core(g, s, h, h % 2, h//2, g//2)
        need(1-eta*Q(99, 100) <= (1-eta*Q(1, 2))*(1-eta*Q(1, 3)), "outer sample")
        need(eta*Q(102, 100) <= 2*eta*(1-eta*Q(1, 3)), "inner sample")
        need((1-3*eta)*g-g+2-eta > 1, "integer slack")
    need(tight > 0, "zero spare colours")
    q, l, b, a, p = Q(1, 2), Q(1, 10), Q(1, 4), 8, Q(-1, 8)
    need(1+p-q > b > 0 and q+p > 0, "uniques")
    need(1+b < 10+p and 2+q < 10, "samples")
    need(l+p < 0 and b+p > l > 0, "position thinning")
    need(1+a < 10 and 2*a > 11, "cross edges")
    # The type I scarcity test and the omission rule use the same sample F.
    # Express scales as powers of K: D is of order K^10, |F| of order K^(10+p).
    need(1+a-(10+p) == Q(-7, 8) and b < a, "sample scarcity")
    # Let K be an eighth power so that p is rational. Check both ends
    # of the interval of D with floor(D^(1/10)) = K, at the least sample size.
    for root in range(2, 17):
        K = root**8
        for D in (K**10, (K+1)**10-1):
            A = (D+K*K-1)//(K*K)
            for gap in (2, K//2, K):
                den = 300*(gap+1)
                size = ((den-1)*D+den*root-1)//(den*root)
                need(root**2 < A < size and K*A < size-A, "sample margin")
                need(Q(K*size, size-A) < K+1, "scarce count rounding")
    # Test the inclusion for small samples by number of available positions.
    # A colour with fewer than b choices is heavy and scarce. Omit these
    # first and then as many other scarce colours as the budget permits.
    for size in range(2, 17):
        for threshold in range(2, size+1):
            for reserve in range(1, threshold):
                for free in range(size+1):
                    heavy = size-free >= size-reserve
                    scarce = free < threshold
                    need((free >= reserve or heavy) and (not heavy or scarce),
                         "sample inclusion")
    for ell in range(65):
        for m in range(ell+1):
            for scarce in range(ell+1):
                for first in range(min(scarce, m)+1):
                    remaining = scarce-first-min(m-first, scarce-first)
                    need(0 <= remaining <= ell-m, "scarce lists left")
    return cnt, tight


def swap_image(board, perm, x, y):
    # A legal swap must preserve every event-avoidance not touching x or c.
    c = perm[x]
    out = list(perm)
    out[x], out[y] = out[y], out[x]
    need(x != y and all(c0 in board[v] for v, c0 in enumerate(out)), "forbidden swap")
    need(all(v == x or new == c or new == perm[v] for v, new in enumerate(out)),
         "nonneighbour preservation")
    z = out.index(c)
    out[x], out[z] = out[z], out[x]
    need(tuple(out) == perm, "swap inverse")


def boards():
    switches = 0
    for n in range(1, 5):
        per = tuple(range(n))
        off = [(i, j) for i in per for j in per if i != j]
        # Every allowed bijection becomes the identity under a column permutation.
        for mask in range(1 << len(off)):
            board = [{x} for x in per]
            for i, (x, y) in enumerate(off):
                if mask & (1 << i):
                    board[x].add(y)
            for x in per:
                possible = [y for y in per if y != x and x in board[y] and y in board[x]]
                need(len(possible) >= sum(x in b for b in board)-(n-len(board[x]))-1,
                     "swap supply")
                for y in possible:
                    swap_image(board, per, x, y)
                    switches += 1
    for rows in product(range(8), repeat=3):
        cap = max(3-bin(r).count("1") for r in rows)
        if min(sum(bool(r & (1 << c)) for r in rows) for c in range(3)) > cap:
            need(any(all(r & (1 << c) for r, c in zip(rows, perm))
                     for perm in permutations(range(3))), "Hall board")
    return switches


def negative_controls():
    passed = []

    def reject(reason, func, *args):
        try:
            func(*args)
        except Rejected as err:
            need(str(err) == reason, "unintended rejection of "+reason)
            passed.append(reason)
        else:
            raise Rejected("accepted mutation "+reason)

    reject("unique neighbour", check_path,
           graph(3, [(0, 1), (0, 2)]), (0, 1, 1), (0, 1))
    reject("rainbow", check_path,
           graph(4, [(0, 1), (1, 2), (2, 3)]), (0, 1, 2, 1), (0, 1, 2, 3))
    reject("path roles", check_path, graph(2, [(0, 1)]), (1, 2), (0, 1))
    a, f, left, right, i = branch_case(2, 5, 7, True)
    reject("adjacent recipients", fork, a, f, left, right, i)
    a, f, left, right, i = branch_case(1, 2, 3)
    reject("distinct starts", fork, a, f, left, left, i)
    reject("separate prefixes", fork, a, f, left, right, 2)
    # Same assignment next to the competing one, even on disjoint paths.
    a = graph(4, [(0, 1), (0, 2), (1, 3)])
    reject("simultaneous conflict", independent_shifts, a, (0, 0, 1, 1),
           [(0, 2), (1, 3)])
    reject("shift conflict", shift, a, (0, 0, 1, 1), [(0, 2), (1, 3)])
    # A nonmaximum colouring violates the very first clique test.
    a = graph(3, [(0, 2), (1, 2)])
    reject("representatives", count_suffixes, a, (0, 0, 1), [(0, 2), (1, 2)], 2)
    reject("extension budget", check_branch, 100, 20, 66, 4, 30)
    reject("terminal budget", check_load, 10000, 200, 20)
    reject("forest exponent", forest_bound, Q(1, 64))
    reject("maximal matching", core, 6, 6, 6, 1, 0, 3)
    reject("core palette", core, 6, 6, 6, 0, 3, 4)
    reject("heavy margin", core, 6, 6, 0, 0, 0, 4)
    reject("forbidden swap", swap_image, [{0, 1}, {1}], (0, 1), 0, 1)
    need(len(set(passed)) == len(passed) == 16, "negative coverage")
    return len(passed)


def main():
    audit()
    print("AST: assertions 0, dynamic operations 0, inexact literals 0, true divisions 0")
    print("semantic negative controls rejected", negative_controls())
    stats = Counter()
    graph_sweep(stats)
    print("labelled graphs", stats["graphs"], "maximum partial states with holes", stats["maxima"])
    print("paths", stats["paths"], "parallel outcomes", stats["patterns"])
    forks, deep = structured()
    print("paired shifts", forks, "fixed-branch paths", deep["paths"],
          "continued", deep["continued"], "early stops", deep["stopped"])
    npaths, peaks = layered()
    print("layered local paths", npaths, "peak loads", peaks)
    print("conflict moments", forest_checks())
    pairs, active = parameters()
    print("parameter pairs", pairs, "nontrivial", active)
    cores, tight = core_checks()
    print("core tuples", cores, "without spare colours", tight, "switches", boards())
    print("PASS")


if __name__ == "__main__":
    main()

