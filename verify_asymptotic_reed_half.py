"""Exact finite checks for Reed's colouring conjecture up to a square-root error.

Zero denotes a hole, and positive integers denote colours. All probabilities
are rational or represented by counts with a common denominator. The
asymptotic estimates and existence arguments are proved in the manuscript.
"""
import ast
from collections import Counter, defaultdict
from fractions import Fraction as Q
from itertools import combinations, combinations_with_replacement, permutations, product
from math import factorial, isqrt
from pathlib import Path


class Rejection(ValueError):
    pass


def require(ok, reason):
    if not ok:
        raise Rejection(reason)


def audit():
    good = {"ast", "collections", "fractions", "itertools", "math", "pathlib"}
    banned = {"eval", "exec", "compile", "__import__", "float", "complex", "import_module",
              "truediv", "itruediv", "getattr", "setattr", "delattr", "globals",
              "locals", "vars", "breakpoint", "__truediv__", "__rtruediv__"}
    for node in ast.walk(ast.parse(Path(__file__).read_text(encoding="utf-8"))):
        require(not isinstance(node, (ast.Assert, ast.Div)), "syntax")
        if isinstance(node, ast.Constant):
            require(type(node.value).__name__ not in ("float", "complex"), "literal")
        if isinstance(node, ast.Name):
            require(node.id not in banned, "name")
        if isinstance(node, ast.Attribute):
            require(node.attr not in banned, "attribute")
        if isinstance(node, ast.alias):
            require(node.name not in banned and node.asname not in banned, "import name")
        if isinstance(node, ast.Import):
            require(all(t.name in good for t in node.names), "module")
        if isinstance(node, ast.ImportFrom):
            require(node.level == 0 and node.module in good, "module")


def graph(n, edges):
    a = [set() for _ in range(n)]
    for x, y in edges:
        require(x != y and 0 <= x < n and 0 <= y < n, "simple")
        a[x].add(y)
        a[y].add(x)
    return tuple(map(frozenset, a))


def graphs(n):
    edges = list(combinations(range(n), 2))
    for bits in range(1 << len(edges)):
        yield graph(n, (e for j, e in enumerate(edges) if bits >> j & 1))


def clique(a, xs):
    return all(x in a[y] for x, y in combinations(xs, 2))


def omega(a):
    for t in range(len(a), 0, -1):
        if any(clique(a, xs) for xs in combinations(range(len(a)), t)):
            return t
    return 0


def proper(a, lists, f):
    return all(not c or (c in lists[x] and all(y > x or f[y] != c for y in a[x]))
               for x, c in enumerate(f))


def holes(f):
    return tuple(x for x, c in enumerate(f) if not c)


def maxima(a, lists):
    # Depth first over all partial assignments, pruning only below the
    # attained size. For a full colouring the tests with holes are vacuous.
    n = len(a)
    best, rows = n+1, []
    left = [[y for y in neighbours if y < x] for x, neighbours in enumerate(a)]
    f = [0]*n

    def visit(x, miss):
        nonlocal best
        if miss > best or not best:
            return
        if x == n:
            if miss < best:
                best = miss
                rows.clear()
            rows.append(tuple(f))
            return
        for c in lists[x]:
            if all(f[y] != c for y in left[x]):
                f[x] = c
                visit(x+1, miss)
        f[x] = 0
        visit(x+1, miss+1)
    visit(0, 0)
    require(best <= n and rows, "maximum search")
    return rows if best else ()


def arrows(a, lists, f, x):
    count = Counter(f[y] for y in a[x])
    return {f[y]: y for y in a[x] if f[y] in lists[x] and count[f[y]] == 1}


def writes(f, row):
    return tuple((x, f[y]) for x, y in zip(row, row[1:]))


def path_test(a, lists, f, row):
    require(not f[row[0]] and all(f[v] for v in row[1:]), "path roles")
    require(len(set(f[v] for v in row[1:])) == len(row)-1, "rainbow")
    for x, y in zip(row, row[1:]):
        require(f[y] in lists[x], "list permission")
        require([z for z in a[x] if f[z] == f[y]] == [y], "singleton")


def shift(a, lists, f, paths, gain=0):
    g = list(f)
    for row in paths:
        g[row[-1]] = 0
        for x, c in writes(f, row):
            g[x] = c
    require(proper(a, lists, g), "shift legality")
    require(g.count(0) == f.count(0)-gain, "shift gain")
    return tuple(g)


def conflict(a, f, p, q):
    return not set(p).isdisjoint(q) or any(
        c == d and x in a[y] for x, c in writes(f, p) for y, d in writes(f, q))


def simultaneous(a, lists, f, paths):
    require(not any(conflict(a, f, p, q) for p, q in combinations(paths, 2)),
            "parallel conflict")
    g = shift(a, lists, f, paths)
    require(set(holes(g)) == (set(holes(f))-{p[0] for p in paths}) |
            {p[-1] for p in paths}, "neighbourhood balance")


def word(f, row):
    # A negative symbol records the starting vertex, positive ones are colours.
    return tuple(f[v] for v in row[-2:0:-1])+(-row[0]-1,)


def tree(a, f, rows, w, stats):
    branches = defaultdict(lambda: defaultdict(set))
    seen = set()
    for row in rows:
        code = word(f, row)
        require(code not in seen and len(code) == len(row)-1, "word injectivity")
        seen.add(code)
        for i, symbol in enumerate(code):
            branches[code[:i]][symbol].add(row[-2-i])
    for key, choices in branches.items():
        require(key not in seen, "terminal prefix")
        if min(choices) < 0 < max(choices):
            stats["mixed"] += 1
        for s, t in combinations(choices, 2):
            require(all(y in a[x] for x in choices[s] for y in choices[t]),
                    "clique representatives")
        require(len(choices) <= w, "tree width")
    height = max(map(len, seen))
    require(sum(w**(height-len(u)) for u in seen) <= w**height, "prefix weights")
    stats["trees"] += 1


def extensions(a, lists, f, row, D):
    g = shift(a, lists, f, [row])
    x = row[-1]
    require(set(lists[x]) <= {g[y] for y in a[x]}, "unseen colour")
    used = {f[y] for y in row}
    old = {c: v for c, v in arrows(a, lists, f, x).items() if c not in used}
    new = {c: v for c, v in arrows(a, lists, g, x).items() if c not in used}
    require(old == new, "unchanged owners")
    require(len(old) >= 2*len(lists[x])-D+2-len(row), "extensions")
    return sorted(old.values())


def small_paths(a, lists, f, w, stats, local):
    require(proper(a, lists, f), "input maximum")
    D = 1+max(map(len, a))
    hs = holes(f)
    # Open exactly those vertices with two distinct one-step prefixes.
    # Such prefixes can avoid any suffix and the other start.
    first = {h: extensions(a, lists, f, (h,), D) for h in hs}
    rich = {x for x, t in Counter(y for ys in first.values() for y in ys).items() if t >= 2}
    arrivals = defaultdict(list)
    end = defaultdict(list)

    # At most three choices at each of three steps. Units of 6^(-3)
    # represent every cylinder probability exactly, even for early stops.
    unit = 6**3

    def explore(row, prob):
        x = row[-1]
        options = first[x] if len(row) == 1 else extensions(a, lists, f, row, D)
        if not options:
            stats["stationary"] += len(row) == 1
            end[row[0]].append((row, prob))
            return
        for y in options:
            nxt = row+(y,)
            q, rem = divmod(prob, len(options))
            require(not rem and q > 0, "exact branch mass")
            stats["depth", len(row)] += 1
            path_test(a, lists, f, nxt)
            shift(a, lists, f, [nxt])
            stats["paths"] += 1
            arrivals[y].append(nxt)
            if y in rich and len(nxt) < 4:
                explore(nxt, q)
            else:
                end[row[0]].append((nxt, q))
    for h in hs:
        explore((h,), unit)
    for rows in arrivals.values():
        tree(a, f, rows, w, stats)
        if len({len(r) for r in rows}) > 1:
            variable_weights(a, f, rows, local, 4)
            stats["weighted"] += 1
    space = [[(None, unit)]+end[h] for h in hs]
    total = 0
    for outcome in product(*space):
        active = [r for r, _ in outcome if r]
        kept = [r for r in active if all(t == r or not conflict(a, f, r, t)
                                        for t in active)]
        simultaneous(a, lists, f, kept)
        p = 1
        for _, q in outcome:
            p *= q
        total += p
        stats["outcomes"] += 1
    require(total == (2*unit)**len(hs), "round mass")


def separated(a, main, extra):
    for v, rv in enumerate(extra):
        require(not rv.intersection(main[v]), "own reserve")
        require(all(not rv.intersection(main[u]) for u in a[v]), "reserve overlap")


def complete(a, lists, main, extra, f):
    separated(a, main, extra)
    require(proper(a, main, f), "main assignment")
    hs = set(holes(f))
    require(all(len(a[v] & hs) < len(extra[v]) for v in hs), "reserve size")
    finish_holes(a, lists, extra, f, hs)


def finish_holes(a, lists, extra, f, hs):
    g = list(f)
    for x in sorted(hs):
        g[x] = min(extra[x]-{g[y] for y in a[x]})
    require(all(g) and proper(a, lists, g), "reserve completion")


def component_splits(a, lists, stats):
    # All bits on all colour-occurrence components, including those of size 1.
    components = []
    for c in range(1, 4):
        todo = {v for v, row in enumerate(lists) if c in row}
        while todo:
            q = [todo.pop()]
            for x in q:
                found = a[x] & todo
                q.extend(found)
                todo.difference_update(found)
            components.append((c, q))
    valid = set()
    for bits in range(1 << len(components)):
        spare = [set() for _ in a]
        for i, (c, comp) in enumerate(components):
            if bits >> i & 1:
                for x in comp:
                    spare[x].add(c)
        main = [set(row)-y for row, y in zip(lists, spare)]
        separated(a, main, spare)
        stats["splits"] += 1
        if all(main) and all(spare):
            valid.add(tuple(tuple(sorted(r)) for r in main))
            # Every proper partial main assignment meeting the hole requirement.
            for f in product(*[(0,)+tuple(m) for m in main]):
                hs = set(holes(f))
                if hs and all(len(a[v] & hs) < len(spare[v]) for v in hs) and proper(a, main, f):
                    # Separation, main propriety and the hole condition
                    # have all been tested above for this split.
                    finish_holes(a, lists, spare, f, hs)
                    stats["completions"] += 1
    # Independently reconstruct the successful splits from incidence constraints.
    possible = [[tuple(c for i, c in enumerate(row) if mask >> i & 1)
                 for mask in range(1, (1 << len(row))-1)] for row in lists]
    check = set()
    for main in product(*possible):
        if all(all((set(lists[x])-set(main[x])).isdisjoint(main[y]) for y in a[x])
               for x in range(len(a))):
            check.add(main)
    require(valid == check, "component equivalence")


def sweep():
    stats = Counter()
    for n in range(1, 6):
        family = [tuple(i+1 for i in range(3) if mask >> i & 1)
                  for mask in range(1, 8) if n < 5 or mask in (3, 5, 6)]
        nd = 0
        for a in graphs(n):
            stats["graphs"] += 1
            w = omega(a)
            local = [max(t for t in range(1, w+1) if any(x in group and clique(a, group)
                     for group in combinations(range(n), t))) for x in range(n)]
            # All labelled graphs are used. Sorting lists loses no case
            # up to simultaneous relabelling of vertices and graph.
            for lists in combinations_with_replacement(family, n):
                mult = factorial(n)
                for cnt in Counter(lists).values():
                    mult //= factorial(cnt)
                nd += mult
                stats["instances"] += 1
                if n < 5:
                    component_splits(a, lists, stats)
                for f in maxima(a, lists):
                    stats["maximum"] += 1
                    if len(set(lists)) > 1:
                        stats["varying"] += 1
                    small_paths(a, lists, f, w, stats, local)
        require(nd == (1 << (n*(n-1)//2))*len(family)**n, "label coverage")
        stats["equivalent"] += nd
    require(stats["graphs"] == 1099 and min(stats[k] for k in
            ["mixed", "completions", "varying", "outcomes"]) > 0, "small coverage")
    return stats


def pair_shift(a, lists, f, left, right, t):
    for row in (left, right):
        path_test(a, lists, f, row)
    require(0 < t < min(len(left), len(right)), "suffix length")
    require(left[0] != right[0], "two starts")
    require(left[-1] == right[-1] and
            [f[x] for x in left[-t:]] == [f[y] for y in right[-t:]], "suffix")
    require(set(f[x] for x in left[1:-t]).isdisjoint(f[y] for y in right[1:-t]),
            "prefix intersection")
    require(left[-t-1] not in a[right[-t-1]], "adjacent recipients")
    m = next(i for i in range(-t, 0) if left[i] == right[i])
    require(left[m:] == right[m:], "tail uniqueness")
    p, q = left[:len(left)+m+1], right[:len(right)+m+1]
    require(set(p) & set(q) == {left[m]}, "first meeting")
    return shift(a, lists, f, [p, q], 1)


def fork_case(i, j, t, meet, blocked=False):
    # Two prefixes of independent lengths i and j. New private colours
    # at each vertex make the lists distinct. Only local arrow facts apply.
    p = tuple(range(i+t+1))
    q = tuple(range(len(p), len(p)+j+meet))+p[i+meet:]
    f = (0,)+tuple(range(1, i+t+1))+(0,)+tuple(range(100, 100+j))+tuple(range(i+1, i+meet))
    edges = list(zip(p, p[1:]))+list(zip(q, q[1:]))
    if blocked:
        edges.append((p[i], q[j]))
    a = graph(len(f), edges)
    lists = [{200+v, c} - {0} for v, c in enumerate(f)]
    for x, y in edges:
        if f[y]:
            lists[x].add(f[y])
    require(proper(a, lists, f), "fork input")
    return a, lists, f, p, q, t


def forks():
    count = mixed = 0
    for i, j, t in product(range(8), range(8), range(1, 10)):
        for meet in range(1, t+1):
            pair_shift(*fork_case(i, j, t, meet))
            count += 1
            mixed += (i == 0) != (j == 0)
    return count, mixed


def weighted_test(a, lists, f, w, R, T, theta, stats):
    """Run the actual opening, rejection and normalization rules at toy scales.

    The fixed branching factor is checked directly. We test the tree width,
    including for fixtures where the analytic sufficient margins are absent.
    """
    require(proper(a, lists, f), "weighted input")
    D = 1+max(map(len, a))
    full, children = [], {}
    hs = holes(f)
    q = {}

    def build(row):
        if len(row) == T+1:
            full.append(row)
            return
        opts = extensions(a, lists, f, row, D)
        require(len(opts) >= R, "weighted supply")
        children[row] = [row+(y,) for y in opts[-R:]]
        for nxt in children[row]:
            path_test(a, lists, f, nxt)
            shift(a, lists, f, (nxt,))
            build(nxt)
    for h in hs:
        build((h,))
    require(len(full) == len(hs)*R**T, "full sample")

    def admissible(row):
        return all(x in q and 8*sum(q[x][f[y]] for y in row[i+1:]) <= 1
                   for i, x in enumerate(row) if 0 < i < len(row)-1)

    def walk(row):
        for nxt in children.get(row, ()):
            if admissible(nxt):
                arrivals[nxt[-1]].append(nxt)
                if nxt[-1] in q:
                    walk(nxt)
    mass = [Q(1, R**i) for i in range(T+1)]
    while True:
        arrivals = defaultdict(list)
        for h in hs:
            walk((h,))
        opened = False
        # Open the first qualifying vertex. Rebuild after every opening.
        for x, rows in sorted(arrivals.items()):
            if x in q:
                continue
            total = sum(mass[len(r)-1] for r in rows)
            if total < theta:
                continue
            tree(a, f, rows, w, stats)
            marginal = Counter()
            for row in rows:
                unit = mass[len(row)-1] * total**-1
                for s in word(f, row):
                    marginal[s] += unit
            require(sum(marginal.values()) <= T and not marginal[f[x]], "word mass")
            q[x] = marginal
            opened = True
            stats["openings"] += 1
            break
        if not opened:
            break
    for x, rows in arrivals.items():
        tree(a, f, rows, w, stats)
        total = sum(mass[len(r)-1] for r in rows)
        if x not in q:
            require(total < theta, "closed mass")
        if R > w:
            require(total <= 1, "pooled visits")
            symbols = Counter()
            for row in rows:
                for s in word(f, row):
                    symbols[s] += mass[len(row)-1]
            require(max(symbols.values()) <= Q(1, R-w), "pooled symbol")
    accepted = Counter()
    endpaths = Counter()
    for row in full:
        m = next((i for i in range(1, T+1) if row[i] not in q), T)
        path = row[:m+1]
        if not admissible(path):
            stats["rejected"] += 1
            continue
        accepted[path[0]] += 1
        endpaths[path] += 1
        stats["accepted"] += 1
        stats["early"] += m < T
    require(all(accepted[h] for h in hs), "nonempty law")
    visits, ends, moves, check = Counter(), Counter(), Counter(), Counter()
    for row, cnt in endpaths.items():
        require(cnt == R**(T+1-len(row)), "cylinder weight")
        weight = Q(cnt, accepted[row[0]])
        check[row[0]] += weight
        ends[row[-1]] += weight
        for v in row:
            visits[v] += weight
        for x, c in writes(f, row):
            moves[x, c] += weight
    require(all(check[h] == 1 for h in hs), "conditioning")
    if R > w:
        require(min(accepted.values())*2 >= R**T, "retention")
        require(max(visits.values()) <= 2 and max(moves.values())*R <= 2, "load")
        require(max(ends.values()) <= 2*max(theta, Q(w, R)**T), "end load")
    return max(visits.values()), max(moves.values()), max(ends.values())


def weighted():
    stats = Counter()
    # The common palette of size 11 certifies maximality on the clique.
    f = (0,)*8+tuple(range(1, 12))
    a = graph(len(f), combinations(range(len(f)), 2))
    lists = [set(range(1, 12)) for _ in f]
    for h in range(8):
        lists[h].remove(1+h % 2)
    weighted_test(a, lists, f, len(f), 8, 4, Q(1, 2), stats)
    require(stats["rejected"] > 0, "tail rejection coverage")
    # A layered local fixture with R>W. The two starts are adjacent. Later
    # cliques have four or two vertices, so both stopping decisions occur.
    # We make no maximality claim here and check every extension used.
    R = 12
    f = [0, 0]+list(range(1, R+1))
    lists = [set(range(1, R+1)) for _ in range(2)]
    lists.extend({i} | set(range(21, 33)) for i in range(1, R+1))
    edges = [(0, 1)]+list(product((0, 1), range(2, R+2)))
    for x, t in [(2, 4), (6, 4), (10, 2), (12, 2)]:
        edges.extend(combinations(range(x, x+t), 2))
        for c in range(21, 33):
            y = len(f)
            edges.extend((v, y) for v in range(x, x+t))
            f.append(c)
            lists.append({c} | set(range(41, 53)))
            for d in range(41, 53):
                edges.append((y, len(f)))
                f.append(d)
                lists.append({d})
    a = graph(len(f), edges)
    require(clique(a, range(6)) and all(sum(y < x for y in ns) < 6
            for x, ns in enumerate(a)), "layer width")
    loads = weighted_test(a, lists, tuple(f), 6, R, 3, Q(1, 20), stats)
    require(stats["early"] == 2*4*R**2 and loads == (1, Q(1, R), Q(1, 36)),
            "layer outcomes")
    return stats, loads


def dp_fixture():
    # b=1, c=2. Enumerate the seven base entries, optimizing the five
    # private pairs independently for each base assignment.
    core = [(0, 1), (2, 3), (0, 4), (1, 4), (2, 5), (3, 5)]
    forbid = {e: {(1, 1)} for e in core}
    forbid.update({e: {(2, 2)} for e in combinations((4, 5, 6), 2)})
    base = list(forbid)
    pins = (0, 1, 2, 3, 6)
    for i, u in enumerate(pins):
        x = 7+2*i
        c = 1 if u == 6 else 2
        forbid[u, x] = forbid[u, x+1] = {(c, c)}
        forbid[x, x+1] = {(1, 1), (2, 2)}
    a = graph(17, forbid)
    for pairs in forbid.values():
        require(len(pairs) == len({x for x, _ in pairs}) == len({y for _, y in pairs}),
                "matching")
    require(clique(a, [4, 5, 6]) and not any(clique(a, xs)
            for xs in combinations(range(17), 4)), "DP clique")
    best = cases = 0
    for row in product(range(3), repeat=7):
        if any((row[u], row[v]) in forbid[u, v] for u, v in base):
            continue
        cases += 1
        total = 7-row.count(0)
        for i, u in enumerate(pins):
            x = 7+2*i
            total += max(int(c > 0)+int(d > 0) for c, d in product(range(3), repeat=2)
                         if (row[u], c) not in forbid[u, x] and
                         (row[u], d) not in forbid[u, x+1] and
                         (c, d) not in forbid[x, x+1])
        best = max(best, total)
    f = (0, 0, 0, 0, 1, 1, 2)+(1, 2)*5

    def illegal(g):
        return {e for e, bad in forbid.items() if (g[e[0]], g[e[1]]) in bad}

    require(not illegal(f) and best == 17-f.count(0) == 13, "DP optimum")
    for h in range(4):
        g = list(f)
        x = 4+h//2
        for u, y, c in [(h, x, 1), (x, 6, 2)]:
            g[u] = c
            require(illegal(g) == {(u, y)}, "DP unique blocker")
            g[y] = 0
            require(not illegal(g) and g.count(0) == 4, "DP single shift")
    g = list(f)
    g[0] = g[2] = 1
    g[4] = g[5] = 2
    g[6] = 0
    require(illegal(g) == {(4, 5)}, "DP failed meeting")
    return best, cases


def budget(D):
    return (1 << 16)*(D-1).bit_length()*(1+isqrt(D-1))


def common_margins(D, ell, s, T):
    # Bounds used by the joint stopping and prefix-distribution argument.
    require(s % 2 == 0 and 128 <= s < D and T*ell*(1 << 31) <= s, "time budget")
    require(Q(1, 4096)+Q(2*T*ell, s) < Q(1, 32), "largest marginals")
    require(Q(1, 8)-Q(4*T*ell, s) >= Q(1, 16), "common rejection")
    require(4*(3*D+4)*D < D**5, "common menu")
    m = D**6
    require(8*D*m+D+8*D*D*m*m*(T+1) <= D**18, "common incidence")


def margins(D, w, b, T, R):
    ell = (D-1).bit_length()
    k = (D+w+1)//2+b
    require(w < R <= 2*k-D+1-T, "forward margin")
    require(w+2*b < D and b < R < D and R == w+b, "range")
    require((T-1)*b < R*ell <= T*b, "time ceiling")
    require(T <= b and T <= D and T*T*(1 << 30) <= R, "trajectory")
    common_margins(D, ell, b, T)
    theta, M = Q(4096*ell, b), Q(1, 4096*ell)
    require(Q(1, D) <= theta < 1 and theta*M*b == 1, "marginals")
    require(256*T*T*2 <= R and 2*ell*M+Q(1, 128) < Q(1, 32), "square mass")
    require(Q(1, 4)+2*M+Q(1, 32) < 1, "avoidance")
    require(Q(1, 8)-Q(2*T*T, R) >= 256*ell*M, "rejection exponent")
    require(2*max(theta, Q(1, D)) <= Q(b, 1024*D), "endpoint")
    m = D**6
    require((2*T+3)*4*D < D**5 and min(8, Q(8, R), Q(b, 128*D)) >= Q(1, D),
            "menu lemma")
    p = Q(R, (1 << 16)*T*D)
    require(0 < p < 1 and 8*p*(T+1+Q(T*D, R)) <= Q(1, 512), "collision rate")
    require(8*D*m+D+8*D*D*m*m*(T+1) <= D**18, "menu incidence")
    require(p*b >= (1 << 15)*ell and 512*ell >= 36*ell+4, "round exponent")
    require(8*D < 1 << (4+ell) and b >= 4*(4+ell), "split lemma")


def parameters():
    require(4*(1 << 30) == (1 << 16)**2, "trajectory coefficient")
    require(2*4096*1024 <= (1 << 16)**2, "endpoint coefficient")
    require(Q(2, 1 << 30) <= Q(1, 16), "rejection coefficient")
    require(Q(24, 1 << 16) < Q(1, 512), "forest coefficient")
    require((1 << 16)**2 == (1 << 17)*(1 << 15), "selection coefficient")
    require(Q(1, 32)-Q(1, 128) >= Q(1, 64) and
            Q(1, 8)-Q(1, 16) == Q(1, 16), "round decrease")
    require(Q(2, 3)*8-4 > Q(1, 2), "palette exponent")
    pairs = live = 0
    for e in range(1, 257):
        D0 = 1 << e
        s = isqrt(D0)
        for D in sorted({D0-1, D0, D0+1, s*s, s*s+1}):
            if D == 1:
                require(not budget(D), "unit")
                continue
            b = budget(D)
            ell = (D-1).bit_length()
            require(1 << (ell-1) < D <= 1 << ell, "log ceiling")
            y = 1+isqrt(D-1)
            require((y-1)**2 < D <= y*y and b == 65536*ell*y, "root ceiling")
            for w in sorted({1, 2, D//4, D//2, 2*D//3, D-2*b-2, D-2*b-1, D-2*b,
                             D-2*b+1, D-1, D}):
                if not 1 <= w <= D:
                    continue
                pairs += 1
                k = (D+w+1)//2
                require(k == D-(D-w)//2, "rounding")
                if k+b >= D:
                    continue
                R = w+b
                T = (R*ell+b-1)//b
                margins(D, w, b, T, R)
                live += 1
    require(live > 2500, "active range")
    for g in range(1, 10001):
        r = 98*g+1
        require(4*(2*r*g+1) < r*r, "transversal")
        for D in (100*g+1, 101*g+10, 300*g+3):
            w = D-g
            require((D+w+1)//2-(D-100*g) == (199*g+1)//2, "gap step")
    for w, b in product(range(1, 13), range(1, 10)):
        R = w+b
        for T in range(1, 16):
            require(b*sum(Q(w**i, R**(i+1)) for i in range(T)) ==
                    1-Q(w, R)**T, "tree series")
    return pairs, live


def forest(rate):
    require(0 <= 8*rate < 1, "series radius")
    val = 16*rate*(1-8*rate)**-1
    require(val <= Q(1, 16), "forest margin")
    return val


def moments():
    require(forest(Q(1, 512)) == Q(2, 63), "forest edge")
    trees = [1]
    for j in range(1, 65):
        trees.append(sum(trees[i]*trees[j-1-i] for i in range(j)))
        require(trees[j] <= 4**j, "shape count")
    # All fixed conflict graphs of orders 1..5, all distinguished sets.
    # Sum the moment exactly at p=1/2048. Compare with 1+p*|X|/16.
    total = 0
    den = 2048
    for n in range(1, 6):
        masks = range(1 << n)
        size = [bin(s).count("1") for s in masks]
        weights = [(den-1)**(n-size[s]) for s in masks]
        for a in graphs(n):
            ns = [sum(1 << u for u in row) for row in a]
            require(max(map(len, a))*512 <= den, "density")
            bad = [sum(1 << i for i in range(n) if (s >> i & 1) and s & ns[i])
                   for s in masks]
            for X in masks:
                num = sum(weights[s] << size[X & bad[s]] for s in masks)
                require((num-den**n)*16 <= size[X]*den**(n-1), "moment")
                total += 1
    return total


def global_test():
    for k in range(1, 8):
        n = 2*k-1
        for split in range(1 << n):
            side = [x for x in range(n) if split >> x & 1]
            if len(side) < k:
                side = [x for x in range(n) if x not in side]
            require(len(side[:k]) == k and len({(split >> x) & 1 for x in side[:k]}) == 1,
                    "global obstruction")


def small_cover_checks():
    # All marks of all labels on the overlapping two-vertex sets of paths.
    # Check the count of all-success and no-success outcomes independently.
    checked = 0
    for n in range(2, 6):
        bags = [(i, i+1) for i in range(n-1)]
        a = graph(n, bags)
        lists = [(1, 2) if x % 2 else (1, 2, 3) for x in range(n)]
        coins = [(i, c) for i in range(n-1) for c in range(1, 4)]
        num = 1 << len(coins)
        tally = Counter()
        for mask in range(num):
            main = [set() for _ in a]
            spare = [set() for _ in a]
            for x, colours in enumerate(lists):
                for c in colours:
                    bits = [mask >> (3*i+c-1) & 1 for i in (x-1, x) if 0 <= i < n-1]
                    if all(bits):
                        spare[x].add(c)
                        tally[x, c, 1] += 1
                    if not any(bits):
                        main[x].add(c)
                        tally[x, c, 0] += 1
            separated(a, main, spare)
            checked += 1
        for x, colours in enumerate(lists):
            for c in colours:
                for side in [0, 1]:
                    require(tally[x, c, side] << len(a[x]) == num, "cover coin")
    return checked


def variable_weights(a, f, rows, local, b):
    # Use 1/(w_x+b) at every step. Check the two tilted bounds with the
    # larger rational multipliers R_x/(R_x-b) and 3 instead of exponentials.
    edges = defaultdict(lambda: defaultdict(set))
    sums = Counter()
    tilted = Q(0)
    weights = []
    for row in rows:
        code = word(f, row)
        den = tilt = 1
        for i, z in enumerate(code):
            x = row[-2-i]
            edges[code[:i]][z].add(x)
            den *= local[x]+b
            tilt *= local[x]
        weights.append((code, Q(1, den)))
        tilted += Q(1, tilt)
        for z in code:
            sums[z] += Q(1, den)
    for classes in edges.values():
        for group in classes.values():
            require(all(local[x] >= len(classes) for x in group), "local clique")
    require(tilted <= 1 and b*max(sums.values()) <= 1, "weighted tree")
    for S in combinations(sums, min(len(sums), b//2)):
        require(sum(p*3**len(set(code).intersection(S)) for code, p in weights) <= 1,
                "symbol tilt")


def heterogeneous():
    # A t-clique, with a second larger clique attached at the first hole.
    # Distinct private colours on the new vertices leave the first palette
    # unchanged and the two-hole state maximum. The local clique numbers
    # at the two starts differ.
    count = 0
    for t in range(4, 10):
        for extra in range(t, t+4):
            a = graph(t+extra, list(combinations(range(t), 2))+
                      list(combinations([0]+list(range(t, t+extra)), 2)))
            local = [extra+1]+[t]*(t-1)+[extra+1]*extra
            f = (0, 0)+tuple(range(1, t-1))+tuple(range(t, t+extra))
            lists = [set(range(1, t-1)) for _ in range(t)]+[{j} for j in range(t, t+extra)]
            require(proper(a, lists, f) and clique(a, range(t)) and
                    len(set.union(*lists[:t])) == t-2, "clique deficit")
            by_end = defaultdict(list)
            live = [(0,), (1,)]
            for _ in range(3):
                nxt = []
                for row in live:
                    for x in extensions(a, lists, f, row, extra+1):
                        r = row+(x,)
                        path_test(a, lists, f, r)
                        shift(a, lists, f, [r])
                        by_end[x].append(r)
                        nxt.append(r)
                live = nxt
            for rows in by_end.values():
                require(len({local[r[0]] for r in rows}) == 2 and
                        len({len(r) for r in rows}) >= 2, "varying factors")
                tree(a, f, rows, t, Counter())
                variable_weights(a, f, rows, local, 4)
                count += 1
    return count


def orientation_checks():
    # With all proposals fixed, take every directed loss relation through
    # order four, every X and every auxiliary fair partition. Inactive
    # proposals can be encoded by isolated labels.
    total = 0
    for n in range(1, 5):
        full = (1 << n)-1
        arc = [(i, j) for i in range(n) for j in range(n) if i != j]
        subs = range(full+1)
        size = [bin(s).count("1") for s in subs]
        for bits in range(1 << len(arc)):
            to = [0]*n
            for idx, (i, j) in enumerate(arc):
                if bits >> idx & 1:
                    to[i] |= 1 << j
            bad = sum(1 << i for i in range(n) if to[i])
            split = [0]*(full+1)
            for C in subs:
                split[C] = sum(1 << i for i in range(n)
                               if (to[i] & C) and not (1 << i & C))
            for X in subs:
                z = size[X & bad]
                vals = [size[X & u] for u in split]
                require(4*sum(vals) >= len(vals)*z and max(vals) <= z, "partition mean")
                require(8*sum(8*y >= z for y in vals) >= len(vals), "partition tail")
                total += 1
    return total


def local_rates(D, ell, B, T, p, delta):
    require(2*B < D and T <= B and T <= D and T*B <= 3*D*ell, "local range")
    require((T-1)*B < 2*D*ell <= T*B, "local clock")
    common_margins(D, ell, B, T)
    require(Q(1, 4096)+Q(2*ell*T, B) < Q(1, 32), "local square")
    require(Q(1, 8)-Q(4*ell*T, B) >= Q(1, 16), "local rejection")
    require(2*max(Q(4096*ell, B), Q(1, D)) <= Q(B, 1024*D), "local endpoints")
    require((3*D+4)*4*D < D**5, "local menu")
    require(0 < p < 1 and 8*p*(T+1)+Q(16*D*ell, B)*p <= Q(1, 4096),
            "directed exposure")
    require(Q(16*T*ell, B) <= delta and (1 << 30)*delta*ell <= 1, "centre exposure")
    require(p*B >= 65536*ell*ell and 256*ell > 7+36*ell, "local selection")


def local_margins():
    require(Q(1, 512)-Q(1, 4096) >= Q(1, 1024), "offender exponent")
    require(Q(1, 64)-Q(1, 256) >= Q(1, 128), "victim exponent")
    require(Q(48, 1 << 36) <= Q(1, 1 << 30) and
            Q(48, 1 << 20) <= Q(1, 4096), "hazard coefficients")
    require((1 << 18)**2 == (1 << 20)*(1 << 16), "local product")
    count = covers = 0
    for e, add in product(range(1, 249), [-1, 0, 1]):
        D = (1 << e)+add
        if D < 2:
            continue
        ell = (D-1).bit_length()
        z = D*ell**3
        y = 1+isqrt(z-1)
        require((y-1)**2 < z <= y*y, "local root")
        B = (1 << 18)*y
        if 2*B < D:
            T = (2*D*ell+B-1)//B
            p = Q(B, (1 << 20)*D*ell)
            local_rates(D, ell, B, T, p, Q(16*T*ell, B))
            count += 1
        b = budget(D)
        if 8*b >= D:
            continue
        for r in range(1, 7):
            # The charge ceil(2rD p0) can be tested by its r-th power.
            power = (2*r)**r*D**(r-1)*8*b
            lo, hi = 0, 2*r*D
            while hi-lo > 1:
                mid = (lo+hi)//2
                if mid**r < power:
                    lo = mid
                else:
                    hi = mid
            require((hi-1)**r < power <= hi**r and hi >= 16*b, "cover charge")
            if (D+1)//2+b+hi < D:
                require(b >= 4*(4+2*ell) and D >= r and 8*D*D < 1 << (4+2*ell),
                        "cover dependence")
                covers += 1
    require(count > 400 and covers > 1000, "local coverage")
    return count, covers


def rank_test(v, u, t):
    # The ordered lists are tuples in a fixed global order.
    require(all(u.index(c)-v.index(c) <= t for c in v if c in u), "rank cost")


def name_ball(a, labels, root, radius):
    # Two-entry perfect matchings represented by swaps (bit one).
    names = {root: 0}
    level = {root}
    for _ in range(radius):
        other = set()
        for x in sorted(level):
            for y in sorted(a[x]):
                if y not in names:
                    names[y] = names[x] ^ labels[min(x, y), max(x, y)]
                    other.add(y)
        level = other
    for (x, y), flag in labels.items():
        if x in names and y in names:
            require(names[x] ^ names[y] == flag, "inconsistent transport")
    return names


def extra_tests():
    rows = [tuple(x for x in range(7) if mask >> x & 1) for mask in range(1, 128)]
    for v, u in product(rows, repeat=2):
        rank_test(v, u, len(set(u)-set(v)))
    # On cycles longer than the consistency cutoff, check the local
    # naming on a ball for every twist and every pair of entries.
    balls = 0
    for T in (1, 2, 3):
        n = 4*T+2
        edges = [(x, x+1) for x in range(n-1)]+[(0, n-1)]
        a = graph(n, edges)
        for flags in range(1 << n):
            labels = {e: flags >> j & 1 for j, e in enumerate(edges)}
            root = flags % n
            names = name_ball(a, labels, root, 2*T)
            require(len(names) == n-1, "ball size")
            for (x, y), swap in labels.items():
                if x in names and y in names:
                    for i, j in product(range(2), repeat=2):
                        require(((names[x] ^ i) == (names[y] ^ j)) == (i ^ j == swap),
                                "transported edge")
            balls += 1
    return len(rows)**2, balls


def repeated_owners():
    """Two realizations of one backward colour on a maximum state."""
    hs = range(4)
    x, y, v, w = range(4, 8)
    edges = list(combinations(hs, 2)) + list(product(hs, (v, w)))
    edges += [(0, x), (1, x), (2, y), (3, y), (x, v), (y, v)]
    a = graph(8, edges)
    lists = [(1, 2)]*8
    f = (0, 0, 0, 0, 1, 1, 2, 2)
    best = min(row.count(0) for row in product(range(3), repeat=8)
               if proper(a, lists, row))
    require(proper(a, lists, f) and best == f.count(0) == 4, "eight-vertex optimum")
    D = 1+max(map(len, a))
    arrivals = defaultdict(list)
    for h in hs:
        for z in extensions(a, lists, f, (h,), D):
            arrivals[z].append((h, z))
    require(set(arrivals) == {x, y} and all(len(rows) == 2 for rows in arrivals.values()),
            "two first-step witnesses")
    rows = []
    for first in arrivals.values():
        for prefix in first:
            require(extensions(a, lists, f, prefix, D) == [v], "second step")
            row = prefix+(v,)
            path_test(a, lists, f, row)
            shift(a, lists, f, [row])
            rows.append(row)
    tree(a, f, rows, omega(a), Counter())
    require(len(rows) == 4 and {row[1] for row in rows} == {x, y} and
            {tuple(f[z] for z in row[1:]) for row in rows} == {(1, 2)} and
            {word(f, row) for row in rows} == {(1, -h-1) for h in hs},
            "pooled owners")
    return len(rows)


def paired_boards():
    """Use every allowed permutation of every labelled board of order three.

    At a fixed focal event the two original positions and the common
    colour are known. The two new holders recover both swap partners.
    """
    labels = range(3)
    states = []
    for board in product(range(8), repeat=3):
        for perm in permutations(labels):
            if not all(board[x] >> c & 1 for x, c in enumerate(perm)):
                continue
            moves = [[] for _ in labels]
            for x, c in enumerate(perm):
                for z in labels:
                    if x == z or not (board[x] >> perm[z] & 1 and board[z] >> c & 1):
                        continue
                    out = list(perm)
                    out[x], out[z] = out[z], out[x]
                    require(all(board[i] >> a & 1 for i, a in enumerate(out)), "pair legality")
                    moves[c].append(tuple(out))
            states.append((perm, moves))
    require(len(states) == 384, "board states")
    focal = switches = 0
    for (p, left), (q, right) in product(states, repeat=2):
        for c in labels:
            x, y = p.index(c), q.index(c)
            focal += 1
            for a, b in product(left[c], right[c]):
                # Complete cross graph. Each new equality must touch
                # a focal position or the focal colour in a focal core.
                for d in labels:
                    i, j = a.index(d), b.index(d)
                    require((p[i] == q[j] == d) or i == x or j == y or d == c,
                            "pair preservation")
                s, t = a.index(c), b.index(c)
                u, v = list(a), list(b)
                u[x], u[s] = u[s], u[x]
                v[y], v[t] = v[t], v[y]
                require(s != x and t != y and tuple(u) == p and tuple(v) == q,
                        "paired inverse")
                switches += 1
    require((focal, switches) == (442368, 110592), "paired coverage")
    return len(states)**2, focal, switches


def core(g, s, h, t, u, E):
    N = 100*(g+1)
    require(2 <= g <= s and 0 <= h*(N-1) <= s*N, "core domain")
    require(0 <= t <= h and 0 <= u and 0 <= h-t-2*u <= t, "maximal matching")
    ell = s+t+u-h
    m = ell-E
    require(0 <= m <= ell <= s, "core palette")
    rN = s*N-(N-2)*h
    require(0 <= rN <= ell*N, "incidence range")
    require(2*rN-2*m*N <= 2*E*N-(N-4)*h, "heavy excess")
    require((2*N-1)*(m+1)-rN > N, "heavy margin")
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
        require(1-eta*Q(99, 100) <= (1-eta*Q(1, 2))*(1-eta*Q(1, 3)), "outer sample")
        require(eta*Q(102, 100) <= 2*eta*(1-eta*Q(1, 3)), "inner sample")
        require((1-3*eta)*g-g+2-eta > 1, "integer slack")
    require((cnt, tight) == (863863, 560), "core coverage")
    require(core(2, 2, 2, 1, 0, 1) == 0, "zero spare colours")
    # Check the palette left for recolouring at large gaps near powers of two.
    for e in range(64, 257):
        for K in ((1 << e)-1, 1 << e, (1 << e)+1):
            require(K//2-2*budget(100*K) >= K//4, "initial slack")
    q, l, b, a, p = Q(1, 2), Q(1, 10), Q(1, 4), 8, Q(-1, 8)
    require(1+p-q > b > 0 and q+p > 0, "uniques")
    require(1+b < 10+p and 2+q < 10, "samples")
    require(l+p < 0 and b+p > l > 0, "position thinning")
    require(1+a < 10 and 2*a > 11, "cross edges")
    # The type I scarcity test and the omission rule use the same sample F.
    # Express scales as powers of K: D is of order K^10, |F| of order K^(10+p).
    require(1+a-(10+p) == Q(-7, 8) and b < a, "sample scarcity")
    # Let K be an eighth power so that p is rational. Check both ends
    # of the interval of D with floor(D^(1/10)) = K, at the least sample size.
    for root in range(2, 17):
        K = root**8
        for D in (K**10, (K+1)**10-1):
            A = (D+K*K-1)//(K*K)
            for gap in (2, K//2, K):
                den = 300*(gap+1)
                size = ((den-1)*D+den*root-1)//(den*root)
                require(root**2 < A < size and K*A < size-A, "sample margin")
                require(Q(K*size, size-A) < K+1, "scarce count rounding")
    # Test the inclusion for small samples by number of available positions.
    # A colour with fewer than b choices is heavy and scarce. Omit these
    # first and then as many other scarce colours as the budget permits.
    for size in range(2, 17):
        for threshold in range(2, size+1):
            for reserve in range(1, threshold):
                for free in range(size+1):
                    heavy = size-free >= size-reserve
                    scarce = free < threshold
                    require((free >= reserve or heavy) and (not heavy or scarce),
                         "sample inclusion")
    for ell in range(65):
        for m in range(ell+1):
            for scarce in range(ell+1):
                for first in range(min(scarce, m)+1):
                    remaining = scarce-first-min(m-first, scarce-first)
                    require(0 <= remaining <= ell-m, "scarce lists left")
    return cnt, tight


def swap_image(board, perm, x, y):
    # A legal swap must preserve every event-avoidance not touching x or c.
    c = perm[x]
    out = list(perm)
    out[x], out[y] = out[y], out[x]
    require(x != y and all(c0 in board[v] for v, c0 in enumerate(out)), "forbidden swap")
    require(all(v == x or new == c or new == perm[v] for v, new in enumerate(out)),
         "nonneighbour preservation")
    z = out.index(c)
    out[x], out[z] = out[z], out[x]
    require(tuple(out) == perm, "swap inverse")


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
                require(len(possible) >= sum(x in b for b in board)-(n-len(board[x]))-1,
                     "swap supply")
                for y in possible:
                    swap_image(board, per, x, y)
                    switches += 1
    for rows in product(range(8), repeat=3):
        cap = max(3-bin(r).count("1") for r in rows)
        if min(sum(bool(r & (1 << c)) for r in rows) for c in range(3)) > cap:
            require(any(all(r & (1 << c) for r, c in zip(rows, perm))
                     for perm in permutations(range(3))), "Hall board")
    return switches


def negatives():
    rejected = set()

    def reject(reason, method, *args):
        try:
            method(*args)
        except Rejection as err:
            require(str(err) == reason, "wrong rejection for "+reason)
            require(reason not in rejected, "duplicate control")
            rejected.add(reason)
        else:
            raise Rejection("accepted "+reason)
    edge = graph(2, [(0, 1)])
    reject("list permission", path_test, edge, [{2}, {1}], (0, 1), (0, 1))
    reject("singleton", path_test, graph(3, [(0, 1), (0, 2)]), [{1}]*3,
           (0, 1, 1), (0, 1))
    reject("rainbow", path_test, graph(4, [(0, 1), (1, 2), (2, 3)]),
           [{1, 2}]*4, (0, 1, 2, 1), (0, 1, 2, 3))
    reject("unseen colour", extensions, edge, [{1, 2}, {1, 2}], (0, 1), (0,), 2)
    reject("adjacent recipients", pair_shift, *fork_case(0, 2, 3, 2, True))
    a, lists, f, p, q, t = fork_case(1, 3, 5, 4)
    reject("two starts", pair_shift, a, lists, f, p, p, t)
    reject("prefix intersection", pair_shift, a, lists, f, p, q, t-1)
    # Disjoint shifts can still assign the same colour to adjacent starts.
    a = graph(4, [(0, 1), (0, 2), (1, 3)])
    f = (0, 0, 1, 1)
    reject("parallel conflict", simultaneous, a, [{1}]*4, f, [(0, 2), (1, 3)])
    reject("shift legality", shift, a, [{1}]*4, f, [(0, 2), (1, 3)])
    # One hole versus a coloured predecessor in a nonmaximum state.
    reject("clique representatives", tree, graph(4, [(0, 3), (1, 2), (2, 3)]),
           (0, 0, 1, 2), [(0, 3), (1, 2, 3)], 2, Counter())
    reject("reserve overlap", separated, edge, [{1}, {2}], [{2}, {1}])
    reject("own reserve", separated, edge, [{1}, {1}], [{1}, {2}])
    reject("reserve size", complete, edge, [{1, 2}]*2, [{1}]*2, [{2}]*2, (0, 0))
    reject("forest margin", forest, Q(1, 64))
    reject("series radius", forest, Q(1, 8))
    D = 1 << 80
    w = D//2
    b = budget(D)
    R = w+b
    T = (R*80+b-1)//b
    reject("forward margin", margins, D, w, b, T, w+3*b)
    reject("time ceiling", margins, D, w, b, T-1, R)
    b = b//4
    R = w+b
    reject("trajectory", margins, D, w, b, (R*80+b-1)//b, R)
    reject("local clique", variable_weights, graph(3, [(0, 1), (1, 2), (0, 2)]),
           (0, 0, 1), [(0, 2), (1, 2)], [1, 3, 3], 4)
    ell = 80
    B = (1 << 18)*(1+isqrt(D*ell**3-1))
    T = (2*D*ell+B-1)//B
    rate = Q(B, (1 << 20)*D*ell)
    reject("directed exposure", local_rates, D, ell, B, T, 64*rate, Q(16*T*ell, B))
    reject("centre exposure", local_rates, D, ell, B, T, rate, Q(T*ell, B))
    reject("rank cost", rank_test, (3, 4, 5), (1, 2, 3), 1)
    edges = [(0, 1), (1, 2), (2, 3), (3, 4), (0, 4)]
    reject("inconsistent transport", name_ball, graph(5, edges),
           {e: int(e == (0, 4)) for e in edges}, 0, 2)
    require(len(rejected) == 23, "path and list controls")
    reject("path roles", path_test, edge, [{1}, {2}], (1, 2), (0, 1))
    reject("word injectivity", tree, edge, (0, 1), [(0, 1), (0, 1)], 2, Counter())
    reject("maximal matching", core, 6, 6, 6, 1, 0, 3)
    reject("core palette", core, 6, 6, 6, 0, 3, 4)
    reject("heavy margin", core, 6, 6, 0, 0, 0, 4)
    reject("forbidden swap", swap_image, [{0, 1}, {1}], (0, 1), 0, 1)
    require(len(rejected) == 29, "negative coverage")
    return len(rejected)


def main():
    audit()
    print("AST: assertions 0, forbidden dynamic operations 0, inexact literals 0, true divisions 0")
    print("semantic negative controls rejected", negatives())
    st = sweep()
    print("graphs", st["graphs"], "tested list instances", st["instances"],
          "labelled coverage", st["equivalent"])
    print("maximum states with holes", st["maximum"], "nonuniform", st["varying"],
          "extensions", st["paths"], "parallel outcomes", st["outcomes"])
    print("extensions by depth", *(st["depth", i] for i in (1, 2, 3)),
          "stationary stops", st["stationary"])
    print("eight-vertex arrivals with two owners", repeated_owners())
    print("trees", st["trees"], "mixed nodes", st["mixed"],
          "component splits", st["splits"], "greedy finishes", st["completions"])
    count, mixed = forks()
    print("two-path shifts", count, "with one zero prefix", mixed)
    detail, loads = weighted()
    print("toy openings", detail["openings"], "full draws accepted", detail["accepted"],
          "rejected", detail["rejected"], "early", detail["early"])
    print("layered peak visit, assignment, end", *loads)
    opt, tested = dp_fixture()
    print("DP optimum", opt, "legal base assignments", tested)
    global_test()
    print("global split obstruction checked through list size 7")
    print("conflict moments", moments())
    allpairs, live = parameters()
    print("parameter pairs", allpairs, "nontrivial", live)
    print("weighted mixed trees", st["weighted"], "additional heterogeneous", heterogeneous())
    print("cover mark configurations", small_cover_checks(), "directed loss tests", orientation_checks())
    local, covers = local_margins()
    print("nontrivial local margins", local, "cover margins", covers)
    rank, balls = extra_tests()
    print("ordered list pairs", rank, "correspondence balls", balls)
    cores, tight = core_checks()
    print("core tuples", cores, "without spare colours", tight, "single swaps", boards())
    pairs, focal, swaps = paired_boards()
    print("board pairs", pairs, "focal events", focal, "paired swaps", swaps)
    print("PASS")


if __name__ == "__main__":
    main()
