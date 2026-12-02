"""Exact small checks of the single-tree ripping-polynomial reduction."""
from collections import Counter
from itertools import permutations
from math import comb, factorial, prod


def mult(a, b):
    c = [0] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            c[i + j] += x*y
    return c


def translate_minus_one(a):
    # a(t-1), using integer Horner evaluation.
    out = []
    for x in reversed(a):
        out = [x - (out[0] if out else 0)] + [
            out[j-1] - out[j] for j in range(1, len(out))
        ] + ([out[-1]] if out else [])
    return out


def leaf_hits(rectangles):
    L = sum(a for a, _ in rectangles)
    assert L == sum(b for _, b in rectangles)
    r = [1]
    for a, b in rectangles:
        r = mult(r, [comb(a, j)*comb(b, j)*factorial(j) for j in range(min(a,b)+1)])
    W = translate_minus_one([x*factorial(L-j) for j, x in enumerate(r)])
    assert sum(W) == factorial(L) and min(W) >= 0 and W[-1] > 0
    return W


def recover(n, U, D, oracle):
    h = 2*n - 1
    L = n*(2*U + D)
    residual = list(oracle) + [0]*max(0, L+h+1-len(oracle))
    result = []
    for s in range(n+1):
        w = leaf_hits([(U,U)]*(n-s) + [(U,U+D)]*s + [(U+D,U)]*s + [(U+D,U+D)]*(n-s))
        d = L-D*s
        assert len(w)-1 == d
        t = [0]*(h+1)
        for k in range(h, -1, -1):
            t[k], rem = divmod(residual[d+k], w[-1])
            assert rem == 0 and t[k] >= 0
            if t[k]:
                for j, z in enumerate(w):
                    residual[k+j] -= t[k]*z
        result.append(t)
    return result


def canonical_forest(n, edges):
    nbr = [set() for _ in range(n)]
    for a, b in edges:
        nbr[a].add(b)
        nbr[b].add(a)

    def rooted(v, p):
        children = sorted(rooted(w, v) for w in nbr[v] if w != p)
        code = tuple(c for c, _ in children)
        aut = prod(a for _, a in children) * prod(factorial(f) for f in Counter(code).values())
        return code, aut

    done = set()
    components = []
    for x in range(n):
        if x in done:
            continue
        comp, todo = set(), [x]
        while todo:
            v = todo.pop()
            if v not in comp:
                comp.add(v)
                todo.extend(nbr[v] - comp)
        done.update(comp)
        roots = [rooted(v, -1) for v in comp]
        key, aut_root = min(roots)
        components.append((key, aut_root*sum(code == key for code, _ in roots)))
    codes = tuple(sorted(code for code,_ in components))
    aut = prod(a for _,a in components) * prod(factorial(f) for f in Counter(codes).values())
    return codes, aut


def independent_full_oracle(n, edges):
    # R(1+x) by all spanning edge-subsets and their forest isomorphism types.
    classes, aut = Counter(), {}
    for s in range(1 << len(edges)):
        chosen = [e for i,e in enumerate(edges) if s >> i & 1]
        code, a = canonical_forest(n, chosen)
        key = (len(chosen),code)
        classes[key] += 1
        aut[key] = a
    coeffs = [0]*(len(edges)+1)
    for key, cnt in classes.items():
        coeffs[key[0]] += cnt*cnt*aut[key]
    out = translate_minus_one(coeffs)
    assert min(out) >= 0 and sum(out) == factorial(n)
    return out




def distribution_prefix(total, caps):
    """All vectors bounded coordinatewise by caps, with sum at most total."""
    if not caps:
        yield ()
        return
    for k in range(min(total, caps[0])+1):
        for tail in distribution_prefix(total-k, caps[1:]):
            yield (k, *tail)


def independent_upper_oracle(core_edges, leaves, minimum):
    """High R coefficients via spanning subforests of the *entire* tree.

    All retained cores must have at least two pendant neighbors. An isomorphism
    then recognizes them, and permutations and omissions of equivalent leaves
    can be counted without generating the labelled subsets individually.
    """
    q = len(leaves)
    order = sum(leaves) + q
    classes, aut = Counter(), {}
    limit = order-1-minimum
    assert min(leaves) >= limit+2

    for mask in range(1 << len(core_edges)):
        adj = [[] for _ in leaves]
        for i,(a,b) in enumerate(core_edges):
            if not (mask >> i & 1):
                adj[a].append(b)
                adj[b].append(a)
        comps, todo = [], set(range(q))
        while todo:
            seen = set()
            stack = [next(iter(todo))]
            while stack:
                v = stack.pop()
                if v not in seen:
                    seen.add(v)
                    stack.extend(adj[v])
            comps.append(seen)
            todo -= seen
        lost_core = mask.bit_count()
        for removed in distribution_prefix(limit-lost_core, leaves):
            dropped = sum(removed)
            retained = [a-b for a,b in zip(leaves,removed)]

            def branch(v, parent):
                children = sorted(branch(w,v) for w in adj[v] if w != parent)
                desc = tuple(code for code,_ in children)
                sym = (factorial(retained[v])*prod(a for _,a in children)
                       *prod(factorial(mult) for mult in Counter(desc).values()))
                return (retained[v],desc),sym

            types = []
            for comp in comps:
                roots = [branch(v,-1) for v in comp]
                key, stab = min(roots)
                types.append((key,stab*sum(code == key for code,_ in roots)))
            codes = tuple(sorted(k for k,_ in types))
            key = (order-1-lost_core-dropped,dropped,codes)
            classes[key] += prod(comb(a,b) for a,b in zip(leaves,removed))
            aut[key] = (factorial(dropped)*prod(a for _,a in types)
                        *prod(factorial(c) for c in Counter(codes).values()))
    vals = [0]*order
    for key, count in classes.items():
        vals[key[0]] += count**2*aut[key]
    return translate_minus_one(vals)

def core_profile(n,A,B):
    es = [*A, *((a+n,b+n) for a,b in B), (0,n)]
    edge_set = {tuple(sorted(e)) for e in es}
    h = [[0]*(2*n) for _ in range(n+1)]
    for p in permutations(range(2*n)):
        s = sum(p[i] >= n for i in range(n))
        k = sum(tuple(sorted((p[a],p[b]))) in edge_set for a,b in es)
        h[s][k] += 1
    return h


def d_cross(n,A,B):
    edges = {tuple(sorted(e)) for e in B}
    return max(sum(tuple(sorted((p[a],p[b]))) in edges for a,b in A) for p in permutations(range(n)))


def test():
    # Cross-check all-hit counting against actual leaf permutations.
    for rect in [[(1,2),(2,1)],[(2,2),(3,3)],[(1,1),(1,2),(2,1),(2,2)]]:
        src = [i for i,(a,_) in enumerate(rect) for _ in range(a)]
        dst = [i for i,(_,b) in enumerate(rect) for _ in range(b)]
        hit = Counter(sum(src[i] == dst[j] for i,j in enumerate(p))
                      for p in permutations(range(len(src))))
        w = leaf_hits(rect)
        assert w == [hit[i] for i in range(max(hit)+1)]
    print("Rook hit polynomials agree with independent leaf permutation enumeration.")

    n, D, U = 1, 2, 5
    edges = [(0,1)] + [(0,i) for i in range(2,7)] + [(1,i) for i in range(7,14)]
    oracle = independent_full_oracle(14,edges)
    h = recover(n,U,D,oracle)
    assert h == core_profile(n,[],[])
    print("Complete 14-vertex oracle from all 8192 edge subsets:", oracle)
    print("Recovered H_0, H_1:", h)

    n,D,U = 2,4,13
    t = independent_upper_oracle([(0,1),(2,3),(0,2)], [U,U,U+D,U+D], 52)
    hh = recover(n,U,D,t)
    assert hh == core_profile(n,[(0,1)],[(0,1)])
    print("64-vertex oracle, all coefficients in degrees 52 through 63 independently")
    print("obtained from spanning-forest types:", t[52:])
    print("Recovered H_0, H_1, H_2:", hh)

    n,D,U = 4,8,41
    path = [(0,1),(1,2),(2,3)]
    star = [(0,1),(0,2),(0,3)]
    for a,b in [(path,star),(path,path),(star,star)]:
        h = core_profile(n,a,b)
        d = d_cross(n,a,b)
        ell = max(k for k,c in enumerate(h[n]) if c)
        assert ell//2 == d
        # Assemble the rigorously isolated tail by explicit enumeration of the
        # eight core labels. The previous test uses a fully independent oracle.
        top = [0]*(n*(2*U+D)+2*n)
        for s,t in enumerate(h):
            w = leaf_hits([(U,U)]*(n-s)+[(U,U+D)]*s+[(U+D,U)]*s+[(U+D,U+D)]*(n-s))
            for j,z in enumerate(mult(t,w)):
                top[j] += z
        assert recover(n,U,D,top) == h
        print("Eight-core-vertex test: d =",d,"deg H_4 =",ell,"complete swap profiles recovered.")


if __name__ == "__main__":
    test()
