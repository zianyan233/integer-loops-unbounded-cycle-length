"""Integer-only check of the displayed matrices and their positive return lengths.

The eight-row case is exhaustively reconstructed from the rows. For the
unbounded two-row system only witnesses and finite boxes are tested here;
all-state statements are proved in ShortestLoop.lean.
"""
from itertools import product
import json

if not __debug__:
    raise SystemExit("Run without Python optimization.")


def matrix(m):
    # Columns x, y, x', y', RHS. The two-row loop is the last two rows.
    return ((-1, 0, 0, 0, 0),
            (1, 0, 0, 0, m-1),
            (-1, -m, 0, 0, -1),
            (1, m, 0, 0, m),
            (0, 0, -1, 0, 0),
            (0, 0, 1, 0, m-1),
            (-1, 0, 1, m, 1),
            (1, 0, -1, -m, -1))


def thick(rows):
    return tuple((2*a, 2*b, 2*c, 2*d, 2*e+1) for a,b,c,d,e in rows)


def allowed(rows, s, t):
    x,y = s
    u,v = t
    return all(a*x+b*y+c*u+d*v <= e for a,b,c,d,e in rows)


def mark(m, i):
    return (i % m, int(i % m == 0))


def spectrum(edges, upto):
    # Relational powers, no inference from determinism or predicted period.
    verts = {x for x,y in edges} | {y for x,y in edges}
    adj = {x:set() for x in verts}
    for x,y in edges:
        adj[x].add(y)
    p = {(x,x) for x in verts}
    for k in range(1, upto+1):
        p = {(x,z) for x,y in p for z in adj[y]}
        yield k, sum(x == y for x,y in p)


def main():
    count = {'exhaustive_pairs':0, 'integer_edges':0, 'lengths':0,
             'box_pairs':0, 'large_transitions':0, 'one_row_matrices':0}
    moduli = [*range(1,49),64,96,127,256]
    for m in moduli:
        R = matrix(m)
        W = thick(R)
        # Rows 1-4 give x in [0,m) and 1<=x+m*y<=m. Rows 5-8 give
        # the same bounds for x',y'. Thus y,y' in {0,1} exhaust all
        # possibilities, including m=1. Check all four binary pairs.
        vertices = list(product(range(m),range(2)))
        edges = set()
        for s,t in product(vertices,repeat=2):
            v = allowed(R,s,t)
            assert v == allowed(W,s,t)
            if v:
                edges.add((s,t))
            count['exhaustive_pairs'] += 1
        assert edges == {(mark(m,i),mark(m,i+1)) for i in range(m)}
        assert len(edges) == m
        count['integer_edges'] += len(edges)
        for k,c in spectrum(edges, 3*m+2):
            assert c == (m if k % m == 0 else 0)
            count['lengths'] += 1

    # Check all integer transitions in a signed box for the equation
    # alone. Any closed walk entirely in the box must have valid length.
    box = list(product(range(-4,5),range(-2,3)))
    for m in range(1,13):
        R = matrix(m)[-2:]
        edges = set()
        for s,t in product(box,repeat=2):
            yes = allowed(R,s,t)
            assert yes == allowed(thick(R),s,t)
            assert yes == (t[0] + m*t[1] == s[0]+1)
            count['box_pairs'] += 1
            if yes:
                edges.add((s,t))
        for k,c in spectrum(edges,30):
            assert c == 0 or k % m == 0

    # Exercise carry and non-carry positions beyond fixed-width integers.
    for m in (2**63, 10**80+7, 2**1024-1, 10**1200+1):
        for i in (0,1,m//2,m-2,m-1,m,2*m-1,m**2-1,m**2):
            s,t = mark(m,i),mark(m,i+1)
            assert allowed(matrix(m),s,t)
            assert not allowed(matrix(m),s,(t[0]+1,t[1]))
            assert not allowed(matrix(m),s,(t[0],t[1]+1))
            count['large_transitions'] += 1

    # Sanity-check the one-row descent in a finite induced box.
    for a,b,c,d,e in product(range(-1,2),repeat=5):
        R = ((a,b,c,d,e),)
        for s,t in product(box,repeat=2):
            if allowed(R,s,t) and not allowed(R,s,s):
                assert c*t[0]+d*t[1] < c*s[0]+d*s[1]
        count['one_row_matrices'] += 1

    print(json.dumps(dict(moduli=len(moduli), **count),sort_keys=True,indent=2))


if __name__ == "__main__":
    main()
