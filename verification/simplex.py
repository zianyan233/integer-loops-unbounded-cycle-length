"""Check the five displayed rows independently in Z^4 and Q^4.

The integer check uses all transformed candidates allowed by nonnegativity
and the upper row. The rational check reconstructs every vertex of both
simplices, checking all face incidences in the original coordinates.
"""
from itertools import product
from fractions import Fraction as F
import json

if not __debug__:
    raise SystemExit("Run without Python optimization.")


def rows(c):
    return ((-1,-1,0,c+1,-1), (0,-1,0,0,0), (0,0,0,-1,0),
            (1,0,-1,-(c+3),-1),
            (-c,c+1,c+1,(c+1)*(c+3)-1,2*c+2))


def forward(c, x, y, u, v):
    return x+y-(c+1)*v-1, y, v, u+(c+3)*v-x-1


def inverse(c, p, q, r, h):
    return p-q+(c+1)*r+1, q, h+p-q-2*r+2, r


def slack(row, point):
    return row[4] - sum(a*b for a,b in zip(row,point))


def real_check(c,e):
    R = rows(c)
    coeffs = (1,c,c,c+1)
    size = c+(3*c+3)*e
    seen = set()
    for j in range(5):
        # All shifted coordinates are zero, except possibly coordinate j.
        z = tuple(F(size,d)-e if i==j else -e for i,d in enumerate(coeffs))
        pt = inverse(c,*z)
        assert forward(c,*pt) == z
        active = tuple(slack(a,pt)+e for a in R)
        assert all(value > 0 if i == j else value == 0
                   for i,value in enumerate(active))
        seen.add(pt)
    assert len(seen)==5
    return len(seen)


def main():
    total = {'lattice_candidates':0, 'edges':0, 'strict_integer_edges':0,
             'rational_vertices':0, 'signed_matrix_probes':0}
    for m in range(4,102):
        c = m-3
        R = rows(c)
        found = set()
        # By the weighted simplex inequality, any feasible integral p,q,r,h
        # has p<=c and q,r,h<=1. Include a layer of extra candidates.
        for z in product(range(c+2), range(3), range(3), range(3)):
            pt = inverse(c,*z)
            assert forward(c,*pt)==z
            p,q,r,h = z
            expected = (p,q,r,h, c-p-c*(q+r)-(c+1)*h)
            original = tuple(slack(a,pt) for a in R)
            assert original == expected
            assert (min(original)>=0) == (min(2*d+1 for d in original)>0)
            if min(original) >= 0:
                found.add(pt)
                total['strict_integer_edges'] += 1
            total['lattice_candidates'] += 1
        cycle = [(0,1)] + [(x,0) for x in range(1,m)]
        assert found == {s+t for s,t in zip(cycle,cycle[1:]+cycle[:1])}
        total['edges'] += len(found)
        for e in [F(0),F(1,2)]:
            total['rational_vertices'] += real_check(c,e)
        for pt in product((-m,-1,0,1,m),repeat=4):
            z = forward(c,*pt)
            assert inverse(c,*z) == pt
            assert (min(slack(a,pt) for a in R)>=0) == (pt in found)
            total['signed_matrix_probes'] += 1

    for m in [2**64, 2**256+21, 10**1000+17]:
        c = m-3
        for e in [F(0),F(1,2)]:
            total['rational_vertices'] += real_check(c,e)
    print(json.dumps(total,indent=2,sort_keys=True))


if __name__ == "__main__":
    main()
