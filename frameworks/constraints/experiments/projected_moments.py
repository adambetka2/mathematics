import sympy as sp

from projected_uniform import blocks, powers
from projected_profile import check
from constraint_cost import x,y,z,t

monos = [(d-b-c,b,c) for d in range(5) for c in range(d+1) for b in range(d-c+1)]
labels = [(k, *mon) for k in range(4) for mon in monos]


def grade(tag):
    i,u,v = tag
    p = powers[i]
    return max(0,8-u,10-u-2*v//p if p else 0)


def data():
    entries = {}
    for j,M in enumerate(blocks()):
        for i in range(10):
            for k,q in enumerate(M[:,i]):
                for (v,a,b,c),p in sp.Poly(q,t,x,y,z).terms():
                    if not p:
                        continue
                    check(v < 4 and a+b+c == j, "field outside declared degrees")
                    tag = (i,2*j+2,v)
                    row = entries.setdefault(tag,sp.zeros(1,len(labels)))
                    row[0,labels.index((k,a,b,c))] = p
    tags = sorted(entries, key=lambda a: (-grade(a),a))
    all_rows = sp.Matrix.vstack(*(entries[k] for k in tags))
    active = [i for i,k in enumerate(tags) if grade(k)>0]
    code = [active[i] for i in all_rows[active,:].T.rref()[1]]
    B = all_rows[code,:]
    pivots = list(B.rref()[1])
    right = sp.zeros(len(labels), B.rows)
    inv = B[:,pivots].inv()
    for i,k in enumerate(pivots):
        right[k,:] = inv[i,:]
    check(B*right == sp.eye(B.rows), "right inverse")
    mix = all_rows*right
    check((mix*B)[active,:] == all_rows[active,:], "row reconstruction")
    for i in active:
        check(all(not mix[i,j] or grade(tags[code[j]]) >= grade(tags[i])
                  for j in range(len(code))), "lower weight in higher row")
    check([sum(grade(tags[i]) > k for i in code) for k in range(9)] ==
           [26,24,16,15,10,8,2,2,0], "uniform ranks")
    return tags, all_rows, active, code, right, mix


if __name__ == "__main__":
    tags, A, active, code, R, H = data()
    print("shape",A.shape,"active",len(active),"independent",len(code))
    for i in code:
        print(grade(tags[i]), i,tags[i],[(labels[k],v) for k,v in enumerate(A[i,:]) if v])
    print("right inverse entries",sum(v!=0 for v in R),"mix",sum(v!=0 for v in H[active,:]))
