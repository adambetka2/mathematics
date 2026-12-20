"""Exact eventual constituents from orbit enumeration. Standard library only."""
import itertools as it
import json
from collections import Counter

def corner(v):
    return min(v, v^15), int(v>=8)

def data():
    edges = set()
    for v in range(16):
        for i in range(4):
            x,t = corner(v)
            y,u = corner(v^(1<<i))
            edges.add((min(x,y),max(x,y),t^u))
    faces = []
    for i,j in it.combinations(range(4),2):
        mask = (1<<i)+(1<<j)
        for v in range(16):
            if v&mask or v>(v^15^mask):
                continue
            faces.append([corner(v^k) for k in (0,1<<i,1<<j,mask)])
    assert len(edges)==16 and len(faces)==12
    return sorted(edges), faces

def graph():
    edges,faces = data()
    for i,face in enumerate(faces):
        edges.extend((v,8+i,t) for v,t in face)
    return edges

def loops():
    adj = [dict() for _ in range(20)]
    for x,y,t in graph():
        assert y not in adj[x]
        adj[x][y] = adj[y][x] = t
    counts = Counter()
    for x in range(20):
        for y in adj[x]:
            for z in adj[y]:
                if z in adj[x] and x<y<z:
                    counts[3,adj[x][y]^adj[y][z]^adj[z][x]] += 1
                for w in adj[z]:
                    if w in adj[x] and x<min(y,z,w) and y<w:
                        counts[4,adj[x][y]^adj[y][z]^adj[z][w]^adj[w][x]] += 1
    return counts

def flip(x,t):
    return x^t if x>=0 else x

def polynomial(f):
    edges,faces = data()
    prev = [[(i,t) for i,j,t in edges if j==v] for v in range(8)]
    patterns = Counter()
    def visit(a,k):
        v=len(a)
        if v==8:
            excluded = tuple(sorted(len({flip(a[i],t) for i,t in face}) for face in faces))
            patterns[k,excluded] += 1
            return
        banned = {flip(a[i],t) for i,t in prev[v]}
        # -1 is the unique fixed point if present. A fresh pair is oriented
        # on first use, then either member can be chosen on later visits.
        for color in range(-f,2*k+1):
            if color not in banned:
                visit(a+[color],k+int(color==2*k))
    visit([],0)
    out=[0]*21
    for (k,excluded),mult in patterns.items():
        p=[mult]
        for root in list(range(f,f+2*k,2))+list(excluded):
            p=[a-root*b for a,b in zip([0]+p,p+[0])]
        for j,c in enumerate(p):
            out[j]+=c
    assert out[20]==1 and out[19]==-64
    return out

if __name__=='__main__':
    counts=loops()
    print(counts)
    even,odd=map(polynomial,(0,1))
    diff=[y-x for x,y in zip(even,odd)]
    assert not counts[3,1] and counts[4,1]>0
    assert diff[16:]==[counts[4,1],0,0,0,0]
    print('odd - even (ascending powers)',diff)
    with open('cube.json','w') as f:
        json.dump(dict(edges_with_twist=graph(),even_ascending=even,odd_ascending=odd),f,indent=1)
        f.write('\n')
