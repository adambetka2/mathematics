"""Generate the presentation graph and check its short loops, without packages."""
from collections import Counter
from itertools import product

# Unit order 1,i,j,k,-1,-i,-j,-k
def mul(x,y):
    i,j=x%4,y%4
    sign=(x//4)^(y//4)^int(i!=0 and j!=0 and (i==j or j%3+1==i))
    return (i^j)+4*sign

def inv(x):
    return x^4 if x%4 else x

def construct():
    adj=[]
    def vertex():
        adj.append({})
        return len(adj)-1
    def edge(a,b,t=0):
        assert a!=b and b not in adj[a]
        adj[a][b]=t
        adj[b][a]=inv(t)
    base=vertex()
    paths={}
    for name,length,t in [('z',4,4),('a',7,1),('b',7,2)]:
        path=[base]+[vertex() for _ in range(length-1)]+[base]
        paths[name]=path
        paths[name.upper()]=path[::-1]
        for j,(u,v) in enumerate(zip(path,path[1:])):
            edge(u,v,t if j==0 else 0)
    for word in ('zz','aaZ','bbZ','abABZ'):
        old=[v for letter in word for v in paths[letter][:-1]]
        for layer in range(3):
            new=[vertex() for _ in old]
            for i,v in enumerate(new):
                j=(i+1)%len(old)
                t=adj[old[i]][old[j]]
                edge(old[i],v)
                edge(v,old[j],t)
                edge(v,new[j],t)
            old=new
        tip=vertex()
        t=0
        for i,v in enumerate(old):
            edge(tip,v,t)
            t=mul(t,adj[v][old[(i+1)%len(old)]])
        assert t==0
    return adj

def cycles(adj,limit=5):
    def extend(path,t):
        i=path[-1]
        for j,u in adj[i].items():
            if j==path[0] and len(path)>=3 and path[1]<i:
                yield tuple(path),mul(t,u)
            elif j>path[0] and j not in path and len(path)<limit:
                yield from extend(path+[j],mul(t,u))
    for i in range(len(adj)):
        yield from extend([i],0)

if __name__=='__main__':
    assert all(mul(mul(x,y),z)==mul(x,mul(y,z)) for x,y,z in product(range(8),repeat=3))
    assert all(mul(x,inv(x))==0 for x in range(8))
    assert all(4 in (x,mul(x,x)) for x in range(1,8))
    adj=construct()
    histogram=Counter((len(c),t) for c,t in cycles(adj))
    print(len(adj),'vertices,',sum(map(len,adj))//2,'edges')
    print(histogram)
    assert histogram[4,4]==1
    assert all(t==0 or (k>=4 and t==4) for k,t in histogram)
    assert all(c==(0,1,2,3) for c,t in cycles(adj,4) if t)
