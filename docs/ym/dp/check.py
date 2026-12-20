"""Cross-check cube counts by direct assignments and run both constructions."""
import json
from pathlib import Path
import subprocess
import sys
import cube

def brute(q):
    # Direct corner assignments, independent of orbit enumeration.
    adj=[{} for _ in range(20)]
    for i,j,t in cube.graph():
        adj[i][j]=adj[j][i]=t
    def move(v,t):
        return q-1-v if t else v
    def visit(a):
        if len(a)==8:
            count=1
            for v in range(8,20):
                count*=q-len({move(a[u],t) for u,t in adj[v].items()})
            return count
        ban={move(a[u],t) for u,t in adj[len(a)].items() if u<len(a)}
        return sum(visit(a+[j]) for j in range(q) if j not in ban)
    return visit([])

if __name__=='__main__':
    here=Path(__file__).resolve().parent
    for script in ('cube.py','quaternion.py'):
        subprocess.run([sys.executable,'-B',script],cwd=here,check=True)
    data=json.loads((here/'cube.json').read_text())
    for q in range(1,7):
        coeff=data['odd_ascending' if q%2 else 'even_ascending']
        predicted=sum(a*q**j for j,a in enumerate(coeff))
        assert predicted==brute(q)
        print('cube cover count',q,predicted)
