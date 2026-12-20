"""Run uv run python check.py [path/to/preuves_spectrales.zip]. Requires numpy and networkx."""
import csv
import hashlib
import io
import math
import operator
import pathlib
import sys
import urllib.request
import zipfile

import networkx as nx
import numpy as np

url = 'https://www.lamsade.dauphine.fr/~cazenave/papers/preuves_spectrales.zip'
digest = 'f8c34a741a88408e6313aaeb3f45249a1a107e9874e70495d0a08c6f25e90fe2'
primary = (200454,160534,201641,201661,34473,160526,160551,234593,235128,160544,253880,245156,234048)
controls = (79107,465723,465030,465563,438821,442149,468264,443648,495459,508536,
       18224,127429,127243,634812,636141,638684,633353,504714)
ids = primary + controls


def source():
    z = pathlib.Path(sys.argv[1]) if len(sys.argv)>1 else io.BytesIO(urllib.request.urlopen(url).read())
    with zipfile.ZipFile(z) as archive:
        data = archive.read('preuves_spectrales/index_conjectures.csv')
    if hashlib.sha256(data).hexdigest() != digest:
        raise ValueError('Index changed. Review statuses and formulas before updating the hash.')
    rows = {int(r['id']): r for r in csv.DictReader(io.StringIO(data.decode())) if int(r['id']) in ids}
    for i in ids:
        assert rows[i]['statut']=='ouverte'
        print(i, rows[i]['enonce'])
    return [rows[i]['formule_prefixe'] for i in ids]


def evaluate(formula, env):
    tokens = iter(formula.split())

    def read():
        t = next(tokens)
        if t in ('+', '/', '*', '^', '<='):
            op = {'+':operator.add, '/':operator.truediv, '*':operator.mul,
                  '^':operator.pow, '<=':operator.sub}[t]
            return op(read(),read())
        if t in ('log','sqrt'):
            return (math.log if t=='log' else math.sqrt)(read())
        if t in ('1','2'):
            return int(t)
        while not t.endswith('Adj'):
            t += ' '+next(tokens)
        return env[t]
    result = read()
    assert next(tokens,None) is None
    return result


def test(g, formulas):
    A = nx.to_numpy_array(g)
    d = A.sum(axis=1)
    B = A/np.sqrt(np.outer(d,d))
    a = np.linalg.eigvalsh(A)
    l = np.linalg.eigvalsh(np.diag(d)-A)
    r = int(np.linalg.matrix_rank(A))
    R = B.sum()/2
    env = {'rank Adj':r, 'rank laplac Adj':len(g)-1, 'IndRand Adj':R,
           'large eigen Adj':a[-1], 'large eigen laplac Adj':l[-1],
           'large-2 eigen laplac Adj':l[-2], 'sum eigen laplac Adj':sum(l)}
    assert abs(np.trace(A@B)-2*R)<1e-8
    assert 2*R <= math.sqrt(r*sum(l))+1e-8
    # The stronger q bound and the exact sum of squares in the note.
    T = d.sum()
    w = np.sqrt(np.outer(d,d))
    W = (A*w).sum()
    s = np.sqrt(W/T)
    c = s*(1+s)
    assert r <= R*(1+s)+1e-8
    assert abs((A*(1-w/c)**2/w).sum()+(s*s+2*s)*T/c**2-2*R)<1e-8
    n = len(d)
    H = nx.Graph()
    H.add_edges_from((int(i),n+int(j)) for i,j in zip(*A.nonzero()))
    cover = nx.algorithms.bipartite.maximum_matching(H, top_nodes=range(n))
    assert r <= len(cover)//2 <= R*(1+s)+1e-8
    for i,f in zip(ids,formulas):
        assert evaluate(f,env)<=1e-8, (i,g.edges())


if __name__ == '__main__':
    formulas = source()
    graphs = [g for g in nx.graph_atlas_g() if len(g)>=2 and nx.is_connected(g)]
    for g in graphs:
        test(g,formulas)
    print(len(graphs), 'connected atlas graphs of orders 2–7 passed',len(formulas),'formulas')
