from pathlib import Path
import re,collections,hashlib,csv
out=Path('ym/analysis')
files=sorted(p for p in Path('.').rglob('*') if not any(x.startswith('.') for x in p.parts) and p.is_file() and out not in p.parents)
mods={'.'.join(p.with_suffix('').parts[2:]):p for p in files if p.suffix=='.lean' and p.parts[1]=='lean'}
imports={}; dat={}; notes=[]
for p in files:
    b=p.read_bytes()
    s=b.decode(errors='replace') if p.suffix in ('.md','.lean','.py') else ''
    dep=re.findall(r'^(?:(?:public|private|meta) +)*import +([\w.]+)',s,re.M) if p.suffix=='.lean' else []
    imports[p]=[mods[k] for k in dep if k in mods]
    names=re.findall(r'^(?:(?:public|private|protected|noncomputable) +)*(?:theorem|lemma|def|structure|inductive|abbrev|class) +([^\s({:]+)',s,re.M) if p.suffix=='.lean' else []
    headings=re.findall(r'^#+ +(.+)',s,re.M)
    dat[p]=[hashlib.sha256(b).hexdigest(),len(b),len(s.splitlines()),' '.join(names),' | '.join(headings),' '.join(dep)]
def closure(name):
    seen=set(); stack=[mods[name]]
    while stack:
        p=stack.pop()
        if p not in seen:
            seen.add(p); stack.extend(imports[p])
    return seen
roots=['MassGap.Final','MassGap.Final.Boxes','MassGap.Vacuum','MassGap.Thermal','MassGap.ContinuumTarget']
graphs=[closure(k) for k in roots]
with (out/'inventory.tsv').open('w') as f:
    w=csv.writer(f,delimiter='\t')
    w.writerow(['path',*roots,'sha256','bytes','source_lines','declarations_approx','headings','imports'])
    for p in files:w.writerow([p,*[int(p in g) for g in graphs],*dat[p]])
for k,g in zip(roots,graphs): print(k,len(g),collections.Counter(x.parts[0] for x in g))
for d in sorted({p.parts[0] for p in files if len(p.parts)>1}):
    print(d,*[sum(p.parts[0]==d and p.suffix==s for p in files) for s in ['.lean','.md','.py']],sum(p.parts[0]==d for p in graphs[0]))
print(len(files),collections.Counter(p.suffix for p in files))
for g in graphs[:2]:print(sorted(set(str(p) for p in g if p.parts[0] not in ['quantum','ym']))[:15])
