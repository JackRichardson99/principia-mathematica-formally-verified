#!/usr/bin/env python3
"""DU-015/DU-026: the project's fidelity classes against McGinnis's ledgers (another project, other rules, other proofs).
usage: python3 -I mcginnis_compare.py /path/to/this-repo-clone /path/to/principia-mathematica-lean > McGINNIS-COMPARISON.csv
Reads JSON and CSV only; runs nothing of the other project."""
import csv, io, json, re, subprocess, sys
from collections import Counter
clone, other = sys.argv[1:3]
def show(ref): return list(csv.DictReader(io.StringIO(subprocess.check_output(['git','-C',clone,'show',ref],text=True))))
T=[('f4e998f','handover/fidelity-standard/ROUTE-CLASSES.csv'),('b333df3','handover/cc-142-audit/ROUTE-CLASSES.csv'),
   ('b333df3','handover/cc-167/ROUTE-CLASSES.csv'),('b333df3','handover/star24/ROUTE-CLASSES.csv'),('b333df3','handover/star25/ROUTE-CLASSES.csv')]
ours={}
for ref,p in T:
    try: rows=show(ref+':'+p)
    except subprocess.CalledProcessError: print('missing',ref,p,file=sys.stderr); continue
    for r in rows: ours[r['number']]=r['local_class']
them={}
for s in (13,14,20,21,22,23,24,25):
    d=json.load(open(f'{other}/data/star{s}_ledger.json')); d=d if isinstance(d,list) else d.get('rows') or list(d.values())[0]
    for r in d:
        m=re.fullmatch(r'\*(\d+)\.(\d+)',r['id'])
        if m: them[f'∗{m[1]}·{m[2]}']=r
w=csv.writer(sys.stdout); w.writerow(['number','project_class','mcginnis_label','mcginnis_extra_used','mcginnis_glue','mcginnis_cited_unused'])
tab=Counter(); bysec=Counter()
for n in sorted(set(ours)&set(them),key=lambda x:(int(x[1:].split('·')[0]),x)):
    r=them[n]; w.writerow([n,ours[n],r['fidelity'],' '.join(r.get('extra_used') or []),' '.join(map(str,r.get('glue') or [])),' '.join(r.get('cited_unused') or [])])
    good=ours[n] in('EXACT','EXACT-ANALOGUE'); tab[good,r['fidelity']]+=1; bysec[n[1:3],good,r['fidelity']]+=1
N=sum(tab.values()); print(len(ours),len(them),N,tab,file=sys.stderr)
a=sum(v for (g,l),v in tab.items() if g==(l=='pm-lines')); pe=sum(sum(v for (g,l),v in tab.items() if g==x)*sum(v for (g,l),v in tab.items() if (l=='pm-lines')==x) for x in(True,False))/N/N
print('agree %d/%d = %.3f kappa %.3f'%(a,N,a/N,(a/N-pe)/(1-pe)),file=sys.stderr)
for k in sorted(bysec): print(k,bysec[k],file=sys.stderr)
