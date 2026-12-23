"""Consolidate comparator.yml from many branches, one step at a time (CL-115).

For each step name, collect its body at every included ref. A ref whose commit is an
ancestor of another included ref holding the same step is superseded. The remaining
(divergent) bodies are combined by a three-way merge whose ancestor is the body at
the refs' merge base. Conflicts are reported, never resolved silently. A step that a
descendant deleted is reported too. Usage:
  consolidate.py REPO BASE_REF OUT.yml REPORT.json REF...
"""
import subprocess,re,yaml,sys,json,tempfile,os
repo,base_ref,out,report=sys.argv[1:5]; refs=sys.argv[5:]
def git(*a,check=False):
    p=subprocess.run(['git',*a],capture_output=True,text=True,cwd=repo); return p
def sha(r): return git('rev-parse',r).stdout.strip()
_SP={}
def split(ref):
    if ref in _SP: return _SP[ref]
    _SP[ref]=_split(ref); return _SP[ref]
def _split(ref):
    s=git('show',f'{ref}:.github/workflows/comparator.yml').stdout
    if not s: return None,[]
    i=s.index('    steps:\n')+len('    steps:\n'); head,body=s[:i],s[i:]
    parts=[p for p in re.split(r'(?=^      - )',body,flags=re.M) if p.strip()]
    res=[]
    for p in parts:
        d=yaml.safe_load(p)[0]; res.append((d.get('name') or d.get('uses'),p))
    return head,res
_AN={}
def anc(a,b):
    if (a,b) not in _AN: _AN[(a,b)]=git('merge-base','--is-ancestor',a,b).returncode==0
    return _AN[(a,b)]
head,base=split(base_ref)
order=[n for n,_ in base]; S={}
refsha={r:sha(r) for r in refs}
refs=[r for r in refs]
per={}  # name -> {ref: block}
for r in refs:
    for n,p in split(refsha[r])[1]:
        per.setdefault(n,{})[r]=p
        if n not in order: order.append(n)
rep={'superseded':{},'merged3':[],'conflicts':[],'deleted_by_descendant':[],'steps':len(order)}
final={}
for n in order:
    have=per.get(n,{})
    if not have: final[n]=dict(base)[n]; continue
    rs=list(have)
    maximal=[r for r in rs if not any(r!=q and anc(refsha[r],refsha[q]) and refsha[r]!=refsha[q] for q in rs)]
    rep['superseded'][n]=len(rs)-len(maximal)
    # included refs that descend from a holder but lack the step
    for q in refs:
        if q not in have and any(anc(refsha[r],refsha[q]) for r in rs):
            rep['deleted_by_descendant'].append((n,q))
    bodies={}
    for r in maximal: bodies.setdefault(have[r],[]).append(r)
    cur,curref=None,None
    for b,rr in bodies.items():
        if cur is None: cur,curref=b,rr[0]; continue
        mb=git('merge-base',refsha[curref],refsha[rr[0]]).stdout.strip()
        ab=dict(split(mb)[1]).get(n,'') if mb else ''
        with tempfile.TemporaryDirectory() as t:
            f=[os.path.join(t,x) for x in 'cab']
            for path,txt in zip(f,(cur,ab,b)): open(path,'w').write(txt)
            p=subprocess.run(['git','merge-file','-p',f[0],f[1],f[2]],capture_output=True,text=True)
        if p.returncode!=0:
            rep['conflicts'].append({'step':n,'refs':[curref]+rr}); cur=cur  # keep current; reported
        else:
            rep['merged3'].append({'step':n,'refs':[curref]+rr}); cur=p.stdout
        curref=rr[0]
    final[n]=cur
txt=head+''.join(final[n] for n in order)
st=yaml.safe_load(txt)['jobs']['comparator']['steps']
assert len(st)==len(order)
open(out,'w').write(txt); json.dump(rep,open(report,'w'),indent=1)
print('steps',len(order),'three-way merges',len(rep['merged3']),'conflicts',len(rep['conflicts']),'deleted by descendant',len(rep['deleted_by_descendant']))
for c in rep['merged3']+rep['conflicts']: print(' ',c)
for d in rep['deleted_by_descendant'][:10]: print('  deleted?',d)
