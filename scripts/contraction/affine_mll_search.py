# Affine MLL (one-sided, classical) proof search. Experimental, untrusted.
import json, re, sys, functools
def parse(s):
    toks=re.findall(r'\(|\)|[^\s()]+',s); i=0
    def p():
        nonlocal i
        t=toks[i]; i+=1
        if t=='(':
            h=toks[i]; i+=1; args=[]
            while toks[i]!=')': args.append(p())
            i+=1; return (h,*args)
        return ('var',t)
    return p()
def exp(f):
    h=f[0]
    if h=='var': return f
    a=[exp(x) for x in f[1:]]
    if h=='neg': return ('neg',a[0])
    if h=='disj': return ('disj',a[0],a[1])
    if h=='imp': return ('disj',('neg',a[0]),a[1])
    if h=='PM_3_01': return ('neg',('disj',('neg',a[0]),('neg',a[1])))
    if h=='PM_4_01':
        i1=('disj',('neg',a[0]),a[1]); i2=('disj',('neg',a[1]),a[0])
        return ('neg',('disj',('neg',i1),('neg',i2)))
    raise Exception(h)
def nnf(f,pos=True):
    h=f[0]
    if h=='var': return ('at',f[1],pos)
    if h=='neg': return nnf(f[1],not pos)
    if h=='disj':
        a,b=nnf(f[1],pos),nnf(f[2],pos)
        return ('par',a,b) if pos else ('ten',a,b)
@functools.lru_cache(maxsize=None)
def prov(seq):
    # seq: sorted tuple of formulas; affine: weakening free
    lst=list(seq)
    # axiom: some atom and its dual
    ats=[x for x in lst if x[0]=='at']
    for x in ats:
        if ('at',x[1],not x[2]) in ats: return True
    # par is invertible: apply first par
    for k,x in enumerate(lst):
        if x[0]=='par':
            rest=lst[:k]+lst[k+1:]+[x[1],x[2]]
            return prov(tuple(sorted(rest)))
    # tensor: try all splits
    for k,x in enumerate(lst):
        if x[0]=='ten':
            rest=lst[:k]+lst[k+1:]
            n=len(rest)
            for m in range(2**n):
                L=[rest[j] for j in range(n) if m>>j&1]; R=[rest[j] for j in range(n) if not m>>j&1]
                if prov(tuple(sorted(L+[x[1]]))) and prov(tuple(sorted(R+[x[2]]))): return True
    return False
s=json.load(open(sys.argv[1]))
res={}
for name,vs,st in s:
    try: f=nnf(exp(parse(st)))
    except Exception as e:
        print(name,'skip',e); continue
    r=prov((f,)); res[name]=r
    print(name, 'affine-MLL-provable' if r else 'NOT affine-MLL-provable', flush=True)
json.dump(res,open(sys.argv[2],'w'))
