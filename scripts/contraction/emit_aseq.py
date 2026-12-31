# Emit ASeq (cut-free affine) proofs as Lean terms. Untrusted: Lean checks them.
import json, re, sys, functools
sys.setrecursionlimit(10000)
def parse(s):
    toks=re.findall(r'\(|\)|[^\s()]+',s); i=0
    def p():
        nonlocal i
        t=toks[i]; i+=1
        if t=='(':
            h=toks[i]; i+=1; args=[]
            while toks[i]!=')': args.append(p())
            i+=1; return (h,*args)
        return ('id',t)
    return p()
def core(f,env):
    h=f[0]
    if h=='id': return env[f[1]]
    a=[core(x,env) for x in f[1:]]
    N=lambda x:('n',x); D=lambda x,y:('d',x,y); I=lambda x,y:D(N(x),y); C=lambda x,y:N(D(N(x),N(y)))
    if h=='neg': return N(a[0])
    if h=='disj': return D(*a)
    if h=='imp': return I(*a)
    if h=='PM_3_01': return C(*a)
    if h=='PM_4_01': return C(I(a[0],a[1]),I(a[1],a[0]))
    raise Exception(h)
def lean(f):
    if f[0]=='v': return f'(var {f[1]})'
    if f[0]=='n': return f'(neg {lean(f[1])})'
    return f'(disj {lean(f[1])} {lean(f[2])})'
def L(lst): return '[' + ', '.join(lean(x) for x in lst) + ']'
@functools.lru_cache(maxsize=None)
def prove(seq):
    lst=list(seq)
    # axiom
    for k,x in enumerate(lst):
        if x[0]=='v' and ('n',x) in lst:
            j=lst.index(('n',x)); rest=[y for t,y in enumerate(lst) if t not in (j,k)]
            return ('ax',x[1],tuple(rest))
    for k,x in enumerate(lst):
        if x[0]=='d':
            rest=lst[:k]+lst[k+1:]
            sub=prove(tuple([x[1],x[2]]+rest))
            return ('par',x,tuple(rest),sub) if sub else None
    for k,x in enumerate(lst):
        if x[0]=='n' and x[1][0]=='n':
            rest=lst[:k]+lst[k+1:]
            sub=prove(tuple([x[1][1]]+rest))
            return ('dn',x,tuple(rest),sub) if sub else None
    for k,x in enumerate(lst):
        if x[0]=='n' and x[1][0]=='d':
            rest=lst[:k]+lst[k+1:]; n=len(rest)
            for m in range(2**n):
                G=[rest[j] for j in range(n) if m>>j&1]; Dl=[rest[j] for j in range(n) if not m>>j&1]
                s1=prove(tuple([('n',x[1][1])]+G))
                if not s1: continue
                s2=prove(tuple([('n',x[1][2])]+Dl))
                if s2: return ('ten',x,tuple(G),tuple(Dl),s1,s2)
    return None
def concl(pr):
    t=pr[0]
    if t=='ax': return [('n',('v',pr[1])),('v',pr[1])]+list(pr[2])
    if t=='par': return [pr[1]]+list(pr[2])
    if t=='dn': return [pr[1]]+list(pr[2])
    if t=='ten': return [pr[1]]+list(pr[2])+list(pr[3])
def emit(pr, target):
    """term proving ASeq target (a list); wraps a perm when the order differs."""
    t=pr[0]
    if t=='ax': inner=f'(ASeq.ax {pr[1]} {L(pr[2])})'
    elif t=='par':
        a,b=pr[1][1],pr[1][2]; inner=f'(ASeq.par {emit(pr[3],[a,b]+list(pr[2]))})'
    elif t=='dn':
        a=pr[1][1][1]; inner=f'(ASeq.dn {emit(pr[3],[a]+list(pr[2]))})'
    elif t=='ten':
        a,b=pr[1][1][1],pr[1][1][2]
        inner=f'(ASeq.ten (Γ := {L(pr[2])}) (Δ := {L(pr[3])}) {emit(pr[4],[("n",a)]+list(pr[2]))} {emit(pr[5],[("n",b)]+list(pr[3]))})'
    c=concl(pr)
    if c==list(target): return inner
    return f'(ASeq.perm {inner} (l\' := {L(target)}) (by decide))'
stm=json.load(open(sys.argv[1])); names=sys.argv[2].split(',')
out=[]
for name,vs,e in stm:
    if name not in names: continue
    env={v:('v',i) for i,v in enumerate(vs)}
    F=core(parse(e),env)
    pr=prove((F,))
    if not pr: print('NO PROOF',name,file=sys.stderr); continue
    tag=name.split('PM_')[1]
    args=' '.join(f'(var {i})' for i in range(len(vs)))
    out.append((tag,name,vs,e,args,emit(pr,[F])))
json.dump(out,open(sys.argv[3],'w'))
print(len(out),'emitted')
