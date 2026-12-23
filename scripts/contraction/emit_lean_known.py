import pickle,sys,json,re
sys.setrecursionlimit(100000)
exec(open('/tmp/cd.py').read().split("MAX=int(sys.argv[1])")[0])
thms,found=pickle.load(open('/tmp/cd2_14.pkl','rb'))
SEEDS=set(json.load(open('/tmp/cd_found.json')))
stm={n:(v,e) for n,v,e in json.load(open('/tmp/stmts.json'))}
ids={}; order=[]
def need(T):
    if T in ids: return
    d=thms[T]
    if d[0]=='mp': need(d[1]); need(d[2])
    ids[T]=len(ids); order.append(T)
for n,T in found.items(): need(T)
def render(t,names):
    if t[0]=='v': return names[t[1]]
    if t[0]=='n': return f'(.neg {render(t[1],names)})'
    return f'(.disj {render(t[1],names)} {render(t[2],names)})'
AXN={'add':'DerivesC.add','perm':'DerivesC.perm','assoc':'DerivesC.assoc','sum':'DerivesC.sum'}
AXARGS={'add':[0,1],'perm':[0,1],'assoc':[0,1,2],'sum':[0,1,2]}
L=[]
def lemma_name(T): return f'L{ids[T]}'
for T in order:
    k=nvars(T); xs=[f'x{i}' for i in range(k)]
    d=thms[T]
    stmt=render(T,xs)
    binders=f"({' '.join(xs)} : Formula) " if xs else ''
    if d[0]=='known':
        n=d[1]; vs,e=stm[n]
        nm={}
        def cv0(t,m):
            if t[0]=='var':
                if t[1] not in m: m[t[1]]=len(m)
                return
            for x in t[1:]: cv0(x,m)
        cv0(F[n][1],nm)
        ref=('Search.free_' if n in SEEDS else 'Lift.D_PM_')+n.split('.PM_')[1]
        args=' '.join(xs[nm[v]] for v in vs)
        L.append(f"theorem {lemma_name(T)} {binders}: DerivesC {stmt} := {ref} {args}")
        continue
    if d[0]=='ax':
        a=AX[d[1]]; s=match(a,T,{}) if False else None
        # T is canonical form of the axiom: args are x_i in canonical order of axiom vars
        cm={}; canon(a,cm)  # original var -> canonical index
        args=' '.join(xs[cm[i]] for i in AXARGS[d[1]])
        L.append(f"theorem {lemma_name(T)} {binders}: DerivesC {stmt} := {AXN[d[1]]} {args}")
        continue
    _,M,N0=d
    A,B=M[1][1],M[2]
    kM=nvars(M); N2=shiftv(N0,kM)
    s=unify(A,N2,{})
    raw=subst(B,s); cm={}; canon(raw,cm)
    def rend_raw(t):
        t=subst(t,s)
        def go(u):
            if u[0]=='v': return xs[cm[u[1]]] if u[1] in cm else '(.var 0)'
            if u[0]=='n': return f'(.neg {go(u[1])})'
            return f'(.disj {go(u[1])} {go(u[2])})'
        return go(t)
    margs=' '.join(rend_raw(('v',i)) for i in range(kM))
    nargs=' '.join(rend_raw(('v',i+kM)) for i in range(nvars(N0)))
    L.append(f"theorem {lemma_name(T)} {binders}: DerivesC {stmt} :=\n  DerivesC.mp ({lemma_name(M)} {margs}) ({lemma_name(N0)} {nargs})")
out=[]
for n,T in sorted(found.items()):
    vs,e=stm[n]
    tgt=conv(F[n][1],{})  # canonical-ish with names mapping
    names={}
    # rebuild name map exactly as conv did
    def cv(t,m):
        if t[0]=='var':
            if t[1] not in m: m[t[1]]=len(m)
            return
        for x in t[1:]: cv(x,m)
    cv(F[n][1],names); inv={i:nm for nm,i in names.items()}
    s=match(T,tgt,{})
    args=' '.join(render(s[i],inv) if i in s else '(.var 0)' for i in range(nvars(T)))
    short=n.split('.')[-1][3:]
    out.append(f"theorem free_{short} ({' '.join(vs)} : Formula) : DerivesC ({e}) :=\n  {lemma_name(T)} {args}")
open('/tmp/cd2_lean.txt','w').write('\n\n'.join(L)+'\n\n'+'\n\n'.join(out)+'\n')
print(len(L),len(out))
json.dump(sorted(found),open('/tmp/cd2_found.json','w'))
