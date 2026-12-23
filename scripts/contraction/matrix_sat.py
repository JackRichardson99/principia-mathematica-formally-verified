import json,re,itertools,sys
from pysat.solvers import Cadical153
stm=json.load(open('/tmp/stmts.json'))
def parse(e):
    toks=re.findall(r'\(|\)|[A-Za-z_][\w.]*',e); pos=[0]
    def atom():
        t=toks[pos[0]]; pos[0]+=1
        if t=='(':
            r=app(); assert toks[pos[0]]==')'; pos[0]+=1; return r
        return ('id',t)
    def app():
        h=atom(); args=[]
        while pos[0]<len(toks) and toks[pos[0]]!=')': args.append(atom())
        if not args: return h
        return ('app',h[1],args)
    r=app(); assert pos[0]==len(toks); return r
def core(t,env):
    if t[0]=='id': return env[t[1]] if t[1] in env else ('var',t[1])
    f,a=t[1],[core(x,env) for x in t[2]]
    N=lambda x:('neg',x); Dj=lambda x,y:('disj',x,y); I=lambda x,y:Dj(N(x),y)
    C=lambda x,y:N(Dj(N(x),N(y)))
    if f=='neg': return N(*a)
    if f=='disj': return Dj(*a)
    if f=='imp': return I(*a)
    if f=='PM_3_01': return C(*a)
    if f=='PM_4_01': return C(I(a[0],a[1]),I(a[1],a[0]))
    if f=='PM_4_34': return C(C(a[0],a[1]),a[2])
    raise Exception(f)
F={n:(v,core(parse(e),{})) for n,v,e in stm}
def P(p,q):return ('disj',p,q)
def Ng(p):return ('neg',p)
def Im(p,q):return P(Ng(p),q)
p,q,r=('var','p'),('var','q'),('var','r')
AX=[Im(q,P(p,q)),Im(P(p,q),P(q,p)),Im(P(p,P(q,r)),P(q,P(p,r))),Im(Im(q,r),Im(P(p,q),P(p,r)))]
def vars_(t,s):
    if t[0]=='var': s.add(t[1])
    else:
        for x in t[1:]: vars_(x,s)
    return s
def solve(target,n):
    cnt=[0]
    def nv(): cnt[0]+=1; return cnt[0]
    V=range(n)
    NEG={(a,b):nv() for a in V for b in V}; DIS={(a,b,c):nv() for a in V for b in V for c in V}; D={a:nv() for a in V}
    cl=[]
    for a in V:
        cl.append([NEG[a,b] for b in V])
        for b,c in itertools.combinations(V,2): cl.append([-NEG[a,b],-NEG[a,c]])
    for a in V:
        for b in V:
            cl.append([DIS[a,b,c] for c in V])
            for c,d in itertools.combinations(V,2): cl.append([-DIS[a,b,c],-DIS[a,b,d]])
    cl.append([D[0]]); cl.append([-D[a] for a in V])
    for a,b,e,c in itertools.product(V,V,V,V): cl.append([-NEG[a,e],-DIS[e,b,c],-D[a],-D[c],D[b]])
    def enc(t,valfix):  # returns one-hot list of value vars
        if t[0]=='var':
            vv=valfix[t[1]]
            return vv
        out=[nv() for _ in V]
        cl.append(out[:])
        if t[0]=='neg':
            c=enc(t[1],valfix)
            for a in V:
                for b in V: cl.append([-c[a],-NEG[a,b],out[b]])
        else:
            x=enc(t[1],valfix); y=enc(t[2],valfix)
            for a in V:
                for b in V:
                    for c in V: cl.append([-x[a],-y[b],-DIS[a,b,c],out[c]])
        for a,b in itertools.combinations(V,2): cl.append([-out[a],-out[b]])
        return out
    const=lambda a:[None]*0
    for ax in AX:
        vs=sorted(vars_(ax,set()))
        for asg in itertools.product(V,repeat=len(vs)):
            fix={}
            for v_,a in zip(vs,asg):
                t=nv(); cl.append([t]); lst=[]
                for b in V:
                    if b==a: lst.append(t)
                    else: z=nv(); cl.append([-z]); lst.append(z)
                fix[v_]=lst
            o=enc(ax,fix)
            for a in V: cl.append([-o[a],D[a]])
    vs=sorted(vars_(target,set())); fix={}
    for v_ in vs:
        lst=[nv() for _ in V]; cl.append(lst[:])
        for a,b in itertools.combinations(V,2): cl.append([-lst[a],-lst[b]])
        fix[v_]=lst
    o=enc(target,fix)
    for a in V: cl.append([-o[a],-D[a]])
    s=Cadical153(bootstrap_with=cl)
    if not s.solve(): return None
    m=set(x for x in s.get_model() if x>0)
    return ([a for a in V if D[a] in m],[b for a in V for b in V if NEG[a,b] in m],[c for a in V for b in V for c in V if DIS[a,b,c] in m],{v_:[a for a in V if fix[v_][a] in m][0] for v_ in vs})
undet=[l for l in sys.argv[2].split(',')]
n=int(sys.argv[1]); res={}
for name in undet:
    r=solve(F[name][1],n)
    if r: res[name]=r
print(len(res),'refuted of',len(undet))
mats={}
for k,v in res.items(): mats.setdefault(json.dumps(v[:3]),[]).append(k)
print(len(mats),'distinct matrices')
for m,ks in mats.items(): print(m,ks)
json.dump({k:v for k,v in res.items()},open(f'/tmp/sat{n}.json','w'))
