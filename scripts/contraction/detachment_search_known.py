import json,sys,itertools,time
sys.setrecursionlimit(10000)
sys.path.insert(0,'/tmp')
# reuse parser from sat.py
src=open('/tmp/sat.py').read()
exec(src.split("undet=[l for l")[0].split("def solve(")[0])
def conv(t,m):
    if t[0]=='var':
        if t[1] not in m: m[t[1]]=len(m)
        return ('v',m[t[1]])
    if t[0]=='neg': return ('n',conv(t[1],m))
    return ('d',conv(t[1],m),conv(t[2],m))
V=lambda i:('v',i); N=lambda a:('n',a); D=lambda a,b:('d',a,b); I=lambda a,b:D(N(a),b)
p,q,r=V(0),V(1),V(2)
AX={'add':I(q,D(p,q)),'perm':I(D(p,q),D(q,p)),'assoc':I(D(p,D(q,r)),D(q,D(p,r))),'sum':I(I(q,r),I(D(p,q),D(p,r)))}
def size(t): return 1 if t[0]=='v' else 1+sum(size(x) for x in t[1:])
def walk(t,s):
    while t[0]=='v' and t[1] in s: t=s[t[1]]
    return t
def occurs(i,t,s):
    t=walk(t,s)
    if t[0]=='v': return t[1]==i
    return any(occurs(i,x,s) for x in t[1:])
def unify(a,b,s):
    a=walk(a,s); b=walk(b,s)
    if a==b: return s
    if a[0]=='v':
        if occurs(a[1],b,s): return None
        s=dict(s); s[a[1]]=b; return s
    if b[0]=='v': return unify(b,a,s)
    if a[0]!=b[0]: return None
    for x,y in zip(a[1:],b[1:]):
        s=unify(x,y,s)
        if s is None: return None
    return s
def subst(t,s):
    t=walk(t,s)
    if t[0]=='v': return t
    return (t[0],)+tuple(subst(x,s) for x in t[1:])
def canon(t,m=None):
    if m is None: m={}
    if t[0]=='v':
        if t[1] not in m: m[t[1]]=len(m)
        return ('v',m[t[1]])
    return (t[0],)+tuple(canon(x,m) for x in t[1:])
def shiftv(t,k):
    if t[0]=='v': return ('v',t[1]+k)
    return (t[0],)+tuple(shiftv(x,k) for x in t[1:])
def nvars(t):
    if t[0]=='v': return t[1]+1
    return max(nvars(x) for x in t[1:])
def match(pat,t,s):
    if pat[0]=='v':
        if pat[1] in s: return s if s[pat[1]]==t else None
        s=dict(s); s[pat[1]]=t; return s
    if pat[0]!=t[0]: return None
    for x,y in zip(pat[1:],t[1:]):
        s=match(x,y,s)
        if s is None: return None
    return s
MAX=int(sys.argv[1]); ROUNDS=int(sys.argv[2]); TL=int(sys.argv[3])
thms={}  # canon -> derivation
for k,a in AX.items(): thms[canon(a)]=('ax',k)
KNOWN=[x for x in open('/tmp/f70.txt').read().strip().split(',') if x!='Principia.PM_3_03']
for n in KNOWN:
    T=canon(conv(F[n][1],{}))
    if T not in thms: thms[T]=('known',n)
targets={}
for n,(vs,t) in F.items():
    targets[n]=canon(conv(t,{}))
undet=open('/tmp/undet54.txt').read().strip().split(',')
need=[l.split('"')[1] for l in open('/tmp/mc2.log') if 'some' in l]+['Principia.PM_2_69','Principia.PM_5_75']
found={}
start=time.time()
for rnd in range(ROUNDS):
    cur=list(thms.items()); new={}
    for (M,dm) in cur:
        if not (M[0]=='d' and M[1][0]=='n'): continue
        A,B=M[1][1],M[2]
        if time.time()-start>TL: break
        for (Nn,dn) in cur:
            k=nvars(M)
            N2=shiftv(Nn,k)
            s=unify(A,N2,{})
            if s is None: continue
            R=canon(subst(B,s))
            if size(R)>MAX or R in thms or R in new: continue
            new[R]=('mp',M,Nn)
    thms.update(new)
    for n in undet+need:
        if n in found: continue
        for T in new:
            if match(T,targets[n],{}) is not None: found[n]=T; break
    print(f'round {rnd} new {len(new)} total {len(thms)} found {len(found)} t={time.time()-start:.0f}',flush=True)
    if time.time()-start>TL: break
print('FOUND',sorted(found),flush=True)
bad=[n for n in found if n in need]
print('CONSISTENCY (must be empty):',bad)
import pickle; pickle.dump((thms,found),open(f'/tmp/cd2_{MAX}.pkl','wb'))
