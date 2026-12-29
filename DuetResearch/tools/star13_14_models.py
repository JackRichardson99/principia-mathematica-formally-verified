"""DU-023, DU-024. Independent check of what each proposition of ∗13 and ∗14 needs, by running through small structures.
A structure is a set D of 1 to 3 things and a set P of subsets of D, the values of a predicative function variable.
x = y is ∗13·01: every member of P true of x is true of y.  φ, ψ, χ range over all subsets of D (any condition).
For each proposition: in which structures is it true for all conditions and all values of its real variables?  That set is compared with
  ALL    every structure                          (needs nothing)
  SYM    = is symmetrical                         (∗13·16)
  ANTI   x = y . y = x implies the same conditions (∗13·101 with both equations)
  IDENT  x = y implies the same conditions        (∗13·101 at every condition)
Finite search: a match is evidence, not a proof; a mismatch refutes.   python3 -I star13_14_models.py"""
import itertools, collections
def subsets(D):
    D = list(D); return [frozenset(c) for r in range(len(D)+1) for c in itertools.combinations(D, r)]
imp = lambda a, b: (not a) or b
P13, P14 = {}, {}
def p13(n): return lambda f: P13.__setitem__(n, f)
def p14(n): return lambda f: P14.__setitem__(n, f)
class S:
    def __init__(s, D, P):
        s.D, s.P, s.C = D, P, subsets(D)
        s.eq = {(x, y): all(imp(x in p, y in p) for p in P) for x in D for y in D}
    def isN(s, f, b): return all((x in f) == s.eq[x, b] for x in s.D)
    def the(s, f, psi): return any(s.isN(f, b) and psi(b) for b in s.D)      # ∗14·01
    def E(s, f): return any(s.isN(f, b) for b in s.D)                         # ∗14·02
    def dd(s, f, g): return s.the(f, lambda b: s.the(g, lambda c: s.eq[b, c]))
# ---- ∗13: (number of real individual variables, number of conditions, test)
e = lambda s, x, y: s.eq[x, y]
T13 = {
 '1': (2,0,lambda s,x,y: e(s,x,y)==all(imp(x in p,y in p) for p in s.P)),
 '11': (2,0,lambda s,x,y: e(s,x,y)==all((x in p)==(y in p) for p in s.P)),
 '101': (2,1,lambda s,x,y,f: imp(e(s,x,y),imp(x in f,y in f))),
 '12': (2,1,lambda s,x,y,f: imp(e(s,x,y),(x in f)==(y in f))),
 '13': (2,1,lambda s,x,y,f: imp(x in f and e(s,x,y),y in f)),
 '14': (2,1,lambda s,x,y,f: imp(x in f and y not in f,not e(s,x,y))),
 '15': (1,0,lambda s,x: e(s,x,x)), '16': (2,0,lambda s,x,y: e(s,x,y)==e(s,y,x)),
 '17': (3,0,lambda s,x,y,z: imp(e(s,x,y) and e(s,y,z),e(s,x,z))),
 '171': (3,0,lambda s,x,y,z: imp(e(s,x,y) and e(s,x,z),e(s,y,z))),
 '172': (3,0,lambda s,x,y,z: imp(e(s,y,x) and e(s,z,x),e(s,y,z))),
 '18': (3,0,lambda s,x,y,z: imp(e(s,x,y) and not e(s,x,z),not e(s,y,z))),
 '181': (3,0,lambda s,x,y,z: imp(e(s,x,y) and not e(s,y,z),not e(s,x,z))),
 '182': (2,0,lambda s,x,y: imp(e(s,x,y),all(e(s,z,x)==e(s,z,y) for z in s.D))),
 '183': (2,0,lambda s,x,y: e(s,x,y)==all(e(s,z,x)==e(s,z,y) for z in s.D)),
 '19': (1,0,lambda s,x: any(e(s,y,x) for y in s.D)),
 '191': (1,1,lambda s,x,f: all(imp(e(s,y,x),y in f) for y in s.D)==(x in f)),
 '192': (1,1,lambda s,b,f: any(all(e(s,x,b)==e(s,x,c) for x in s.D) and c in f for c in s.D)==(b in f)),
 '193': (2,1,lambda s,x,y,f: (x in f and e(s,x,y))==(y in f and e(s,x,y))),
 '194': (2,1,lambda s,x,y,f: (x in f and e(s,x,y))==(x in f and y in f and e(s,x,y))),
 '195': (1,1,lambda s,x,f: any(e(s,y,x) and y in f for y in s.D)==(x in f)),
 '196': (1,1,lambda s,x,f: (x not in f)==all(imp(y in f,not e(s,y,x)) for y in s.D)),
 '3': (2,1,lambda s,a,x,f: imp(a in f or a not in f,(x in f or x not in f)==(e(s,x,a) or not e(s,x,a)))),
}
R13 = {'21': lambda s,x,y,F: all(imp(e(s,z,x) and e(s,w,y),(z,w) in F) for z in s.D for w in s.D)==((x,y) in F),
       '22': lambda s,x,y,F: any(e(s,z,x) and e(s,w,y) and (z,w) in F for z in s.D for w in s.D)==((x,y) in F)}
exi = lambda s,f: len(f)>0
uni = lambda s,f: all(imp(x in f and y in f,e(s,x,y)) for x in s.D for y in s.D)
only = lambda s,f,b: all(imp(x in f,e(s,x,b)) for x in s.D)
eqD = lambda s,f,x: s.the(f,lambda b: e(s,x,b))        # x = (ιx)(φx)
dEq = lambda s,f,x: s.the(f,lambda b: e(s,b,x))        # (ιx)(φx) = x
In = lambda f: (lambda b: b in f)
co = lambda s,f,g: f==g
T14 = {
 '12': (0,1,lambda s,f: imp(s.E(f),uni(s,f))),
 '121': (2,1,lambda s,b,c,f: imp(s.isN(f,b) and s.isN(f,c),e(s,b,c))),
 '122': (1,1,lambda s,b,f: s.isN(f,b)==(only(s,f,b) and b in f)==(only(s,f,b) and exi(s,f)) if False else (s.isN(f,b)==(only(s,f,b) and b in f) and (only(s,f,b) and b in f)==(only(s,f,b) and exi(s,f)))),
 '13': (1,1,lambda s,a,f: eqD(s,f,a)==dEq(s,f,a)), '131': (0,2,lambda s,f,g: s.dd(f,g)==s.dd(g,f)),
 '14': (2,1,lambda s,a,b,f: imp(e(s,a,b) and eqD(s,f,b),eqD(s,f,a))),
 '142': (1,2,lambda s,a,f,g: imp(eqD(s,f,a) and s.dd(f,g),eqD(s,g,a))),
 '144': (0,3,lambda s,f,g,h: imp(s.dd(f,g) and s.dd(g,h),s.dd(f,h))),
 '145': (1,2,lambda s,a,f,g: imp(eqD(s,f,a) and eqD(s,g,a),s.dd(f,g))),
 '15': (1,2,lambda s,b,f,g: imp(dEq(s,f,b),s.the(f,In(g))==(b in g))),
 '16': (0,3,lambda s,f,g,h: imp(s.dd(f,g),s.the(f,In(h))==s.the(g,In(h)))),
 '17': (1,1,lambda s,b,f: dEq(s,f,b)==all(s.the(f,In(p))==(b in p) for p in s.P)),
 '171': (1,1,lambda s,b,f: dEq(s,f,b)==all(imp(b in p,s.the(f,In(p))) for p in s.P)),
 '18': (0,2,lambda s,f,g: imp(s.E(f),imp(len(g)==len(s.D),s.the(f,In(g))))),
 '2': (1,0,lambda s,a: s.the(frozenset(x for x in s.D if e(s,x,a)),lambda b: e(s,b,a))),
 '201': (0,1,lambda s,f: imp(s.E(f),exi(s,f))),
 '202': (1,1,lambda s,b,f: s.isN(f,b)==dEq(s,f,b) and dEq(s,f,b)==all((x in f)==e(s,b,x) for x in s.D) and all((x in f)==e(s,b,x) for x in s.D)==eqD(s,f,b)),
 '203': (0,1,lambda s,f: s.E(f)==(exi(s,f) and uni(s,f))),
 '204': (0,1,lambda s,f: s.E(f)==any(dEq(s,f,b) for b in s.D)),
 '205': (0,2,lambda s,f,g: s.the(f,In(g))==any(eqD(s,f,b) and b in g for b in s.D)),
 '21': (0,2,lambda s,f,g: imp(s.the(f,In(g)),s.E(f))), '22': (0,1,lambda s,f: s.E(f)==s.the(f,In(f))),
 '23': (0,2,lambda s,f,g: s.E(f&g)==s.the(f&g,In(f))),
 '24': (0,1,lambda s,f: s.E(f)==s.the(f,lambda b: all((y in f)==e(s,y,b) for y in s.D))),
 '241': (0,1,lambda s,f: imp(s.E(f),all((y in f)==eqD(s,f,y) for y in s.D))),
 '242': (1,2,lambda s,b,f,g: imp(s.isN(f,b),(b in g)==s.the(f,In(g)))),
 '25': (0,2,lambda s,f,g: imp(s.E(f),(f<=g)==s.the(f,In(g)))),
 '26': (0,2,lambda s,f,g: imp(s.E(f),exi(s,f&g)==s.the(f,In(g)) and s.the(f,In(g))==(f<=g))),
 '27': (0,2,lambda s,f,g: imp(s.E(f),co(s,f,g)==s.dd(f,g))),
 '271': (0,2,lambda s,f,g: imp(co(s,f,g),s.E(f)==s.E(g))), '272': (0,3,lambda s,f,g,h: imp(co(s,f,g),s.the(f,In(h))==s.the(g,In(h)))),
 '28': (0,1,lambda s,f: s.E(f)==s.dd(f,f)),
 '32': (0,2,lambda s,f,h: s.E(f)==(s.the(f,lambda b: b not in h)==(not s.the(f,In(h))))),
}
for q in (0,1):
    def add(n,F,q=q): T14[n+("" if q else "_p0")]=(0,2,F)
    add('31',lambda s,f,h,q=q: imp(s.E(f),s.the(f,lambda b: q or b in h)==(q or s.the(f,In(h)))) )
    add('33',lambda s,f,h,q=q: imp(s.E(f),s.the(f,lambda b: imp(q,b in h))==imp(q,s.the(f,In(h)))))
    add('331',lambda s,f,h,q=q: imp(s.E(f),s.the(f,lambda b: imp(b in h,q))==imp(s.the(f,In(h)),q)))
    add('332',lambda s,f,h,q=q: imp(s.E(f),s.the(f,lambda b: bool(q)==(b in h))==(bool(q)==s.the(f,In(h)))))
    add('34',lambda s,f,h,q=q: (q and s.the(f,In(h)))==s.the(f,lambda b: q and b in h))
def valid(s,t):
    n,c,F=t
    return all(bool(F(s,*xs,*fs)) for xs in itertools.product(s.D,repeat=n) for fs in itertools.product(s.C,repeat=c))
R14={'123': lambda s,F: all((all(((z,w) in F)==(e(s,z,x) and e(s,w,y)) for z in s.D for w in s.D))==(all(imp((z,w) in F,e(s,z,x) and e(s,w,y)) for z in s.D for w in s.D) and (x,y) in F)
          and (all(imp((z,w) in F,e(s,z,x) and e(s,w,y)) for z in s.D for w in s.D) and (x,y) in F)==(all(imp((z,w) in F,e(s,z,x) and e(s,w,y)) for z in s.D for w in s.D) and len(F)>0) for x in s.D for y in s.D),
     '124': lambda s,F: any(all(((z,w) in F)==(e(s,z,x) and e(s,w,y)) for z in s.D for w in s.D) for x in s.D for y in s.D)==(len(F)>0 and all(e(s,z,u) and e(s,w,v) for (z,w) in F for (u,v) in F))}
def key(s): return (len(s.D),)
hold=collections.defaultdict(set); allS=[]; cls=collections.defaultdict(set); memo={}
for n in (1,2,3):
    D=tuple(range(n))
    for P in subsets(subsets(D)):
        s=S(D,P); i=len(allS); allS.append(s)
        sym=all(s.eq[x,y]==s.eq[y,x] for x in D for y in D)
        ide=all(imp(s.eq[x,y],x==y) for x in D for y in D); anti=all(imp(s.eq[x,y] and s.eq[y,x],x==y) for x in D for y in D)
        some=all(any(x in p for p in P) for x in D)
        for k,v in dict(ALL=True,SYM=sym,ANTI=anti,IDENT=ide,SYM_SOME=sym and some).items():
            if v: cls[k].add(i)
        k0=(n,tuple(sorted(s.eq.items())))
        for sec,T in (('13',T13),('14',T14)):
            for m,t in T.items():
                dep = m in('17','171','1','11') and True
                kk=(sec,m,k0,frozenset(P) if dep else None)
                if kk not in memo: memo[kk]=valid(s,t)
                if memo[kk]: hold[sec,m].add(i)
        if n<=2:
            rel=subsets([(a,b) for a in D for b in D])
            for m,F in R13.items():
                if all(F(s,x,y,f) for x in D for y in D for f in rel): hold['13',m+'*'].add(i)
            for m,F in R14.items():
                if all(F(s,f) for f in rel): hold['14',m+'*'].add(i)
small={i for i,s in enumerate(allS) if len(s.D)<=2}
print('structures',len(allS),{k:len(v) for k,v in cls.items()})
names=[('13',m) for m in list(T13)+['21*','22*']]+[('14',m) for m in list(T14)+['123*','124*']]
for sec,m in names:
    U=small if m.endswith('*') else set(range(len(allS)))
    h=hold[sec,m]&U
    match=[k for k in ('ALL','SYM','ANTI','IDENT','SYM_SOME') if cls[k]&U==h]
    if not match: match=['other: contains '+','.join(k for k in cls if cls[k]&U<=h)+'; inside '+','.join(k for k in cls if h<=cls[k]&U)]
    print(f'∗{sec}·{m:8} {len(h):4} {" ".join(match)}')
