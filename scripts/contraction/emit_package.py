"""Generate Research/M2/ContractionPackage.lean and CONTRACTION-COMPLETE-CLASSIFICATION.csv (CL-116).

Inputs, all in this repository: ledger/ledger-m1.csv (the printed statement and its Lean
statement), Research/M2/CONTRACTION-CLASSIFICATION.csv (the classification and the evidence),
and the Lean evidence files (to read each matrix, each refuting assignment and whether a
derivation is schematic or at distinct variables). The Lean file restates every classification
against the Lean statement taken from the ledger, so that no row rests on a name alone.
The CSV columns that give matrix tables and evaluations are recomputed here in Python and
must agree with Lean's `decide`, which checks the same facts independently.
"""
import csv,re,itertools,os,sys
root=sys.argv[1] if len(sys.argv)>1 else '.'
P=lambda *a: os.path.join(root,*a)
L={r['lean_name']:r for r in csv.DictReader(open(P('ledger','ledger-m1.csv')))}
C=list(csv.DictReader(open(P('Research','M2','CONTRACTION-CLASSIFICATION.csv'))))
src={f:open(P('Research','M2',f)).read() for f in os.listdir(P('Research','M2')) if f.endswith('.lean')}
NS={'ContractionFree.lean':None,'ContractionClassification.lean':'Search','ContractionLift.lean':'Lift','ContractionSearch2.lean':'Search2','ContractionLift2.lean':'Lift2','AffineFree.lean':'Affine','ContractionMatrix6.lean':'M6'}
def find_decl(full):
    short=full.split('.')[-1]; parts=full.split('.')
    for f,s in src.items():
        for m in re.finditer(r'^theorem '+re.escape(short)+r'\b(.*?)(?=^theorem |^end |^#print|\Z)',s,re.M|re.S):
            # check namespace by nearest preceding 'namespace'
            pre=s[:m.start()]; nss=re.findall(r'^namespace (\S+)',pre,re.M); ends=re.findall(r'^end (\S+)',pre,re.M)
            stack=[]
            for line in re.findall(r'^(namespace|end) (\S+)',pre,re.M):
                if line[0]=='namespace': stack.append(line[1])
                elif stack and stack[-1]==line[1]: stack.pop()
                elif stack and stack[-1].endswith(line[1]): stack.pop()
            ns='.'.join(stack)
            if (ns+'.'+short).endswith('.'.join(parts[-3:])) or ns+'.'+short==full: return f,m.group(0),ns
    return None,None,None
# matrices
def matrices():
    out={}
    for f in ('ContractionFree.lean','ContractionMatrix6.lean'):
        s=src[f]
        for m in re.finditer(r'^namespace (M3|M4a|M4b|N1|N2|N3|N4)\n(.*?)^end \1',s,re.M|re.S):
            name=m.group(1); b=m.group(2)
            n=int(re.search(r'def nM : Fin (\d+)',b).group(1))
            def tab(body,ar):
                t={}
                for k in re.findall(r'\| ([\d, ]+?) => (\d+)',body):
                    t[tuple(int(x) for x in k[0].split(','))]=int(k[1])
                return t
            nM=tab(re.search(r'def nM.*?\n(.*?)\ndef dM',b,re.S).group(1),1)
            dM=tab(re.search(r'def dM.*?\n(.*?)\ndef des',b,re.S).group(1),2)
            des={k[0]:(v=='true') for k,v in [((int(a),),c) for a,c in re.findall(r'\| (\d+) => (true|false)',re.search(r'def des.*?\n(.*?)\ndef ',b,re.S).group(1))]}
            out[('M6.'+name) if f=='ContractionMatrix6.lean' else name]=(n,nM,dM,des)
    return out
MX=matrices()
# a tiny evaluator for Lean formula text over a matrix
TOK=re.compile(r'\(|\)|[A-Za-z_][\w.]*|\d+')
def parse(t):
    toks=TOK.findall(t); pos=[0]
    def atom():
        tk=toks[pos[0]]; pos[0]+=1
        if tk=='(':
            e=app(); assert toks[pos[0]]==')'; pos[0]+=1; return e
        return tk
    def app():
        h=atom(); args=[]
        while pos[0]<len(toks) and toks[pos[0]]!=')': args.append(atom())
        return (h,args) if args else h
    e=app(); return e
def ev(e,mx,env):
    n,nM,dM,des=mx
    N=lambda a:nM[(a,)]; D=lambda a,b:dM[(a,b)]
    I=lambda a,b:D(N(a),b); K=lambda a,b:N(D(N(a),N(b)))
    if isinstance(e,str): return env[e]
    h,a=e; v=[ev(x,mx,env) for x in a]
    return {'neg':lambda:N(v[0]),'disj':lambda:D(v[0],v[1]),'imp':lambda:I(v[0],v[1]),'PM_3_01':lambda:K(v[0],v[1]),
            'PM_4_01':lambda:K(I(v[0],v[1]),I(v[1],v[0])),'PM_2_33':lambda:D(D(v[0],v[1]),v[2]),
            'PM_4_34':lambda:K(K(v[0],v[1]),v[2]),'PM_3_02':lambda:K(I(v[0],v[1]),I(v[1],v[2])),
            'PM_4_02':lambda:K(K(I(v[0],v[1]),I(v[1],v[0])),K(I(v[1],v[2]),I(v[2],v[1])))}[h]()
def axioms_valid(mx):
    n,nM,dM,des=mx; N=lambda a:nM[(a,)]; D=lambda a,b:dM[(a,b)]; I=lambda a,b:D(N(a),b); R=range(n)
    ok=all(des[I(q,D(p,q))] for p in R for q in R) and all(des[I(D(p,q),D(q,p))] for p in R for q in R)
    ok&=all(des[I(D(p,D(q,r)),D(q,D(p,r)))] for p in R for q in R for r in R)
    ok&=all(des[I(I(q,r),I(D(p,q),D(p,r)))] for p in R for q in R for r in R)
    ok&=all(des[b] for a in R for b in R if des[a] and des[I(a,b)])
    return ok
def stmt(lean_statement):
    m=re.match(r'∀ ([\w ]+) : Formula, Derives \((.*)\)$',lean_statement.strip())
    if not m: m2=re.match(r'∀ ([\w ]+) : Formula, Derives (.*)$',lean_statement.strip()); return m2.group(1).split(),m2.group(2)
    return m.group(1).split(),m.group(2)
lean=['import Research.M2.AffineFree','import Research.M2.ContractionMatrix6','',
'/-!','# The deductive role of ∗1·2 in Section A: complete classification (CL-116)','',
'Experimental, AI-drafted, pending review by Codex. Generated by',
'`scripts/contraction/emit_package.py`; do not edit by hand.','',
'Deductive basis: `DerivesC`, the calculus of `Solution.lean` without ∗1·2, that is',
'∗1·3 (Add), ∗1·4 (Perm), ∗1·5 (Assoc), ∗1·6 (Sum) and modus ponens (∗1·1, ∗1·11), over',
'formulas built from variables, ∼ and ∨, with ⊃, ., ≡ defined by ∗1·01, ∗3·01, ∗4·01.','',
'For each of the 188 numbered schemata of Section A this file states the classification',
'against the schema\'s own Lean statement, as recorded in `ledger/ledger-m1.csv`:',
'The rule ∗3·03 is not a schema. It is counted separately and stated as a rule:',
'`free_3_03` says that `DerivesC` is closed under ∗3·03.',
'`free_*` is `∀ p …, DerivesC (statement)`; `needs_*` is `¬ ∀ p …, DerivesC (statement)`.',
'A derivation found at distinct variables is generalized by `DerivesC.instantiate`. A',
'refutation at distinct variables refutes the schema. Nothing here depends on the',
'quantified (∗9) research.','-/','',
'namespace Principia.NoTaut.Package','open Principia Principia.Formula Principia.NoTaut','',
'/-- `DerivesC` is closed under substitution, as `Derives` is (`Principia.instantiate`). -/',
'theorem DerivesC.instantiate (σ : Nat → Formula) {a : Formula} (d : DerivesC a) :',
'    DerivesC (substF σ a) := by','  induction d with',
'  | add p q => exact .add (substF σ p) (substF σ q)','  | perm p q => exact .perm (substF σ p) (substF σ q)',
'  | assoc p q r => exact .assoc (substF σ p) (substF σ q) (substF σ r)',
'  | sum p q r => exact .sum (substF σ p) (substF σ q) (substF σ r)','  | mp _ _ ih₁ ih₂ => exact .mp ih₁ ih₂','',
'/-- The substitution that sends variable i to the i-th argument. -/',
'def sub4 (p q r s : Formula) : Nat → Formula','  | 0 => p | 1 => q | 2 => r | _ => s','']
rows=[]; prints=['#print axioms Principia.NoTaut.Package.DerivesC.instantiate']
MATRIX_DESC={}
for k,(n,nM,dM,des) in MX.items():
    MATRIX_DESC[k]=dict(values=n,neg=' '.join(f'{a}↦{nM[(a,)]}' for a in range(n)),
        disj='; '.join(' '.join(str(dM[(a,b)]) for b in range(n)) for a in range(n)),
        designated=' '.join(str(a) for a in range(n) if des[a]),valid=axioms_valid((n,nM,dM,des)))
for r in C:
    name=r['lean_name'].replace('Principia.',''); pm=r['proposition']
    led=L[name]; ev_names=[e.strip() for e in r['evidence'].split(';')]
    primary=ev_names[0]; f,body,ns=find_decl(primary)
    row=dict(identifier=pm,entry_type=('rule' if 'Derives p →' in led['lean_statement'] else 'schema'),lean_name=r['lean_name'],page=led['page'],printed_statement=led['statement_pm'],lean_statement=led['lean_statement'],
             classification=('free of ∗1·2' if r['classification'].startswith('free') else 'needs ∗1·2'),method=r['classification'],
             evidence=r['evidence'],matrix='',values='',neg_table='',disj_table='',designated='',matrix_validates_primitives='',refuting_assignment='',target_value='',package_theorem='')
    if 'Derives p →' in led['lean_statement']:
        vars_=led['lean_statement'].split(':')[0].replace('∀','').split(); st=''
    else: vars_,st=stmt(led['lean_statement'])
    cst=st
    binder=' '.join(vars_)
    tid=f'{"free" if row["classification"].startswith("free") else "needs"}_{name[3:]}'
    if row['classification'].startswith('free'):
        schematic=bool(re.match(r'^theorem \S+ \(',body))
        args=' '.join(vars_)
        if schematic:
            proof=f'fun {args} => {primary} {args}'
        else:
            pad=vars_+['p']*(4-len(vars_))
            proof=f'fun {args} => DerivesC.instantiate (sub4 {" ".join(pad[:4])}) {primary}'
        body_c=re.sub(r'\bDerives\b','DerivesC',led['lean_statement'].split(', ',1)[1])
        if 'DerivesC p →' in body_c:   # the rule ∗3·03: stated as a rule, as in the ledger
            proof=f'fun {args} => {primary} {args}'
        lean+= [f'/-- {pm}, p. {led["page"]}. {row["method"]}. -/',f'theorem {tid} : ∀ {binder} : Formula, {body_c} :=',f'  {proof}','']
    else:
        mm=re.search(r'sound h \(env ([\d ]+)\)',body); envv=[int(x) for x in mm.group(1).split()]
        key=ns.split('.')[-1]; key=('M6.'+key) if key.startswith('N') else key
        mx=MX[key]; env={v:envv[i] for i,v in enumerate(vars_)}
        val=ev(parse(cst),mx,env)
        assert not mx[3][val], (pm,'Python evaluation disagrees')
        d=MATRIX_DESC[key]; assert d['valid'],key
        row.update(matrix=key,values=d['values'],neg_table=d['neg'],disj_table=d['disj'],designated=d['designated'],matrix_validates_primitives='yes (Lean: sound; Python: exhaustive)',
                   refuting_assignment=' '.join(f'{v}={env[v]}' for v in vars_),target_value=str(val))
        inst=' '.join(f'(var {i})' for i in range(len(vars_)))
        lean+= [f'/-- {pm}, p. {led["page"]}. Refuted by {key} at {row["refuting_assignment"]} (value {val}, not designated). -/',
                f'theorem {tid} : ¬ ∀ {binder} : Formula, DerivesC ({cst}) :=',f'  fun h => {primary} (h {inst})','']
    row['package_theorem']=f'Principia.NoTaut.Package.{tid}'
    prints.append(f'#print axioms Principia.NoTaut.Package.{tid}')
    rows.append(row)
lean+=['end Principia.NoTaut.Package','']+prints+['']
open(P('Research','M2','ContractionPackage.lean'),'w').write('\n'.join(lean))
with open(P('Research','M2','CONTRACTION-COMPLETE-CLASSIFICATION.csv'),'w',newline='') as fh:
    w=csv.DictWriter(fh,fieldnames=list(rows[0]),lineterminator='\n'); w.writeheader(); w.writerows(rows)
from collections import Counter
print(len(rows),Counter((r['entry_type'],r['classification']) for r in rows),len(prints))
