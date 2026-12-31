import re,json,subprocess,sys
src=open('/tmp/wt-62/Solution.lean').read()
lines=src.split('\n')
# split into top-level declaration blocks with names
blocks=[]  # (name, text)
cur=None; ns=[]
starts=[]
for i,l in enumerate(lines):
    m=re.match(r'^namespace (\S+)',l)
    if m: ns.append(m.group(1)); continue
    m=re.match(r'^end (\S+)',l)
    if m and ns and ns[-1]==m.group(1): ns.pop(); continue
    m=re.match(r'^(?:private )?theorem (\S+)',l)
    if m:
        nm=m.group(1)
        full=nm if nm.startswith('Principia.') else '.'.join(ns+[nm])
        starts.append((i,full,nm))
ends=[]
for k,(i,full,nm) in enumerate(starts):
    j=i+1
    while j<len(lines) and not re.match(r'^(theorem |private theorem |def |#print|/--|/-!|namespace |end |open |section|abbrev |lemma |@\[)',lines[j]): j+=1
    blocks.append((full,nm,'\n'.join(lines[i:j]).rstrip()))
seeds=set(json.load(open('/tmp/cd_found.json')))
free70=set(sys.argv[1].split(','))
helpers=[b for b in blocks if b[0].startswith('Principia.Rule.')]
hshort={b[1]:b[0] for b in helpers}
pm={b[0]:b for b in blocks if '.PM_' in b[0]}
def refs(text):
    body=text.split(':=',1)[1] if ':=' in text else text
    r=set()
    for t in re.findall(r'(?<![\w.])((?:Principia\.)?PM_\w+|[a-zA-Z]\w*)',body):
        if 'PM_' in t: r.add(t if t.startswith('Principia.') else 'Principia.'+t)
        elif t in hshort: r.add(hshort[t])
    return r
copyset={n for n in free70 if n not in seeds}
# helper closure
changed=True
while changed:
    changed=False
    for b in helpers:
        if b[0] in copyset: continue
        rs=refs(b[2])
        if all((x in seeds) or (x in copyset) or (x in hshort.values() and False) for x in rs if 'PM_' in x) and any(b[0] in refs(pm[c][2]) if c in pm else b[0] in refs(next(h[2] for h in helpers if h[0]==c)) for c in copyset):
            # helper used by something in copyset and its PM deps are available
            hrs=[x for x in rs if x.startswith('Principia.Rule.')]
            if all(h in copyset for h in hrs) or not hrs:
                copyset.add(b[0]); changed=True
    # add helpers needed by helpers
drop=set(sys.argv[2].split(',')) if len(sys.argv)>2 and sys.argv[2] else set()
copyset-=drop
def newname(full):
    if full in seeds: return 'Search.free_'+full.split('.PM_')[1]
    if full in copyset: return 'D_'+full.split('.')[-1]
    return None
out=[]
for full,nm,text in blocks:
    if full not in copyset: continue
    t=re.sub(r'\bDerives\b','DerivesC',text)
    t=re.sub(r'^(?:private )?theorem \S+','theorem '+newname(full),t,count=1)
    def rep(m):
        tok=m.group(1)
        if 'PM_' in tok:
            f=tok if tok.startswith('Principia.') else 'Principia.'+tok
            nn=newname(f)
            return nn if nn else tok
        if tok in hshort:
            nn=newname(hshort[tok]); return nn if nn else tok
        return tok
    head,sep,body=t.partition(':=')
    # rename references in both head (statement may mention PM_3_01 defs - keep defs) and body
    body=re.sub(r'(?<![\w.])((?:Principia\.)?PM_\w+|[a-zA-Z]\w*)',rep,body)
    # in statement head, theorem names never appear except defs (PM_3_01 etc.) which are defs, not in copyset
    out.append(head+sep+body)
hdr='''import Research.M2.ContractionClassification

/-
CL-094 · Section A proofs that become free of ∗1·2 once the search results
are available. Each is the proof in `Solution.lean`, copied with `Derives`
read as `DerivesC` and with every cited proposition replaced by its
∗1·2-free version: a `Search.free_…` theorem or another copy here. Lean
checks every copy. AI-drafted, pending review by Codex.
-/
namespace Principia.NoTaut.Lift
open Principia Principia.Formula Principia.NoTaut

'''
names=[re.match(r'theorem (\S+)',o).group(1) for o in out]
foot='\nend Principia.NoTaut.Lift\n\n'+'\n'.join(f'#print axioms Principia.NoTaut.Lift.{n}' for n in names)+'\n'
open('/tmp/wt-62/Research/M2/ContractionLift.lean','w').write(hdr+'\n\n'.join(out)+'\n'+foot)
print(len(out), sorted(x.split('.')[-1] for x in copyset if 'Rule' in x))
