#!/usr/bin/env python3
"""DU-016: inherited fidelity, computed again from scratch. Uses none of the repository's scripts.

usage: python3 -I inherit.py /path/to/clone
Two independent inputs for "PM cite":
  A  the column printed_citations of the five audit tables (what the auditors read)
  B  the layer `printed` of graph/edges.csv in PR #220 (from the Gutenberg transcription)
"""
import csv, io, re, subprocess, sys
from collections import Counter, defaultdict
clone = sys.argv[1]
def show(ref):
    return list(csv.DictReader(io.StringIO(subprocess.check_output(['git', '-C', clone, 'show', ref], text=True))))
TABLES = [('e2cbade', 'handover/fidelity-standard/ROUTE-CLASSES.csv'), ('466cb65', 'handover/cc-142-audit/ROUTE-CLASSES.csv'),
          ('225aa61', 'handover/cc-167/ROUTE-CLASSES.csv'), ('466cb65', 'handover/star24/ROUTE-CLASSES.csv'),
          ('466cb65', 'handover/star25/ROUTE-CLASSES.csv')]
OLD23 = ('466cb65', 'handover/cc-167/ROUTE-CLASSES.csv')
NUM = re.compile(r'∗?(\d+)·(\d+)')
def numbers(text):
    """'∗11·11·341' means ∗11·11 and ∗11·341; '∗22·33 ·34' likewise."""
    out, sec = [], None
    for tok in re.findall(r'∗\d+|·\d+', text or ''):
        if tok[0] == '∗': sec = tok
        elif sec: out.append(sec + tok)
    return out
rank = ['UNRESOLVED', 'ALTERNATIVE', 'PARTIAL', 'RECONSTRUCTED', 'EXACT-ANALOGUE', 'EXACT']
rows = {}
for ref, path in TABLES:
    for r in show(ref + ':' + path): rows[r['number']] = r
cls = {n: r['local_class'] for n, r in rows.items()}
cls_old = dict(cls); cls_old.update({r['number']: r['local_class'] for r in show(':'.join(OLD23))})
def model(n):
    s, d = n[1:].split('·')
    return {'23': '∗22·' + d, '25': '∗24·' + d}.get(s)
def closure(n, g):
    seen, todo = set(), [n]
    while todo:
        for k in g.get(todo.pop(), ()):
            if k not in seen: seen.add(k); todo.append(k)
    seen.discard(n)
    return seen
A = defaultdict(set)
for n, r in rows.items():
    A[n] |= set(numbers(r['printed_citations'])) - {n}
    if model(n): A[n] = {model(n)}
B = defaultdict(set); W = defaultdict(set)
for e in show('a81bf11:Research/Dependencies/graph/edges.csv'):
    if e['layer'] == 'printed' and e['role_or_place'] in ('demonstration', 'definition', 'general analogy'): B[e['source']].add(e['target'])
    if e['layer'] == 'reading' and e['how'].startswith('left out'): W[e['source']].add(e['target'])
# Directions given in prose or a bracket, read by Duet on pp. 217-223 (1910) and pp. 210-211 (second edition):
# "The proof proceeds as in ∗22·62" (∗22·621); "[Similar proof, by ∗4·41]" (∗22·69, model ∗22·68)
AS_IN = {'∗22·621': '∗22·62', '∗22·69': '∗22·68'}
# The graph has a false edge ∗22·61 -> ∗44·58 (a slip of the transcription); the page, p. 222, has [∗22·44·58]
B['∗22·61'] = {'∗22·44', '∗22·58'}
B0 = {k: set(v) for k, v in B.items()}
for n, m in AS_IN.items(): B[n].add(m)
def join(*gs):
    out = defaultdict(set)
    for g in gs:
        for k, v in g.items(): out[k] |= v
    return out
def figures(c, g, name):
    ex = [n for n in c if c[n] == 'EXACT']; ea = [n for n in c if c[n] == 'EXACT-ANALOGUE']
    bad = lambda ns: [n for n in ns if any(c.get(m) == 'PARTIAL' for m in closure(n, g))]
    be, ba = bad(ex), bad(ea)
    t = lambda ns, s: sum(n.startswith('∗%d·' % s) for n in ns)
    print('%-58s EXACT %3d inherit %3d | EA %3d inherit %3d | by section %s' % (name, len(ex), len(be), len(ea), len(ba),
          ' '.join('∗%d:%d/%d' % (s, t(be, s), t(ex, s)) for s in (14, 20, 21, 22, 24)), ))
    return set(be), set(ba)
print(Counter(cls_old.values())); print(Counter(cls.values()))
a1 = figures(cls_old, A, 'A audit citations, classes as in #220')
figures(cls_old, B0, 'B, numbers only, without directions in prose')
b1 = figures(cls_old, B, 'B transcription citations, classes as in #220')
a2 = figures(cls_old, join(A, W), 'A + announced omissions')
b2 = figures(cls_old, join(B, W), 'B + announced omissions')
print('A vs B, EXACT, printed: only A', sorted(a1[0] - b1[0]), 'only B', sorted(b1[0] - a1[0]))
print('A vs B, EXACT, expanded: only A', sorted(a2[0] - b2[0]), 'only B', sorted(b2[0] - a2[0]))
print('A vs B, analogue, printed:', sorted(a1[1] ^ b1[1]), 'expanded:', sorted(a2[1] ^ b2[1]))
figures(cls, B, 'B, after the decision of 29 Dec on p. 161'); figures(cls, join(B, W), 'B + omissions, after 29 Dec')
c = dict(cls); c['∗24·38'] = c['∗24·57'] = 'PARTIAL'
figures(c, B, 'B, ∗24·38 and ∗24·57 PARTIAL (finding F-01)'); figures(c, join(B, W), 'the same, expanded')
comm = [n for n, r in rows.items() if r.get('class_if_commutative_and_associative_laws_are_tacit') == 'EXACT' and cls[n] == 'PARTIAL']
c = dict(cls)
for n in comm: c[n] = 'EXACT'
for n in cls:
    if n.startswith('∗25·') and cls['∗24·' + n[4:]] == 'PARTIAL' and c['∗24·' + n[4:]] == 'EXACT' and cls[n] == 'PARTIAL': c[n] = 'EXACT-ANALOGUE'
figures(c, B, 'B, commutative/associative laws tacit (%d routes of ∗24)' % len(comm)); figures(c, join(B, W), 'the same, expanded')
# how concentrated is it?
src = Counter()
g = join(B, W)
for n in cls:
    if cls[n] == 'EXACT':
        for m in closure(n, g):
            if cls.get(m) == 'PARTIAL': src[m] += 1
print('PARTIAL routes behind most EXACT ones (expanded):', src.most_common(12))
for fix in (['∗20·13', '∗20·14'], ['∗20·13', '∗20·14', '∗20·4'], ['∗20·13', '∗20·14', '∗21·13', '∗21·14']):
    c = dict(cls)
    for n in fix: c[n] = 'EXACT'
    figures(c, B, 'B, if repaired: ' + ' '.join(fix)); figures(c, g, 'expanded, if repaired: ' + ' '.join(fix))
