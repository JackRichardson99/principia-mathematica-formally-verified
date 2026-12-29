#!/usr/bin/env python3
"""DU-019: which of I1-I4 in trace-xtrace/TRACE-EQUALS-XTRACE.md (sha of 29 Dec 2026, 19:21) are copycats?
Own code, no use of the author's programs. A word is a list of 'A'/'E'; quantifier k of W has partner k in the negation.
Forced order (∗9·03-·08 as in Trace's AtStep, left first when alike): of an A and an E both come out, the A first (∗9·07·08); of two alike the left one."""
import itertools, sys
dual={'A':'E','E':'A'}
def forced(L,R):
    out=[];i=j=0
    while i<len(L) and j<len(R):
        l,r=('L',)+L[i],('R',)+R[j]
        if L[i][0]==R[j][0]: out.append(l); i+=1
        else: out+=[l,r] if L[i][0]=='A' else [r,l]; i+=1; j+=1
    return out+[('L',)+x for x in L[i:]]+[('R',)+x for x in R[j:]]
def copycat(L,R):
    seen=set()
    for side,q,k in forced(L,R):
        if q=='A': seen.add(k)
        elif isinstance(k,int) and k not in seen: return False
    return True
def neg(W): return [(dual[q],k) for q,k in W]
def imp(P,Q): return copycat(neg(P),Q)
def run(n):
    bad={x:[] for x in('id','I1','I2','I3','I4')}
    for m in range(0,n+1):
        for w in itertools.product('AE',repeat=m):
            W=[(q,k) for k,q in enumerate(w)]; s=''.join(w) or '-'
            if not imp(W,W): bad['id'].append(s)
            if (not w or w[0]=='A') and not imp([('E','i')]+W,W): bad['I1'].append(s)
            if not imp([('A','j')]+W,W): bad['I2'].append(s)
            if w and w[0]=='A' and not imp(W,[('A','j'),('E','i')]+W): bad['I4'].append(s)
            if not imp(W,[('E','i')]+W): bad['I3'].append(s)   # I3 is ∗9·1 itself, shown for comparison only
    return bad
if __name__=='__main__':
    for k,v in run(int(sys.argv[1]) if len(sys.argv)>1 else 6).items(): print(k,len(v),'fail; shortest:',v[:8])
