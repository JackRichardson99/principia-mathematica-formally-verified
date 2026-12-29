#!/usr/bin/env python3
"""DU-019: the Consequence in section 2-3 of TRACE-EQUALS-XTRACE.md. If the kinds in a provable prefix strictly alternate, idle quantifiers may be
left out: every idle E first (one at a time, any order), then every idle A. Each removal must be a copycat X > X'. Own code; exhaustive."""
import sys, itertools; sys.dont_write_bytecode=True
import importlib.util, os
sp=importlib.util.spec_from_file_location('ic',os.path.join(os.path.dirname(os.path.abspath(__file__)),'idle_check.py')); ic=importlib.util.module_from_spec(sp); sp.loader.exec_module(ic)
n=int(sys.argv[1]) if len(sys.argv)>1 else 9; tot=bad=0
def rem(X,k): return [x for x in X if x[1]!=k]
def cop(X,Y):   # X > Y, partners are equal names; an idle quantifier has a name ('i',k)
    return ic.copycat(ic.neg(X),Y)
for m in range(1,n+1):
    for t0 in 'AE':
        W=[(t0 if k%2==0 else ic.dual[t0],k) for k in range(m)]
        for idle in itertools.product((0,1),repeat=m):
            X=[(q,('i',k) if idle[k] else k) for q,k in W]
            for t in 'EA':
                for q,k in [x for x in X if x[0]==t and isinstance(x[1],tuple)]:
                    Y=rem(X,k); tot+=1
                    if not cop(X,Y): bad+=1; print('fail',''.join(a for a,_ in X),k) if bad<6 else None
                    X=Y
print('removals',tot,'not copycats',bad)
