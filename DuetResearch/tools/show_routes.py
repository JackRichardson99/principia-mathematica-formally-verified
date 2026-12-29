"""Print Lean route declarations for sampled numbers with every classification word masked (DU-014)."""
import re,sys,glob,csv
R=sys.argv[1]; st=sys.argv[2]
want=[r['number'][1:].replace('·','_') for r in csv.DictReader(open(sys.argv[3])) if r['stratum']=='∗'+st]
files=sorted(glob.glob(R+'/Research/M3/*.lean'))
mask=re.compile(r'EXACT-ANALOGUE|EXACT|RECONSTRUCTED|PARTIAL|ALTERNATIVE|UNRESOLVED|exact route|by analogy')
pats=sys.argv[4].split(',')
for w in want:
    b=w.split('_')[1]
    names=[p.replace('N',w).replace('B',b+r'(?!\d)') for p in pats]
    print('=====',w)
    for f in files:
        t=open(f,encoding='utf-8').read().split('\n')
        i=0
        while i<len(t):
            m=re.match(r"^(?:private |protected |noncomputable )?(theorem|def|abbrev|structure)\s+([^\s({\[:]+)",t[i])
            if m and any(re.fullmatch(n,m[2]) for n in names):
                a=i
                while a>0 and t[a-1].strip() and not re.match(r'^(theorem|def|end|section|variable|private|open)',t[a-1]) and (t[a-1].startswith('/--') or t[a-1].endswith('-/') or not t[a-1].startswith(' ')): a-=1
                e=i+1
                while e<len(t) and (t[e].startswith(' ') ): e+=1
                print('--',f.split('/')[-1],i+1); print(mask.sub('[MASKED]','\n'.join(t[a:e])))
                i=e
            else: i+=1
