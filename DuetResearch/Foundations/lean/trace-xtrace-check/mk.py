# Duet's own builder: topological, 4 jobs, resumable, stops before the time limit
import re,os,subprocess,sys,time
from concurrent.futures import ThreadPoolExecutor,wait,FIRST_COMPLETED
R,O,limit=sys.argv[1],sys.argv[2],float(sys.argv[3]); roots=sys.argv[4:]
src=lambda m:f'{R}/{m.replace(".","/")}.lean'; ob=lambda m:f'{O}/{m.replace(".","/")}.olean'
D={}
def w(m):
    if m in D: return
    D[m]=[d for l in open(src(m)) for d in re.findall(r'^(?:public )?import (?:all )?([\w.]+)',l) if os.path.exists(src(d))]
    for d in D[m]: w(d)
for r in roots: w(r)
done={m for m in D if os.path.exists(ob(m)+'.ok')}; run={}; t=time.time()
def c(m):
    os.makedirs(os.path.dirname(ob(m)),exist_ok=True)
    r=subprocess.run(['lean','-DwarningAsError=false','-o',ob(m),src(m)],cwd=R,env=dict(os.environ,LEAN_PATH=O),capture_output=True,text=True)
    open(ob(m)+'.log','w').write(r.stdout+r.stderr)
    if r.returncode==0: open(ob(m)+'.ok','w').close()
    return r.returncode
with ThreadPoolExecutor(4) as ex:
    while len(done)<len(D):
        if time.time()-t<limit:
            for m in D:
                if m not in done and m not in run and len(run)<4 and all(d in done for d in D[m]): run[m]=ex.submit(c,m)
        if not run: break
        wait(run.values(),return_when=FIRST_COMPLETED)
        for m,f in list(run.items()):
            if f.done():
                del run[m]
                if f.result(): print('FAIL',m,open(ob(m)+'.log').read()[:1500]); os._exit(1)
                done.add(m)
print(len(done),'of',len(D),round(time.time()-t))
