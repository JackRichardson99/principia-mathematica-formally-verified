# Run every run-step of the comparator workflow locally, in order. Untrusted helper.
import yaml,subprocess,sys,os,time
repo=sys.argv[1]; out=open(sys.argv[2],'w')
st=yaml.safe_load(open(f'{repo}/.github/workflows/comparator.yml'))['jobs']['comparator']['steps']
env=dict(os.environ); env['PATH']=os.path.expanduser('~/.elan/bin')+':'+env['PATH']; env['RUNNER_TEMP']='/tmp/rt'
os.makedirs('/tmp/rt',exist_ok=True); fails=0
for i,s in enumerate(st):
    if 'run' not in s: out.write(f'{i}\tSKIP(uses)\t{s.get("uses")}\n'); continue
    t=time.time()
    p=subprocess.run(['bash','--noprofile','--norc','-e','-o','pipefail','-c',s['run']],cwd=repo,env=env,capture_output=True,text=True)
    r='PASS' if p.returncode==0 else 'FAIL'; fails+=r=='FAIL'
    out.write(f'{i}\t{r}\t{int(time.time()-t)}s\t{s.get("name")}\n'); out.flush()
    if r=='FAIL': out.write('   '+(p.stdout+p.stderr)[-600:].replace('\n','\n   ')+'\n')
out.write(f'TOTAL {len(st)} FAILS {fails}\n')
