# Insert a CI step that builds a module's Research/M2 dependencies and checks every #print axioms line.
import re,os,sys,subprocess,yaml
root,mod,name,before=sys.argv[1],sys.argv[2],sys.argv[3],sys.argv[4]
d=os.path.join(root,'Research/M2')
mods={f[:-5]:open(os.path.join(d,f)).read() for f in os.listdir(d) if f.endswith('.lean')}
deps={m:re.findall(r'^import Research\.M2\.(\w+)',s,re.M) for m,s in mods.items()}
order=[];seen=set()
def v(m):
    if m in seen: return
    seen.add(m); [v(x) for x in deps[m] if x in mods]; order.append(m)
v(mod); depl=' '.join(order[:-1])
env=dict(os.environ,PATH=os.path.expanduser('~/.elan/bin')+':'+os.environ['PATH'])
out=subprocess.run(['lake','env','lean',f'Research/M2/{mod}.lean'],cwd=root,capture_output=True,text=True,env=env).stdout
lines=[l for l in out.splitlines() if l.startswith("'")]
assert len(lines)==mods[mod].count('#print axioms'), (len(lines),)
assert not re.search(r'error|sorry|warning',out), out[:500]
st=f'''      - name: {name}
        run: |
          set -o pipefail
          lake build Solution
          mkdir -p .lake/build/lib/lean/Research/M2
          for m in {depl}; do
            lake env lean -o .lake/build/lib/lean/Research/M2/$m.olean Research/M2/$m.lean > /dev/null
          done
          lake env lean Research/M2/{mod}.lean | tee "$RUNNER_TEMP/{mod}.log"
          test "$(grep -c '^#print axioms' Research/M2/{mod}.lean)" -eq {len(lines)}
'''
for l in lines: st+=f'          grep -Fx "{l}" "$RUNNER_TEMP/{mod}.log"\n'
st+=f'          ! grep -E "error|sorry|warning" "$RUNNER_TEMP/{mod}.log"\n'
p=os.path.join(root,'.github/workflows/comparator.yml'); y=open(p).read()
k=y.index(f"      - name: {before}") if before!='END' else len(y)
y=y[:k]+st+y[k:]; open(p,'w').write(y)
print(len(yaml.safe_load(open(p))['jobs']['comparator']['steps']),'steps;',len(lines),'axiom lines; deps',len(order)-1)
