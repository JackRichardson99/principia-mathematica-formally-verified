"""Compile every Research/*.lean file of a checkout in import order, then scan it.
Usage: python3 build.py <checkout> <outdir>.  Reads nothing but the Lean files; changes nothing in them."""
import pathlib, re, subprocess, sys, concurrent.futures as cf
root, out = pathlib.Path(sys.argv[1]).resolve(), pathlib.Path(sys.argv[2]).resolve()
out.mkdir(parents=True, exist_ok=True)
here = pathlib.Path(__file__).resolve().parent
lib = root / '.lake/build/lib/lean'
mods = {'.'.join(p.relative_to(root).with_suffix('').parts): p for p in (root / 'Research').rglob('*.lean')}
deps = {m: [d for d in re.findall(r'^import\s+(\S+)', p.read_text(), re.M) if d in mods] for m, p in mods.items()}
def lean(src, *flags):
    return subprocess.run(['lake', 'env', 'lean', *flags, str(src)], cwd=root, capture_output=True, text=True)
def one(m):
    o = lib / (m.replace('.', '/') + '.olean'); o.parent.mkdir(parents=True, exist_ok=True)
    r = lean(mods[m], '-o', str(o))
    return m, r.returncode, r.stdout + r.stderr
done, bad, todo = set(), {}, set(mods)
with cf.ThreadPoolExecutor(4) as ex:
    fut = {}
    while todo or fut:
        for m in sorted(todo):
            if any(d in bad for d in deps[m]): bad[m] = 'a file it imports did not compile'; todo.discard(m)
            elif all(d in done for d in deps[m]): fut[ex.submit(one, m)] = m; todo.discard(m)
        if not fut: continue
        for f in cf.wait(fut, return_when=cf.FIRST_COMPLETED)[0]:
            m, rc, log = f.result(); del fut[f]
            if rc: bad[m] = log[-1500:]
            else: done.add(m)
            if 'sorry' in log: print('SORRY WARNING', m)
print(f'COMPILED {len(done)} of {len(mods)}')
for m, l in bad.items(): print('FAILED', m, l)
scan = (here / 'Scan.lean.in').read_text()
def sc(m):
    f = out / (m + '.scan.lean'); f.write_text(f'import Lean\nimport {m}\n' + scan.replace('MODULE', m))
    r = lean(f); f.unlink()
    return m, r.returncode, r.stdout + r.stderr
rows = []
with cf.ThreadPoolExecutor(4) as ex:
    for m, rc, log in ex.map(sc, sorted(done)):
        if rc: print('SCAN FAILED', m, log[-800:])
        rows += [l for l in log.splitlines() if l.startswith(('T|', 'A|'))]
(out / 'scan.txt').write_text('\n'.join(rows) + '\n')
print('ROWS', len(rows))
