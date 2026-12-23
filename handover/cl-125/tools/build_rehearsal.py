"""Build a disposable integration branch by merging refs in order (CL-123).
Conflicts in comparator.yml are deferred (the workflow is rebuilt step by step at the end);
NONVACUITY-REGISTRY.csv conflicts take the union of rows; any other conflict stops the build."""
import subprocess,sys,os
repo=sys.argv[1]; refs=sys.argv[2:]
env=dict(os.environ,GIT_AUTHOR_NAME='Claude',GIT_AUTHOR_EMAIL='noreply@anthropic.com',GIT_COMMITTER_NAME='Claude',GIT_COMMITTER_EMAIL='noreply@anthropic.com')
def git(*a): return subprocess.run(['git',*a],cwd=repo,capture_output=True,text=True,env=env)
WF='.github/workflows/comparator.yml'; REG='Research/M2/NONVACUITY-REGISTRY.csv'
for r in refs:
    if git('merge-base','--is-ancestor',r,'HEAD').returncode==0: print('already in',r); continue
    p=git('merge','--no-ff','--no-commit',r)
    un=[f for f in git('diff','--name-only','--diff-filter=U').stdout.split() if f]
    for f in un:
        if f==WF: git('checkout','--ours',WF); git('add',WF)
        elif f==REG:
            o=git('show',f':2:{REG}').stdout.splitlines(); t=git('show',f':3:{REG}').stdout.splitlines()
            rows=o+[l for l in t if l not in o]; open(os.path.join(repo,REG),'w').write('\n'.join(rows)+'\n'); git('add',REG)
    un=[f for f in git('diff','--name-only','--diff-filter=U').stdout.split() if f]
    if un: print('STOP at',r,'conflicts:',un); sys.exit(1)
    pr=r.split('/',1)[1]
    c=git('commit','-q','-m',f'Rehearsal: merge {pr}\n\nCo-Authored-By: Claude Opus 5.5 <noreply@anthropic.com>')
    print('merged',r, 'deferred workflow' if WF in p.stdout+p.stderr and 'CONFLICT' in p.stdout and WF in p.stdout else '')
