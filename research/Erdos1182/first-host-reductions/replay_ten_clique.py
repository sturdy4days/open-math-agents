"""Replay two general finite lemmas and the ten-clique exclusion against the first signed packet."""
from pathlib import Path
import argparse,subprocess,shutil,tempfile,os,fcntl,contextlib
w=Path(__file__).resolve().parent
parser=argparse.ArgumentParser()
parser.add_argument('--lean',default='lean')
parser.add_argument('--prior-path',default=os.environ.get('LEAN_PATH',''))
parser.add_argument('--registered',action='store_true',help='Also check the adapter using RegisteredFirst and RangeBase')
parser.add_argument('--build',type=Path)
a=parser.parse_args()
if not a.prior_path:raise SystemExit('Include BipartiteLower and its Mathlib dependencies on the prior Lean path.')
b=a.build or Path(tempfile.mkdtemp(prefix='first-ten-clique-'));b.mkdir(parents=True,exist_ok=True)
env={**os.environ,'LEAN_PATH':str(b.resolve())+':'+a.prior_path,'LEAN_NUM_THREADS':'1'}
for n in ['MatchingOrder','TenClique21','StarTable','StarForests']+(['RegisteredTen'] if a.registered else []):
    name=n+'.lean';shutil.copyfile(w/name,b/name)
    lock_path=os.environ.get('OMA_GRAPH_LOCK') if n=='RegisteredTen' else None
    with open(lock_path,'a') if lock_path else contextlib.nullcontext() as lock:
        if lock:fcntl.flock(lock,fcntl.LOCK_EX)
        p=subprocess.run([a.lean,'-j1','-M10500' if n=='RegisteredTen' else '-M4200','-DElab.async=false','-o',n+'.olean',name],cwd=b,env=env,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,text=True)
    (b/(n+'.log')).write_text(p.stdout);print(n,p.returncode,p.stdout.strip(),flush=True)
    if p.returncode or 'warning:' in p.stdout or 'sorryAx' in p.stdout:raise SystemExit(1)
