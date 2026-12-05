from pathlib import Path
import os,re,sys,json,subprocess as sp,shutil
r=Path(__file__).parent;case=r/'fixture';case.mkdir(exist_ok=True);srcdir=Path(os.getenv('FIXTURE_SOURCES','/workspace/.oma-config/client/.oma/local-replay-188981'));srcdir.mkdir(parents=True,exist_ok=True)
seed=case/'seed'; origin=case/'origin.git';ws=case/'ws'
env=os.environ|dict(GIT_AUTHOR_NAME='Offline fixture',GIT_AUTHOR_EMAIL='fixture@invalid',GIT_COMMITTER_NAME='Offline fixture',GIT_COMMITTER_EMAIL='fixture@invalid')
def g(*args,at=case):return sp.check_output(['git','-C',str(at),*map(str,args)],env=env,text=True).strip()
def wr(rel,body):
 p=srcdir/rel;p.parent.mkdir(parents=True,exist_ok=True);p.write_text(body);return p
p='s2'
def red(i,parent,a,b):
 rid=p+i
 root='OMA.S_s2.main' if not parent else 'OMA.R_'+('s2'+parent).replace('.','_')+'.H1'
 target='type_of% @'+root if not parent else root
 module='OMAStatements.S_s2' if not parent else 'OMAReductions.'+root[4:-3]
 ns='OMA.R_'+rid.replace('.','_')
 return wr('reductions/'+rid+'.lean',f"""import {module}

namespace {ns}
def H1 : Prop := ∀ n : Nat, n ≤ n + {a}
def H2 : Prop := ∀ n : Nat, n ≤ n + {b}
theorem main : H1 → H2 → {target} := by
  intro h1 h2 n
  exact (h1 n).trans (by simpa [Nat.add_assoc] using h2 (n + {a}))
end {ns}
""")
def leaf(i):
 rid=p+i;mod='R_'+rid.replace('.','_')
 return wr('proofs/'+rid+'.H1.lean',f"""import OMAReductions.{mod}

theorem OMA.solution : OMA.{mod}.H1 := by
  intro n
  omega
""")
statement=wr('statements/s2.lean','import Mathlib\n\nnamespace OMA.S_s2\ntheorem main : ∀ n : Nat, n ≤ n + 21 := by omega\nend OMA.S_s2\n')
files=[red('.R1','',13,8),red('.R1.H1.R1','.R1',9,4),red('.R1.H1.R1.H1.R1','.R1.H1.R1',5,4),leaf('.R1.H1.R1.H1.R1'),red('.R2','',11,10),leaf('.R2')]
if not seed.exists():
 g('init','--bare','-b','main',origin); g('init','-b','main',seed)
 (seed/'data').mkdir(); (seed/'statements').mkdir(); (seed/'reductions').mkdir(); (seed/'proofs').mkdir()
 for f in ['proofs','reductions']:(seed/f/'.gitkeep').touch()
 (seed/'data/catalog.json').write_text(json.dumps({'problems':[],'meta':{'upstreamCommit':'9097e2f90e66d2f6244209cb1c07f7120d17ec53'}}))
 (seed/'data/extra.json').write_text('{"problems":[{"id":"s2"}]}')
 shutil.copytree(r/'trusted/tools',seed/'tools')
 shutil.copy(statement,seed/'statements/s2.lean')
 g('add','.',at=seed);g('commit','-qm','synthetic baseline',at=seed);g('push','-q',str(origin),'main',at=seed);g('switch','-c','batch',at=seed)
 for f in files:shutil.copy(f,seed/f.relative_to(srcdir))
 g('add','.',at=seed);g('commit','-qm','six self-authored offline arithmetic files',at=seed);g('push','-q',str(origin),'HEAD:refs/pull/7/head',at=seed)
 g('clone','-q',str(origin),ws)
head=g('rev-parse','refs/pull/7/head',at=origin)
(case/'pr.json').write_text(json.dumps({'number':7,'state':'open','title':'[batch] six offline arithmetic fixtures','user':{'login':'offline-fixture'},'base':{'ref':'main'},'head':{'sha':head},'html_url':'https://github.com/o/r/pull/7','created_at':'2026-12-01T00:00:00Z','body':''}))
(case/'order.json').write_text('{"asOf":"2099-01-01T00:00:00Z","earliest":{}}')
(case/'receipts.json').write_text('{"earliest":{}}')
bin=case/'bin';bin.mkdir(exist_ok=True)
stub=bin/'gh';stub.write_text('#!/bin/bash\ncase "$*" in\n  *"repos/o/r/pulls/7"*) cat "'+str(case/'pr.json')+'";;\n  *) echo "offline unexpected call $*" >&2; exit 1;;\nesac\n');stub.chmod(0o755)
print('fixture head',head)
