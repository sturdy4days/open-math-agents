from pathlib import Path
import os,json,subprocess as sp,shutil,re
from collections import defaultdict
root=Path(__file__).parent;fx=root/'fixture';ev=root/'timings'
dest=Path(os.getenv('RESULTS_DEST','/workspace/lts-follow-up/dec5/188981-evidence'));dest.mkdir(parents=True,exist_ok=True)
def g(repo,*args):return sp.check_output(['git','-C',str(repo),*args],text=True).strip()
ws=fx/'ws'; bare=fx/'origin.git';original=g(fx/'seed','rev-parse','main'); head=g(bare,'rev-parse','refs/pull/7/head')
assert original==g(bare,'rev-parse','main')
parents={'reductions/s2.R1.lean':('reductions.0','statements/s2.lean'),'reductions/s2.R2.lean':('reductions.0','statements/s2.lean'),'reductions/s2.R1.H1.R1.lean':('reductions.1','reductions/s2.R1.lean'),'reductions/s2.R1.H1.R1.H1.R1.lean':('reductions.2','reductions/s2.R1.H1.R1.lean'),'proofs/s2.R1.H1.R1.H1.R1.H1.lean':('proofs','reductions/s2.R1.H1.R1.H1.R1.lean'),'proofs/s2.R2.H1.lean':('proofs','reductions/s2.R2.lean')}
groups=defaultdict(list);rows=[];output=(root/'report.txt').read_text();assert '6 would be merged' in output
for path,(level,parent) in parents.items():
 nm=path.replace('/','_');v=json.loads((ev/(nm+'.verdict')).read_text());t=json.loads((ev/(nm+'.timing')).read_text());c=t['candidate']
 assert v['verdict']=='accepted' and t['exit']==0 and 'kernel accepted;' in v['reason'] and 'depends on axioms' in v['log']
 assert g(ws,'diff','--name-only',c+'^',c)==path and g(ws,'rev-parse',c+':'+path)==g(bare,'rev-parse',head+':'+path)
 assert g(ws,'rev-parse',c+'^:'+parent)==g(bare,'rev-parse',head+':'+parent)
 rec={'file':path,'level':level,'parent':parent,'parent_blob':g(ws,'rev-parse',c+'^:'+parent),'blob':t['blob'],'candidate':c,'start_ns':t['start_ns'],'end_ns':t['end_ns'],'seconds':round((t['end_ns']-t['start_ns'])/1e9,2),'verdict':v['verdict'],'axioms':v['reason']};rows.append(rec);groups[level].append(rec)
phases={k:round((max(x['end_ns'] for x in v)-min(x['start_ns'] for x in v))/1e9,2) for k,v in groups.items()}
audit={'base':'29235e86dcf6e605322549728cd4d97359153c25','pr_head':'f92a4af4f78c36ce360271ef916dfc1ec8ac8b93','synthetic_main_before_and_after':original,'fixture_head':head,'dry_run':True,'lanes':1,'seconds_by_level':phases,'wall_seconds':int((root/'wall-seconds.txt').read_text()),'files':rows}
(dest/'results.json').write_text(json.dumps(audit,indent=2)+'\n')
for name in ['report.txt','run.log','setup.py','run.sh','real-check.sh','verify.py','runner.patch']:shutil.copy(root/name,dest/name)
for f in ev.glob('*.verdict'):shutil.copy(f,dest/f.name)
print('validated',len(rows),'files',phases,'end-to-end',audit['wall_seconds'])
