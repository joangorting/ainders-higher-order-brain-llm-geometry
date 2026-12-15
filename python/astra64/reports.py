"""Consistency of summary files only. No raw-data or surrogate replay."""
import json
from pathlib import Path
from decimal import Decimal as D
from certify import need

def read(stem):
    return json.loads((Path('inputs')/(stem+'.json')).read_text(),parse_float=D)
def collect(d):
    if isinstance(d,dict):
        if 'KL5' in d:
            yield d
        else:
            for v in d.values():
                yield from collect(v)
def check():
    f=read('fmri_and_llm_results')
    rows=[f['fmri']['pooled_ladder']]+f['llm_gpt2']
    print('fmri_and_llm_results. I_conn[5], KL5_obs, (Omega(Q4)-Omega(P))/3 in nats.')
    for row in rows:
        i,k=row['I_conn']['5'],row['KL5_obs']
        v=row['Omega']['Q4']-row['Omega']['Q5']
        need(abs(abs(v-3*k)-row['theorem5_id_err'])<D('1e-14'),'error definition')
        print('%s %.11g %.11g %.11g'%(row['name'],i,k,v/3))
        if row['name']=='GPT2_Layer1_Top5_PCs_Uncorr':
            need(D('3.335')<i/k<D('3.336'),'layer 1 ratio')
    other=read('llm_trained_vs_untrained')
    discrepancies=[abs(x['Omega']['Q4']-x['Omega']['Q5']-3*x['KL5_obs']) for x in other]
    print('llm_trained_vs_untrained. |Omega gap - 3 KL| > 1e-8: %d/%d. Max %.9g.'%
          (sum(d>D('1e-8') for d in discrepancies),len(other),max(discrepancies)))
    rows=list(collect(read('qwen25_and_sensitivity_exact_ipf')))
    need(len(rows)==28 and all(x['B']==499 and x['ipf_tol']==D('1e-13') for x in rows),'roster')
    print('qwen25_and_sensitivity_exact_ipf. 28 summaries, 499 surrogates per row, nominal tolerance 1e-13.')
    for x in rows:
        need(abs(abs(x['OmQ4']-x['OmP']-3*x['KL5'])-x['thm5_err'])<D('1e-14'),'sensitivity error')
    for key,count in [('Q2',0),('Q3',2),('Q4',2),('surr_max',17)]:
        er='ipf_err_'+key
        st='ipf_steps_'+key
        failed=[x for x in rows if x[er]>x['ipf_tol']]
        need(len(failed)==count and all(x[st]==2000 for x in failed),'counts')
        print('%s above tolerance %d/28. All flagged rows record 2000 steps. Max error %.9g.'%
              (key,count,max(x[er] for x in rows)))
        for x in failed:
            print('  %s K%d %.9g'%(x['name'],x['K'],x[er]))
    for p in (D('0.05'),D('0.002')):
        hits=[x for x in rows if x['KL5_p_one_sided']<=p]
        print('KL5 p <= %s with surrogate maximum above tolerance: %d/%d rows.'%
              (p,sum(x['ipf_err_surr_max']>x['ipf_tol'] for x in hits),len(hits)))
    print('K2 rows:',sum(x['K']==2 for x in rows))
    print('Pooled fMRI K3 Gamma in first and last summaries: %.9g %.9g.'%
          (f['fmri']['pooled_ladder']['Gamma_obs'],next(x for x in rows if 'fMRI' in x['name'] and x['K']==3)['Gamma']))
    print('R_g printed in first summary:',f['R_g'])
if __name__=='__main__':
    check()
