"""Ainders Track B. No data are uploaded. See the accompanying protocol before running main."""
import argparse, hashlib, io, itertools as it, json, math, platform, time, zipfile
from pathlib import Path
import h5py
import numpy as np
import openpyxl
import requests
import scipy
from scipy.io import loadmat
from scipy.stats import spearmanr
import torch

FILES = {
    'sedation.zip': ('https://api.repository.cam.ac.uk/server/api/core/bitstreams/e94a6722-da5b-4e53-8673-5e8ec106e0f7/content',
                     3694326663, '1ecceec316e8b3bbeaf4cb384bb84bab3d3e75fd95b85ff1b8dd5393075a9f88'),
    'worm.xlsx': ('https://wormwiring.org/si/SI%205%20Connectome%20adjacency%20matrices,%20corrected%20July%202020.xlsx',
                  4188190, '1f4fdbf84746b69b49a8da0816f52787860ce349b638dce37924ba80f90c70c9')
}
IDS = [2,3,5,6,7,8,9,10,13,14,18,20,22,23,24,25,26,27,28,29]
CH = ['Fz','C3','O1','O2','C4','Cz']
BASE = 'Sedation-RestingState/'
SEED = 413729
B = 999
K = 5
N = 80
E = 24
MARGIN = 0.10
FREQ = np.arange(80,121)
SAMPLES = 250+25*np.arange(N)
SYNTH = np.exp(2j*np.pi*FREQ[:,None]*SAMPLES/2500)
DT = torch.float64
def require(test, why):
    if not test:
        raise ValueError(why)

def digest(path):
    h = hashlib.sha256()
    with Path(path).open('rb') as f:
        for x in iter(lambda: f.read(2**20), b''):
            h.update(x)
    return h.hexdigest()

def fetch(cache, name):
    url, size, expected = FILES[name]
    cache.mkdir(parents=True,exist_ok=True)
    file = cache/name
    if not file.exists():
        part = cache/(name+'.part')
        for attempt in range(3):
            try:
                with requests.get(url,stream=True,timeout=(30,180)) as r:
                    r.raise_for_status()
                    with part.open('wb') as out:
                        for block in r.iter_content(2**20):
                            out.write(block)
                require(part.stat().st_size==size and digest(part)==expected,'download failed integrity check')
                part.replace(file)
                break
            except requests.RequestException:
                if attempt==2:
                    raise
                time.sleep(3*(attempt+1))
    require(file.stat().st_size==size and digest(file)==expected,'wrong input '+name)
    return file

def parity(p):
    return sum(a>b for a,b in it.combinations(p,2))%2

TOURS = np.array([p for p in it.permutations(range(5)) if p[0]==0 and p[1]<p[4]])
EVEN = np.array([not parity(p) for p in TOURS])
def geometry(d):
    # Last two axes are symmetric 5 x 5 distances.
    tours = d[...,TOURS,np.roll(TOURS,-1,axis=1)].sum(-1)
    g = abs(tours[...,EVEN].max(-1)-tours[...,~EVEN].max(-1))
    peak = tours.max(-1)
    delta = []
    for a,b,c,e in it.combinations(range(5),4):
        t = np.sort(np.stack([d[...,a,b]+d[...,c,e],d[...,a,c]+d[...,b,e],
                              d[...,a,e]+d[...,b,c]],-1),axis=-1)
        delta.append(t[...,2]-t[...,1])
    budget = 0.4*np.sum(delta,axis=0)
    require(np.all(g<=budget+1e-11) and np.all(5*g<=(3-math.sqrt(5))*peak+1e-10),
            'geometry bound')
    return g,peak,budget

STATES = np.array(list(it.product(range(3),repeat=5)))
XY = STATES*np.exp(2j*np.pi*np.arange(5)/5)
DIST = abs(XY[:,:,None]-XY[:,None,:])
G, PEAK, BUDGET = geometry(DIST)
POOLED = np.array([G[np.all(np.sort(STATES,axis=1)==np.sort(row),axis=1)].mean() for row in STATES])
RESID = G.reshape((3,)*5)
for axis in range(5):
    RESID = RESID-RESID.mean(axis,keepdims=True)
RESID = RESID.ravel()
SPAN = float(np.ptp(RESID))
CAL = -3*(2*math.sin(2*math.pi/5)-2*math.sin(math.pi/5))*2*(.225**5)

def solver(p):
    # Iterative proportional fitting starting from the uniform law.
    require(p.ndim==2 and p.shape[1]==243 and bool((p>0).all()),'support')
    require(float((p.sum(-1)-1).abs().max())<1e-11,'normalization')
    x = p.view(-1,3,3,3,3,3)
    goals = [x.sum(i,keepdim=True) for i in range(1,6)]
    q = torch.full_like(x,1/243)
    for step in range(1,1025):
        for i,t in enumerate(goals,1):
            q *= t/q.sum(i,keepdim=True)
        if step%8==0:
            err = float(torch.stack([(q.sum(i,keepdim=True)-t).abs().max()
                                     for i,t in enumerate(goals,1)]).max())
            if err<1e-13:
                break
    require(err<1e-13 and bool((q>0).all()),'IPF did not converge')
    logres = q.log()
    for i in range(1,6):
        logres = logres-logres.mean(i,keepdim=True)
    orth = float(logres.abs().max())
    require(orth<1e-10, 'dual residual')
    return q.reshape(-1,243), (step,err,orth)

def tensor(x,device):
    return torch.as_tensor(x, device=device, dtype=DT)

def scores(p):
    q,info = solver(p)
    g,bu,r = [tensor(v,p.device) for v in [G,BUDGET,RESID]]
    diff = (p-q)@g
    kl = (p*(p.log()-q.log())).sum(1)
    h = lambda x: -(x*x.log()).sum(1)
    tv = (p-q).abs().sum(1)/2
    checks = [(diff-(p-q)@r).abs(), (h(q)-h(p)-kl).abs(),
              diff.abs()-p@bu, diff.abs()-SPAN*tv, 2*tv.square()-kl]
    require(float(torch.stack(checks).max())<1e-9, 'closure identity')
    return torch.stack([diff/CAL,kl,p@g,q@g,p@bu,tv,((p-q)@tensor(POOLED,p.device))/CAL],dim=1),info

def table(power):
    # [batch,epochs,5,80] -> [batch,243]. Midranks on ties.
    b,e,k,n = power.shape
    require((k,n)==(K,N) and bool(torch.isfinite(power).all()),'power shape or NaN')
    val,idx = power.sort(dim=-1)
    require(bool((val[...,0]<val[...,-1]).all()),'constant envelope')
    ranks = torch.arange(n,device=power.device,dtype=DT).expand_as(power)
    if bool((val[...,1:]==val[...,:-1]).any()):
        ranks = (torch.searchsorted(val,val)+torch.searchsorted(val,val,right=True)-1).to(DT)/2
    u = .05+.9*(torch.empty_like(power).scatter_(-1,idx,ranks)+.5)/n
    u = u.permute(0,1,3,2).reshape(b,e*n,5)
    w = torch.stack([(1-u)**2,2*u*(1-u),u**2],-1)
    a = (w[:,:,0,:,None]*w[:,:,1,None,:]).reshape(b,e*n,9)
    c = (w[:,:,2,:,None]*w[:,:,3,None,:]).reshape(b,e*n,9)
    c = (c[:,:,:,None]*w[:,:,4,None,:]).reshape(b,e*n,27)
    return torch.bmm(a.transpose(1,2),c).reshape(b,243)/(e*n)

def phase_batch(coef,ph,device):
    z = torch.as_tensor(coef,device=device)
    v = torch.as_tensor(ph,device=device)
    syn = torch.as_tensor(SYNTH,device=device)
    y = (z[None,:,:,:]*v[:,:,None,:])@syn
    return table(y.abs().square())

def load_index(z):
    rows = loadmat(io.BytesIO(z.read(BASE+'datainfo.mat')),simplify_cells=True)['datainfo']
    lut = {(int(name[:2]),int(level)):(name,float(dose),float(hits))
           for name,level,dose,_,hits in rows}
    require(rows.shape==(80,5) and set(lut)==set(it.product(IDS,range(1,5))),'wrong metadata')
    require(len({x[0] for x in lut.values()})==80,'duplicate record')
    return lut

def read_eeg(z,name):
    with h5py.File(io.BytesIO(z.read(BASE+name+'.set')),'r') as d:
        eeg = d['EEG']
        fs,n,p,t = [eeg[k][()].item() for k in ('srate','nbchan','pnts','trials')]
        require((fs,n,p)==(250,91,2500) and t>=E and t==int(t),'unexpected EEGLAB format')
        decode = lambda x: ''.join(map(chr,x[()].ravel()))
        labels = [decode(d[obj]) for obj in eeg['chanlocs']['labels'][()].ravel()]
        require(len(set(labels))==91 and all(c in labels for c in CH),'electrodes')
        require(decode(eeg['data'])==name+'.fdt','record name mismatch')
    raw = np.frombuffer(z.read(BASE+name+'.fdt'),dtype='<f4').reshape(int(t),2500,91)
    x = raw[(int(t)-E)//2:(int(t)-E)//2+E].astype(float)
    require(np.isfinite(x).all() and (x.std(1)>0).all(),'invalid epoch')
    # Average reference, then retain the five sites and the Cz reference.
    x -= x.mean(2,keepdims=True)
    x = x[:,:,[labels.index(c) for c in CH]].transpose(0,2,1)
    return x,int(t)

def analyze(x,sid,level,b,device,batch,observed=None):
    coef = np.fft.rfft(x,axis=-1)[:,:,FREQ]
    options = [coef[:,:5],coef[:,:5]-coef[:,5:6]]
    rng = np.random.Generator(np.random.PCG64([SEED,sid,level]))
    phases = np.exp(2j*np.pi*rng.random((b+1,E,len(FREQ))))
    phases[0] = 1
    diag = np.zeros(3)
    parts = []
    for i in range(0,b+1,batch):
        ph = phases[i:i+batch]
        probs = torch.cat([phase_batch(y,ph,device) for y in options])
        if i==0 and observed is not None:
            p0 = probs[[0,len(ph)]]
            observed.append(torch.stack([p0,solver(p0)[0]],dim=1).cpu().numpy())
        out,info = scores(probs)
        diag = np.maximum(info,diag)
        parts.append(out.cpu().numpy().reshape(2,len(ph),-1))
    return np.concatenate(parts,axis=1),diag

def centered(z):
    # Each entry minus the mean over the other entries, symmetric in columns.
    return z-(z.sum(axis=-1,keepdims=True)-z)/(z.shape[-1]-1)

def decisions(all_scores):
    # n,4 conditions,2 references,1000 assignments,7 statistics
    require(all_scores.shape==(19,4,2,B+1,7),'main design')
    z = all_scores[...,0]
    changes = centered(z[:,2]-z[:,0])
    obs = changes[:,:,0]
    med = np.median(changes,axis=0)
    intervals = np.sort(obs,axis=0)[[4,14]].T
    pvals = (abs(med)>=abs(med[:,0:1])-1e-12).mean(1)
    same = bool((intervals[:,0]>MARGIN).all() or (intervals[:,1]<-MARGIN).all())
    small = bool((abs(intervals)<MARGIN).all())
    outcome = ('material' if same and (pvals<=.025).all() else
               'bounded' if small else 'inconclusive')
    return dict(decision=outcome,median=med[:,0].tolist(),interval=intervals.tolist(),
                phase_p=pvals.tolist(),participant_changes=obs.tolist(),
                median_by_level=np.median(centered(z)[...,0],axis=0).tolist())

def worm(file):
    wb = openpyxl.load_workbook(file,read_only=True,data_only=True)
    rows = list(wb['hermaphrodite chemical'].values)
    wb.close()
    classes = 'AVA AVB AVD AVE PVC RIM AIB AIY AIZ RIA'.split()
    ids = [c+s for c in classes for s in 'LR']
    names = [row[2] for row in rows[3:303]]
    require(len(set(names))==300 and len(set(rows[2][3:457]))==454,'matrix labels')
    mat = np.array([[0 if a is None else a for a in rows[3+names.index(n)][3:457]]
                    for n in ids],float)
    require(mat.shape==(20,454) and np.all(mat>=0) and np.all(mat.sum(1)>0),'matrix weights')
    y = np.sqrt(mat/mat.sum(1,keepdims=True))
    d = np.linalg.norm(y[:,None]-y[None,:],axis=-1)
    groups = np.array(list(it.combinations(range(10),5)))
    # Look up all 32 orientation choices per quintet.
    signs = np.array(list(it.product(range(2),repeat=5)))
    idx = 2*groups[:,None,:]+signs[None,:,:]
    g,m,_ = geometry(d[idx[:,:,:,None],idx[:,:,None,:]])
    require((m>0).all(),'degenerate profile')
    lookup = g/m
    assignments = np.array(list(it.product(range(2),repeat=10)))
    codes = assignments[:,groups]@np.array([16,8,4,2,1])
    values = lookup[np.arange(len(groups)),codes].mean(1)
    vals = (values+values[::-1])/2
    p = float((vals>=vals[0]-1e-12).mean())
    return dict(classes=classes,mean=float(vals[0]),mean_null=float(vals.mean()),
                upper_p=p,screen=bool(p<=.01),all_assignments=vals.tolist())

def controls(device):
    require(len(TOURS)==12 and EVEN.sum()==6,'cycles')
    tree = np.array([[0,2,4,4,3],[2,0,4,4,3],[4,4,0,2,3],[4,4,2,0,3],[3,3,3,3,0.]])
    require(geometry(tree)[0]==0 and max(G[(STATES==0).sum(1)>=2])<1e-12,'tree or collision')
    require(abs(G[-1]/PEAK[-1]-(3-math.sqrt(5))/5)<1e-12,'golden limit')
    require(np.max(abs(G-geometry(4*DIST)[0]/4))<1e-12,'scale')
    require(np.max(abs(G-geometry(DIST[:,::-1,::-1])[0]))<1e-12,'relabel')
    swap = [1,0,2,3,4]
    require(np.max(abs(G-geometry(DIST[:,swap][:,:,swap])[0]))<1e-12,'odd relabel')
    require(SPAN>.01 and np.max(abs(G-POOLED))>.001,'geometry degenerate')
    # Exact on the uniform even grid. Ordered high-minus-low rank modulation.
    u = .05+.9*(np.arange(N)+.5)/N
    weights = np.array([(1-u)**2,2*u*(1-u),u*u]).T
    mean = weights.mean(0)
    tilt = (weights*np.sign(u[:,None]-.5)).mean(0)
    base = mean[STATES].prod(1)
    delta = tilt[STATES].prod(1)
    alphas = np.array([-.75,-.10,0,.10,.75])
    models = base+alphas[:,None]*delta
    v,info = scores(tensor(models,device))
    require(np.max(abs(v[:,0].cpu().numpy()-alphas))<1e-9,'known tilt response')
    rng = np.random.default_rng(SEED)
    eta = sum(rng.normal(size=tuple(1 if i==j else 3 for i in range(5)))*.15 for j in range(5))
    p = np.exp(eta.reshape(1,-1))
    v,_ = scores(tensor(p/p.sum(),device))
    require(float(v[0,0].abs())<1e-9,'quartic null')
    # Independent NumPy reference, full Fourier check, and rank table contraction.
    x = rng.normal(size=(2,5,2500))
    c = np.fft.rfft(x,axis=-1)
    ph = np.exp(2j*np.pi*rng.random((2,1,len(FREQ))))
    b = c.copy()
    b[:,:,FREQ] *= ph
    y = np.fft.irfft(b,n=2500,axis=-1)
    gram_error = np.max(abs(y@y.transpose(0,2,1)-x@x.transpose(0,2,1)))/2500
    require(gram_error<1e-11,'Gram invariant')
    a = np.zeros_like(x,dtype=complex)
    a[:,:,FREQ] = b[:,:,FREQ]
    amp = abs(np.fft.ifft(a,axis=-1)[:,:,SAMPLES])**2
    ranks = amp.argsort(axis=-1).argsort(axis=-1).transpose(0,2,1).reshape(-1,5)
    w = weights[ranks]
    ref = np.array([np.prod(w[:,np.arange(5),st],axis=1).mean() for st in STATES])
    got = phase_batch(c[:,:,FREQ],ph[:,0][None],device).cpu().numpy()[0]
    maxerr = np.max(abs(ref-got))
    require(maxerr<1e-10,'NumPy vs torch')
    fake = np.zeros((19,4,2,B+1,7))
    require(decisions(fake)['decision']=='bounded','zero test')
    fake[:,2,:,0,0] = .2
    require(decisions(fake)['decision']=='material','signal test')
    fake[:,2,1,0,0] = -.2
    require(decisions(fake)['decision']=='inconclusive','reference test')
    return dict(range=SPAN,calibration=CAL,gram_err=float(gram_error),table_err=float(maxerr))

def run(args):
    device = args.device
    torch.set_num_threads(2)
    if device=='cuda':
        require(torch.cuda.is_available(),'no GPU runtime')
        torch.backends.cuda.matmul.allow_tf32=False
    start=time.monotonic()
    report = dict(mode=args.mode,device=device,seed=SEED,source=digest(__file__),
                  versions=[platform.python_version(),np.__version__,scipy.__version__,torch.__version__,
                            h5py.__version__,openpyxl.__version__,requests.__version__],
                  gpu=torch.cuda.get_device_name() if device=='cuda' else None,
                  cuda=torch.version.cuda,checks=controls(device))
    out=args.out
    out.mkdir(parents=True,exist_ok=True)
    print(report,flush=True)
    if args.mode=='worm':
        report['input']=FILES['worm.xlsx']
        report['worm']=worm(fetch(args.cache,'worm.xlsx'))
        print({k:v for k,v in report['worm'].items() if k!='all_assignments'})
    if args.mode in ('pilot','main'):
        ids = IDS[:1] if args.mode=='pilot' else IDS[1:]
        b = 31 if args.mode=='pilot' else B
        name = 'sedation.zip'
        report.update(input=FILES[name],participants=ids,surrogates=b,batch=args.batch,
                      columns=['Z','KL_nats','G','G_Q4','quartet_bound','TV','pooled_Z'])
        archive=fetch(args.cache,name)
        results=[]; metadata=[]; diags=[]; observed=[]
        with zipfile.ZipFile(archive) as z:
            lut=load_index(z)
            for sid in ids:
                one=[]; meta=[]
                for level in range(1,5):
                    key,dose,hits = lut[sid,level]
                    x,t = read_eeg(z,key)
                    s,d = analyze(x,sid,level,b,device,args.batch,observed)
                    if sid==2 and level==1:
                        ref,_ = analyze(x,sid,level,3,'cpu',2)
                        report['pilot_max_abs_cpu_difference']=float(np.max(abs(s[:,:4]-ref)))
                        require(report['pilot_max_abs_cpu_difference']<1e-8,'pilot device disagreement')
                    one.append(s); diags.append(d); meta.append((t,dose,hits))
                results.append(one); metadata.append(meta)
                print('finished',sid,round(time.monotonic()-start,1),'sec',flush=True)
        a=np.array(results); meta=np.array(metadata)
        require(np.isfinite(a).all(),'invalid scores')
        report['max_ipf_steps_marginal_dual']=np.max(diags,axis=0).tolist()
        laws=np.array(observed).reshape(len(ids),4,2,2,243)
        require(np.max(abs((laws[:,:,:,0]-laws[:,:,:,1])@G/CAL-a[:,:,:,0,0]))<1e-8,
                'stored primary laws disagree')
        np.savez_compressed(out/(args.mode+'.npz'),scores=a,metadata=meta,ids=ids,
                            diagnostics=diags,laws=laws,states=STATES,gap=G,pooled=POOLED)
        if args.mode=='main':
            report.update(decisions(a))
            changes=centered(a[:,2,:,:,0]-a[:,0,:,:,0])[:,:,0]
            pooled=centered(a[:,2,:,:,6]-a[:,0,:,:,6])[:,:,0]
            report['median_pooled_change']=np.median(pooled,0).tolist()
            report['median_order_specific_change']=np.median(changes-pooled,0).tolist()
            angular = centered((a[:,2,:,:,0]-a[:,0,:,:,0])-(a[:,2,:,:,6]-a[:,0,:,:,6]))
            angular_med = np.median(angular,axis=0)
            report['order_interval']=np.sort(angular[:,:,0],axis=0)[[3,15]].T.tolist()
            report['order_phase_p']=(abs(angular_med)>=abs(angular_med[:,0:1])-1e-12).mean(1).tolist()
            report['median_half_MC_drift']=np.median(abs(
                (a[:,2,:,1:500,0]-a[:,0,:,1:500,0]).mean(-1)-
                (a[:,2,:,500:,0]-a[:,0,:,500:,0]).mean(-1)),0).tolist()
            for key,vec in [('hit_loss',meta[:,0,2]-meta[:,2,2]),('dose',meta[:,2,1])]:
                ok=np.isfinite(vec)
                report[key+'_n']=int(ok.sum())
                report[key+'_spearman']=[float(spearmanr(vec[ok],d[ok]).statistic)
                    if ok.sum()>=3 and np.ptp(vec[ok])>0 and np.ptp(d[ok])>0 else None for d in changes.T]
            print(report['decision'],report['median'],report['interval'],report['phase_p'])
    report['elapsed_seconds']=time.monotonic()-start
    (out/(args.mode+'.json')).write_text(json.dumps(report,indent=2,allow_nan=False)+'\n')

if __name__=='__main__':
    parser=argparse.ArgumentParser()
    parser.add_argument('mode',choices=['check','pilot','main','worm'])
    parser.add_argument('--device',choices=['cuda','cpu'],default='cpu')
    parser.add_argument('--batch',type=int,default=128)
    parser.add_argument('--cache',type=Path,default=Path('cache'))
    parser.add_argument('--out',type=Path,default=Path('results'))
    args=parser.parse_args()
    require(args.batch>0,'nonpositive batch')
    run(args)
