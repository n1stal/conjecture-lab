#!/usr/bin/env python3
"""A one-sided, parity-aware mass relation. Run python3 reproduce.py.
The data are cached only after SHA-256 verification. Only a separate historical benchmark reads earlier estimated targets.
Neither the predictors nor the ground truth use extrapolations. Paths default to this directory, or to lane 4 on Colab.
"""
import hashlib
import json
import os
import platform
import sys
import time
from importlib.metadata import version
from pathlib import Path

import numpy as np
import pandas as pd
import requests
from scipy.stats import binomtest, false_discovery_control

ROOT = Path('/content/conjecture_lab_science/lane4_nuclear') if 'google.colab' in sys.modules or Path('/content/conjecture_lab_science').is_dir() else Path(__file__).resolve().parent
DATE = '2026-12-20'
START = time.perf_counter()
PIN = {
    'mass_1.mas26.txt': ('ame2026', '475e2b8e092ccb12855a2e0f56e51bbc72af797aaa385f173ad5afb4ec0ebe45'),
    'nubase_1.mas26.txt': ('ame2026', 'ba2a259fac030247542495f1c76b5c69f78e998e9a8ada517d66afb5f6a0ece5'),
    'mass_1.mas20.txt': ('ame2020', 'e8599c6d7f724fac91934e59f1b9de8fb8f63e820f4b39456b790665ed2a3307'),
    'nubase_4.mas20.txt': ('ame2020', '1585a5eea86c5e17e90307c7e6e786d060049c4039e392a261ff6db977df9859'),
    'mass16.txt': ('ame2016', '2167f57a2a98331e4649b2dd2b658a9006ed4fba1975729ebfe52a42b4b9218a')
}
SEED = 20261220
MAGIC = (8, 20, 28, 50, 82, 126)
DEFORM = (40, 60, 90, 100, 152, 162)
PAR = ['EE', 'EO', 'OE', 'OO']
# Row order i increases Z, column order j decreases N.
OFF = [(i, -j) for i in range(3) for j in range(3)]
W = np.array([1, -7/8, -1/8, -7/8, 1/2, 3/8, -1/8, 3/8, -1/4])
G = np.array([1, -1, 0, -1, 0, 1, 0, 1, -1])
COEF = np.array([1.06, 1500., .25])
KEYS = ['law', 'GK', 'smooth3', 'diagonal3', 'contrast3', 'global', 'local', 'GK3', 'unrestricted4']
MAN = dict(retrieved=DATE, source='IAEA Nuclear Data Services / AMDC', raw={}, processed={})


def sha(b):
    return hashlib.sha256(b).hexdigest()


def dump(path, value):
    def convert(a):
        return a.tolist() if hasattr(a, 'tolist') else str(a)
    (ROOT/path).write_text(json.dumps(value, indent=2, ensure_ascii=False,
                                      default=convert, allow_nan=False)+'\n',encoding='utf-8')


def fetch(name):
    edition, digest = PIN[name]
    url = 'https://www-nds.iaea.org/amdc/'+edition+'/'+name
    cache = ROOT/'data'/name
    if not cache.exists():
        r = requests.get(url, timeout=50)
        r.raise_for_status()
        if sha(r.content) != digest:
            raise ValueError('Changed source: '+url)
        cache.write_bytes(r.content)
    b = cache.read_bytes()
    assert sha(b) == digest
    MAN['raw'][name] = dict(url=url, sha256=digest, bytes=len(b), accession=edition+'/'+name)
    return b.decode('latin1').rstrip('\n').split('\n')


def save_table(df, file):
    path = ROOT/'data'/file
    # Keep printed mass and uncertainty precision. Avoid platform-specific
    # last digits in the derived error columns of these two large tables.
    if file in {'one_step.csv','island_errors.csv'}:
        derived = [k for k in df if k.startswith(('err_', 'rect_', 'strip_')) or k in KEYS]
        df = df.round({k:5 for k in derived})
    df.to_csv(path,index=False,lineterminator='\n',float_format='%.12g')
    MAN['processed'][file] = dict(rows=len(df), sha256=sha(path.read_bytes()))


def parse_ame(name, header, stop, end):
    # A # in an unrelated beta-energy field has no bearing on a mass.
    lines = fetch(name)[header:]
    masses, flags, labels = {}, set(), {}
    for l in lines:
        z, n = int(l[9:14]), int(l[4:9])
        assert z+n == int(l[14:19]) and (z,n) not in labels
        labels[z,n] = str(z+n)+l[20:23].strip()
        if '#' in l[28:end]:
            flags.add((z,n))
            continue                 # Estimated masses never enter the eligible dictionary.
        mass, sigma = float(l[28:stop]), float(l[stop:end])
        if sigma > 0 and np.isfinite(mass+sigma):
            masses[z,n] = (mass, sigma)
    MAN['raw'][name].update(rows=len(lines), mass_flagged=len(flags),
        positive_sigma=len(masses), other_exclusions=len(lines)-len(flags)-len(masses))
    return masses, flags, labels


def load():
    m, flags, labels = parse_ame('mass_1.mas20.txt',36,42,54)
    old, oldflags, _ = parse_ame('mass16.txt',39,41,52)
    lines = [x for x in fetch('nubase_4.mas20.txt') if x and not x.startswith('#')]
    ground, ok, ambiguous = set(), set(), set()
    for l in lines:
        z = int(l[4:7])
        k = z,int(l[:3])-z
        if l[67:68] == '*':
            ambiguous.add(k)
        if l[7] != '0':
            continue
        assert k not in ground
        ground.add(k)
        if '#' not in l[18:42] and l[18:31].strip() and l[31:42].strip() and float(l[31:42])>0:
            ok.add(k)
    assert set(labels) == ground
    MAN['raw']['nubase_4.mas20.txt'].update(rows=len(lines), ground=len(ground),
        non_ground=len(lines)-len(ground), unflagged_ground_positive_sigma=len(ok),
        uncertain_order_nuclides=len(ambiguous))
    m = {k:p for k,p in m.items() if k in ok}
    assert not set(m)&flags and not set(old)&oldflags
    save_table(pd.DataFrame([(labels[k], *k, *v, int(k in ambiguous)) for k,v in m.items()],
               columns=['nuclide','Z','N','ME_keV','sigma_keV','ordering_flag']), 'experimental.csv')
    MAN['selection'] = dict(eligible=len(m), excluded=len(labels)-len(m),
        criteria='AME2020 mass and sigma unflagged, sigma > 0, same NUBASE2020 ground-state checks. No spin, half-life or beta-energy fields used.')
    return m, old, flags, oldflags, labels, ambiguous


def stencil(z,n):
    return [(z+i,n+j) for i,j in OFF]


def domain(z,n):
    return z>=8 and n-z>=5 and n+z>=42


def table(targets, support, labels, ambiguous, truth=None, full=True):
    rows = []
    for z,n in sorted(targets):
        if not (domain(z,n) if full else z>=8 and n-z>=5):
            continue
        ks = stencil(z,n)
        if not all(k in support for k in ks[1:]):
            continue
        vals = [(0.,0.) if truth is None else truth[z,n]] + [support[k] for k in ks[1:]]
        m, sig = np.array(vals).T
        d = np.diff(np.diff(m.reshape(3,3),axis=0),axis=1).ravel()
        A = z+n
        base = m[1]+m[3]-m[4]
        row = dict(nuclide=labels[z,n],Z=z,N=n,A=A,parity=PAR[2*(z%2)+n%2],
                   ambiguous=any(k in ambiguous for k in ks),max_sigma=max(sig),
                   sigma_in=np.linalg.norm(W[1:]*sig[1:]),sigma_in_upper=abs(W[1:])@sig[1:],
                   sigma_law=np.linalg.norm(W*sig),sigma_GK=np.linalg.norm(G*sig),
                   base=base,H=d[1],V=d[2],D=d[3])
        if truth is not None:
            row.update(y=d[0],actual=m[0],sigma=sig[0])
        rows.append(row)
    return pd.DataFrame(rows)


def design(t):
    A = np.asarray(t.A,float)
    p = -(-1.)**A / np.sqrt(A)
    s = (60000-90000*A**(-1/3))/A
    d, h, v = [t[k].to_numpy() for k in ['D','H','V']]
    return dict(contrast3=np.c_[s,p,d-(v+h)/2], diagonal3=np.c_[s,p,d],
                smooth3=np.c_[1/A,A**(-4/3),p], GK3=np.c_[d,h,v],
                unrestricted4=np.c_[s,p,d,(v+h)/2])


def fit(x,y,mask):
    return {k:np.linalg.lstsq(f[mask],y[mask],rcond=None)[0] for k,f in x.items()}


def predict(x,betas):
    f = x['contrast3']
    ans = {k:x[k]@b for k,b in betas.items()}
    ans.update(law=f@COEF, GK=x['diagonal3'][:,2],
               global_=1.06*f[:,0]+3000*f[:,1],local=1.06*f[:,0]+.5*f[:,2])
    ans['global'] = ans.pop('global_')
    return ans


def score(errors,mask=None,weights=None):
    if mask is None:
        mask = np.ones(len(next(iter(errors.values()))),bool)
    mask = np.asarray(mask,bool)
    if not mask.any():
        return {'n':0}
    w = None if weights is None else np.asarray(weights)[mask]
    out = {'n':int(mask.sum())}
    for k,e in errors.items():
        e = np.asarray(e)[mask]
        out[k] = dict(rmse=np.sqrt(np.average(e*e,weights=w)),
                      mae=np.average(abs(e),weights=w), bias=np.average(e,weights=w))
    out['reduction_vs_GK_pct'] = 100*(1-out['law']['rmse']/out['GK']['rmse'])
    for k in errors:
        out[k]['ratio_to_GK'] = out[k]['rmse']/out['GK']['rmse']
    return out


def stratify(t,err):
    a,z,n,p = (t[k].to_numpy() for k in ('A','Z','N','parity'))
    near = lambda coord,vals: np.min(abs(coord[:,None]-np.array(vals)),axis=1)<=2
    magic = near(z,MAGIC)|near(n,MAGIC)
    groups = {k:p==k for k in PAR}
    groups.update(odd_A=a%2==1, even_A=a%2==0, magic=magic, outside_magic=~magic,
        subshell=near(n,DEFORM), sigma10=t.max_sigma<=10, sigma50=t.max_sigma<=50,
        clean_order=~t.ambiguous, Z104=z>=104, A100=a>=100)
    out = {k:score(err,v) for k,v in groups.items()}
    out['precision_weighted'] = score(err, weights=1/(50**2+t.sigma_law.to_numpy()**2))
    out['inverse_variance'] = score(err, weights=1/t.sigma_law.to_numpy()**2)
    return out



def published(t):
    """Three-input competitors added after review, no refitting.
    Fu's averaged mass-sign coefficients are quoted in Jiao Eq. 2
    and Arima & Zhao (2012). The positive-binding square is at A+1.
    Jiao Eqs. 3 and 7 already index the target mass A.
    """
    a = t.A.to_numpy(dtype=float)
    odd = (a % 2 == 1)
    return {'Fu': 74.0 + odd*69861.0/(a+1),
            'Jiao': np.where(odd,82900.0,13000.0)/a}


def domains(t):
    a = t.A.to_numpy()
    return dict(Fu_outside=int(np.sum(a<100)),Jiao_outside=int(np.sum((a%2==1)&(a<=100))),
                min_A=int(min(a)),max_A=int(max(a)))


def earlier_estimates(filename,frame):
    """Isolated retrospective comparator. Read flags only for previously
    selected, newly measured targets. Never passed to load/table/fit."""
    header, end, stop = {'mass16.txt':(39,52,41),'mass_1.mas20.txt':(36,54,42)}[filename]
    keys = list(zip(frame.Z, frame.N))
    targets = set(keys)
    values = {}
    raw = (ROOT/'data'/filename).read_bytes()
    assert sha(raw)==PIN[filename][1]
    for line in raw.decode('latin1').splitlines()[header:]:
        k = int(line[9:14]),int(line[4:9])
        if k in targets:
            fields = line[28:stop],line[stop:end]
            assert all('#' in f for f in fields)
            values[k] = [float(f.replace('#','.')) for f in fields]
    assert set(values)==targets
    return np.array([values[k] for k in keys]).T


# Morales et al. (2009) Eqs. 1,2: each triple is (delta Z,delta N,sign).
RELATIONS = (
    ((-2,2,1),(0,0,-1),(-1,0,1),(-2,1,-1),(0,1,1),(-1,2,-1)),
    ((0,2,1),(-2,0,-1),(-2,1,1),(-1,2,-1),(-1,0,1),(0,1,-1)),
)


def gk_average(t, masses):
    """Two-sided context only. Every placement must supply all five
    other experimental masses. There is no recursion or target use."""
    means,counts = [],[]
    for z,n in zip(t.Z,t.N):
        solutions = []
        for rel in RELATIONS:
            for u,v,sign in rel:
                other = {(z+i-u,n+j-v):w for i,j,w in rel if (i,j)!=(u,v)}
                assert len(other)==5 and (z,n) not in other
                if all(k in masses for k in other):
                    solutions.append(-sum(w*masses[k][0] for k,w in other.items())/sign)
        assert 1 <= len(solutions) <= 12
        means.append(np.mean(solutions))
        counts.append(len(solutions))
    return np.array(means),np.array(counts)


def gk_context(counts):
    return dict(mean=float(np.mean(counts)),minimum=int(min(counts)),
                maximum=int(max(counts)),complete=int(np.sum(counts==12)))


def breakdown(test,errors,subsets):
    z = test.Z.to_numpy()
    e,g = errors['law'],errors['GK']
    gain = g*g-e*e
    def block(mask):
        rms = np.sqrt(np.mean(e[mask]**2))
        gk = np.sqrt(np.mean(g[mask]**2))
        return dict(n=int(mask.sum()),law=rms,GK=gk,ratio=rms/gk,
                    share=float(gain[mask].sum()/gain.sum()),meets_10=bool(rms<=.9*gk))
    bands = {}
    for group in np.unique(z//5):
        sel = z//5==group
        bands[f'{min(z[sel])}–{max(z[sel])}'] = block(sel)
    ratios = {k:v['law']['rmse']/v['GK']['rmse'] for k,v in subsets.items()}
    med = {k:np.median(abs(errors[k])) for k in ['law','GK','smooth3']}
    return dict(wins=int(np.sum(abs(e)<abs(g))),ties=int(np.sum(abs(e)==abs(g))),
        win_fraction=np.mean(abs(e)<abs(g)),median_abs=med,
        median_reduction_pct=100*(1-med['law']/med['GK']),
        bands=bands,Au=block(z==79),no_Au=block(z!=79),no_75_79=block(z//5!=15),
        sigma10=block(test.max_sigma.to_numpy()<=10),
        disjoint_ratios=ratios,disjoint_min=min(ratios.values()),disjoint_max=max(ratios.values()),
        disjoint_meeting_10=sum(bool(a<=.9) for a in ratios.values()),
        share_top10=np.sort(gain)[-10:].sum()/gain.sum(),
        share_top30=np.sort(gain)[-30:].sum()/gain.sum())


def scan(errors):
    weights = np.arange(21)/20
    rms = np.array([np.mean(((1-w)*errors['global']+w*errors['local'])**2)**.5 for w in weights])
    return dict(weights=weights,rmse=rms,best_weight=weights[rms.argmin()])


def edition_controls(t,support,filename,truth,errors):
    """Append each retrospective comparator after computing the predictions."""
    assert all(k not in support for k in zip(t.Z,t.N))
    for key,delta in published(t).items():
        t[key] = t.base+delta
    t['GK_average'],counts = gk_average(t,support)
    t['GK_placements'] = counts
    t['AME_estimate'],t['AME_estimate_sigma'] = earlier_estimates(filename,t)
    for key in ('Fu','Jiao','GK_average','AME_estimate'):
        errors[key] = t[key].to_numpy()-truth
    return dict(domains=domains(t),gk_placements=gk_context(counts),
        wins_against_AME=int(np.sum(abs(errors['law'])<abs(errors['AME_estimate']))),
        A100=score(errors,t.A>=100),weight_scan=scan(errors))



def paired(errors,blocks,seed=SEED,B=50000):
    """Paired resampling of whole contiguous tiles. Two-sided signs act
    on tile sums of squared-loss differences, not individual nuclides."""
    rng = np.random.default_rng(seed)
    _,ids = np.unique(blocks,axis=0,return_inverse=True)
    n = np.bincount(ids)
    m = len(n)
    cols = ['law','GK','smooth3','diagonal3','global','local']
    cols.extend(k for k in ['Fu','Jiao','AME_estimate'] if k in errors)
    ss = np.column_stack([np.bincount(ids,weights=errors[k]**2) for k in cols])
    delta = ss[:,1:]-ss[:,[0]]
    diffs, rel, null = [],[],np.zeros(len(cols)-1,int)
    for start in range(0,B,1000):
        size = min(1000,B-start)
        w = rng.multinomial(m,np.full(m,1/m),size=size)
        rm = np.sqrt((w@ss)/(w@n)[:,None])
        diffs.append(rm[:,1:]-rm[:,[0]])
        rel.append(100*(1-rm[:,[0]]/rm[:,1:]))
        signs = 2*rng.integers(0,2,size=(size,m))-1
        null += (np.abs(signs@delta)>=abs(delta.sum(0))-1e-7).sum(0)
    ps = (null+1)/(B+1)
    qs = false_discovery_control(ps,method='bh')
    d = np.percentile(np.vstack(diffs),[2.5,97.5],axis=0)
    r = np.percentile(np.vstack(rel),[2.5,97.5],axis=0)
    rm = np.sqrt(ss.sum(0)/len(ids))
    result = dict(tiles=m, replicates=B, seed=seed, family=cols[1:])
    for i,k in enumerate(cols[1:]):
        win = int(sum(delta[:,i]>0))
        result[k] = dict(gain_keV=rm[i+1]-rm[0],ci95_keV=d[:,i],pct=100*(1-rm[0]/rm[i+1]),
                         ci95_pct=r[:,i],p_signflip=ps[i],q_BH=qs[i],tiles_won=win,
                         p_tile_sign=binomtest(win,m).pvalue)
    return result


def blocked(t,kind):
    """Predict only from outside the hidden region. Purge every training
    stencil sharing any mass with test stencils, including all eight inputs."""
    z,n = t.Z.to_numpy(),t.N.to_numpy()
    d = n-z
    x,y = design(t),t.y.to_numpy()
    errors = {k:np.zeros(len(y)) for k in KEYS}
    splits = []
    if kind=='strips':
        # Band [d0,d0+5] is hidden. Only d=d0 has eight external inputs.
        for d0 in np.unique(d):
            test = d==d0
            train = (d<d0-4)|(d-4>d0+5)
            assert np.all((d[test]-1)<d0)
            splits.append((test,train))
    else:
        # Hide [z-5,z] x [n,n+5], plus purge [z,z+2] x [n-2,n].
        for i,(a,b) in enumerate(zip(z,n)):
            train = (z+2<a-5)|(z>a+2)|(n<b-2)|(n-2>b+5)
            assert all(not (a-5<=zz<=a and b<=nn<=b+5) for zz,nn in stencil(a,b)[1:])
            splits.append((np.array([i]),train))
    weights = []
    for test,train in splits:
        beta = fit(x,y,train)
        weights.append(beta['contrast3'])
        pred = predict({k:v[test] for k,v in x.items()},beta)
        for k in errors:
            errors[k][test] = pred[k]-y[test]
    return dict(folds=len(splits), train_min=min(int(sum(mask)) for _,mask in splits),
                train_max=max(int(sum(mask)) for _,mask in splits),
                coefficient_range=np.array([np.min(weights,0),np.max(weights,0)]),
                overall=score(errors), heavy=score(errors,z>=68),
                parity=stratify(t,errors)), errors


def recursive(t,m,labels):
    """Withhold nine masses at once. A 5x5 patch supplies 16 external
    boundary measurements. Reconstruct increasing N-Z without teacher forcing."""
    x,y = design(t), t.y.to_numpy()
    zz,nn = t.Z.to_numpy(),t.N.to_numpy()
    rows = []
    for z,n in sorted(m):
        if not domain(z,n) or z<10 or z+n<44:
            continue
        keys = [(z-i,n+j) for i in range(-2,3) for j in range(-2,3)]
        if not all(k in m for k in keys):
            continue
        train = (zz+2<z-2)|(zz>z+2)|(nn<n-2)|(nn-2>n+2)
        betas = fit(x,y,train)
        inside = {(z-i,n+j) for i in range(3) for j in range(3)}
        outside = {k:m[k][0] for k in keys if k not in inside}
        pred = {k:outside.copy() for k in KEYS}
        for a,b in sorted(inside,key=lambda k:k[1]-k[0]):
            A = a+b
            s,p = (60000-90000*A**(-1/3))/A, -(-1.)**A/np.sqrt(A)
            row = dict(origin=labels[z,n],Z0=z,N0=n,nuclide=labels[a,b],depth=b-a-(n-z)+1)
            for k in KEYS:
                assert (a,b) not in pred[k]
                v = np.array([0]+[pred[k][q] for q in stencil(a,b)[1:]])
                _,h,l,d = np.diff(np.diff(v.reshape(3,3),axis=0),axis=1).ravel()
                vals = dict(GK=d,law=1.06*s+1500*p+.25*(d-(h+l)/2),
                            global_=1.06*s+3000*p,local=1.06*s+.5*(d-(h+l)/2),
                            contrast3=betas['contrast3']@[s,p,d-(h+l)/2],
                            smooth3=betas['smooth3']@[1/A,A**(-4/3),p],
                            diagonal3=betas['diagonal3']@[s,p,d],
                            GK3=betas['GK3']@[d,h,l],
                            unrestricted4=betas['unrestricted4']@[s,p,d,(h+l)/2])
                pred[k][a,b] = v[1]+v[3]-v[4]+vals['global_' if k=='global' else k]
                row[k] = pred[k][a,b]-m[a,b][0]
            rows.append(row)
    e = pd.DataFrame(rows)
    save_table(e,'island_errors.csv')
    errors = {k:e[k].to_numpy() for k in KEYS}
    out = dict(patches=len(e)//9,unique_targets=e.nuclide.nunique(),overall=score(errors),
               heavy=score(errors,e.Z0>=70),depth={str(i):score(errors,e.depth==i) for i in range(1,6)})
    return out


def compare(t,errors):
    z,n = t.Z.to_numpy(),t.N.to_numpy()
    # All entries within a given (Z mod 3, N mod 3) class have disjoint raw support.
    return dict(tiles5x8=paired(errors,np.c_[z//5,n//8]),
                tiles8x12=paired(errors,np.c_[z//8,n//12]),
                Z_bands=paired(errors,(z//5)[:,None]),
                disjoint={str(i)+str(j):score(errors,(z%3==i)&(n%3==j)) for i in range(3) for j in range(3)})


def information(x,y,tr):
    betas = fit(x,y,tr)
    calc = predict(x,betas)
    records = {}
    for k,p in calc.items():
        q = {'law':3, 'GK':0, 'global':2,'local':1}.get(k,len(betas.get(k,[])))
        n = int(sum(tr))
        ss = sum((p[tr]-y[tr])**2)
        dev = n*(1+np.log(2*np.pi*ss/n))
        records[k] = dict(parameters=q,rmse=np.sqrt(ss/n),aic=dev+2*(q+1),bic=dev+(q+1)*np.log(n))
    return records


def holdout_aux(t, e):
    """Preserve the parity and broad A trend, break spatial matching."""
    X = design(t)['contrast3']
    y = t.y.to_numpy()
    rng = np.random.default_rng(SEED)
    groups = list(t.groupby([t.A//20,t.parity]).indices.values())
    shuffled = []
    for _ in range(5000):
        c = X[:,2].copy()
        for ix in groups:
            c[ix] = rng.permutation(c[ix])
        shuffled.append(np.sqrt(np.mean((X[:,:2]@COEF[:2]+.25*c-y)**2)))
    actual = np.sqrt(np.mean(e['law']**2))
    return dict(rmse=actual,draws=len(shuffled),median=np.median(shuffled),
                reference95=np.percentile(shuffled,[2.5,97.5]),
                one_sided_p=(1+sum(shuffled<=actual))/(1+len(shuffled)),
                groups=len(groups),movable=sum(len(g) for g in groups if len(g)>1))



def followup(s,old,forecast,reference,oldflags20):
    """Secondary temporal test. Score every eligible 2020 forecast with
    new 2026 truth. Refresh the still-unscored list using 2026 inputs."""
    m,flags,labels = parse_ame('mass_1.mas26.txt',36,42,54)
    lines = [l for l in fetch('nubase_1.mas26.txt') if l and l[0]!='#']
    ground,ok,amb = set(),set(),set()
    for l in lines:
        k = int(l[4:7]),int(l[:3])-int(l[4:7])
        if l[67:68]=='*':
            amb.add(k)
        if l[7]=='0':
            ground.add(k)
            if '#' not in l[18:42] and l[18:31].strip() and l[31:42].strip() and float(l[31:42])>0:
                ok.add(k)
    MAN['raw']['nubase_1.mas26.txt'].update(rows=len(lines),ground=len(ground),
        non_ground=len(lines)-len(ground),unflagged_ground_positive_sigma=len(ok))
    m = {k:v for k,v in m.items() if k in ok}
    MAN['selection']['eligible_2026'] = len(m)
    observed = forecast.loc[[(z,n) in m for z,n in zip(forecast.Z,forecast.N)]].copy()
    coord = list(zip(observed.Z,observed.N))
    assert not set(coord)&set(old)
    observed['ME_2026'] = [m[k][0] for k in coord]
    observed['sigma_2026'] = [m[k][1] for k in coord]
    errors = {k:(observed[k]-observed.ME_2026).to_numpy() for k in ['law','GK','global','local']}
    mask = (observed.max_sigma<=50)&(observed.sigma_2026<=50)
    observed['combined_input_sigma'] = np.hypot(observed.sigma_in,observed.sigma_2026)

    delta_pred = predict(design(observed),s['training_coefficients'])
    errors.update({k:observed.base.to_numpy()+delta_pred[k]-observed.ME_2026.to_numpy()
                   for k in ['smooth3','diagonal3','contrast3']})
    for k in ['smooth3','diagonal3','contrast3']:
        observed[k] = delta_pred[k]+observed.base
    checks = edition_controls(observed,old,'mass_1.mas20.txt',observed.ME_2026.to_numpy(),errors)
    save_table(observed,'temporal_2026.csv')
    available3 = {k for k in oldflags20 if domain(*k) and
                  all(q in old for q in [stencil(*k)[i] for i in (1,3,4)])}
    s['coverage'] = dict(three=len(available3),three_observed=len(available3 & set(m)),
                         eight=len(forecast),eight_observed=len(observed),
                         eight_heavy=int((forecast.Z>=68).sum()))
    # This second panel is a repeat on a correlated table, not new cases.
    latest = table(m,m,labels,amb,m)
    newest = {k:v-latest.y.to_numpy() for k,v in predict(design(latest),s['training_coefficients']).items()}
    s['refresh_chart'] = dict(all=score(newest),heavy=score(newest,latest.Z>=68))
    s['temporal_2026'] = dict(**checks,all=score(errors),all_sigma50=score(errors,mask),
        paired=paired(errors, np.c_[observed.Z//5,observed.N//8]),
        heavy=score(errors,observed.Z>=68),
        inside_dev90=np.mean(abs(errors['law'])<=reference),
        inverse_variance=score(errors,weights=1/observed.combined_input_sigma.to_numpy()**2),
        winner_count=int(np.sum(abs(errors['law'])<abs(errors['GK']))),
        records=observed.to_dict('records'))
    refresh = table(flags,m,labels,amb)
    for k,v in predict(design(refresh),{}).items():
        refresh[k] = refresh.base+v
    refresh['lower90_ref'] = refresh.law-reference
    refresh['upper90_ref'] = refresh.law+reference
    save_table(refresh,'forecasts_2026.csv')
    s['forecasts_2026'] = refresh.to_dict('records')
    s['counts']['forecasts_2026'] = len(refresh)
    s['counts']['heavy_forecasts_2026'] = int((refresh.Z>=68).sum())
    print('Transfer RMSE', {k:v['rmse'] for k,v in s['temporal_2026']['all'].items() if isinstance(v,dict)})
    return errors




def covariance_test(t,err):
    """Use AMDC atomic-mass correlations with the printed mass-excess
    standard errors only on stencils wholly covered by the primary matrix."""
    import zipfile
    url = 'https://amdc.impcas.ac.cn/masstables/Ame2020/covariance.zip'
    digest = '34683516facd856b240178936632cb7952a1cb65579b3b806db4adc50f63f865'
    path = ROOT/'data'/'covariance.zip'
    if not path.exists():
        r = requests.get(url,timeout=50)
        r.raise_for_status()
        assert sha(r.content)==digest
        path.write_bytes(r.content)
    assert sha(path.read_bytes())==digest
    with zipfile.ZipFile(path) as zf, zf.open('covariance.mas20') as stream:
        data = pd.read_csv(stream,skiprows=5,sep=r'\s+',header=None,names=['a','b','c'])
    MAN['raw'][path.name] = dict(url=url,sha256=digest,bytes=path.stat().st_size,
        accession='covariance.mas20',rows=len(data))
    keys = np.unique(data.a)
    cov = np.full((len(keys),len(keys)),np.nan)
    i,j = np.searchsorted(keys,data.a),np.searchsorted(keys,data.b)
    cov[i,j] = cov[j,i] = data.c
    index = {int(code):i for i,code in enumerate(keys) if cov[i,i]>0}
    masses = pd.read_csv(ROOT/'data'/'experimental.csv')
    sd = {(row.Z,row.N):row.sigma_keV for row in masses.itertuples()}
    ix,rows = [],[]
    for row in t.itertuples():
        ks = stencil(row.Z,row.N)
        codes = [(z+n)*10000+10*z for z,n in ks]
        if not all(c in index for c in codes):
            continue
        ids = [index[c] for c in codes]
        block = cov[np.ix_(ids,ids)]
        if not np.isfinite(block).all():
            continue
        sig = np.array([sd[k] for k in ks])
        scale = sig/np.sqrt(np.diag(block))
        cm = block*np.outer(scale,scale)
        ix.append(row.Index)
        rows.append([row.nuclide,row.Z,row.N,row.sigma_law,np.sqrt(W@cm@W),np.sqrt(G@cm@G)])
    sub = pd.DataFrame(rows,columns=['nuclide','Z','N','independent_law','correlated_law','correlated_GK'])
    save_table(sub,'covariance_test.csv')
    errors = {k:v[ix] for k,v in err.items()}
    wt = 1/(sub.correlated_law.to_numpy()**2+50**2)
    return dict(overall=score(errors),heavy=score(errors,sub.Z>=68),
                precision_weighted=score(errors,weights=wt),
                heavy_weighted=score(errors,sub.Z>=68,weights=wt),
                sigma_independent_median=float(sub.independent_law.median()),
                sigma_correlated_median=float(sub.correlated_law.median()))



def calculate():
    for sub in ['data','figures','animations']:
        (ROOT/sub).mkdir(exist_ok=True,parents=True)
    m,old,flags,oldflags,labels,amb = load()
    t = table(m,m,labels,amb,m)
    x,y = design(t),t.y.to_numpy()
    tr = (t.Z<=65).to_numpy()
    te = (t.Z>=68).to_numpy()
    beta = fit(x,y,tr)
    raw = predict(x,beta)
    raw.update(published(t))
    # Auxiliary refits and the two-sided contextual benchmark never enter
    # the one-sided spatial CV or the frozen rule.
    a = t.A.to_numpy()
    Xj = np.column_stack([(a%2==0)/a,(a%2==1)/a])
    jk = np.linalg.lstsq(Xj[tr],y[tr],rcond=None)[0]
    raw['Jiao_refit'] = Xj@jk
    direction = raw['GK']-raw['global']
    lam = np.linalg.lstsq(direction[tr,None],(y-raw['global'])[tr],rcond=None)[0][0]
    raw['shrunk_GK'] = raw['global']+lam*direction
    avg,counts = gk_average(t,m)
    t['GK_placements'] = counts
    raw['GK_average'] = avg-t.base.to_numpy()
    err = {k:p-y for k,p in raw.items()}
    heavy = {k:v[te] for k,v in err.items()}
    test = t[te].reset_index(drop=True)
    for row in t.itertuples():
        vals = np.array([m[k][0] for k in stencil(row.Z,row.N)])
        assert abs(G@vals+err['GK'][row.Index])<1e-6
        assert abs(W@vals-x['contrast3'][row.Index,:2]@COEF[:2]+err['law'][row.Index])<1e-6
    stats = dict(date=DATE,units='keV', seed=SEED, coefficients=COEF, residual_weights=W,
        squared_norms=dict(law=W@W,GK=G@G),training_coefficients=beta, training_information=information(x,y,tr),
        development=score(err,tr), buffer_rows=int(sum(~(tr|te))),
        heavy=score(heavy), heavy_groups=stratify(test,heavy), heavy_comparison=compare(test,heavy),
        heavy_shuffle=holdout_aux(test,heavy), full_descriptive=score(err),
        ranges={k:[int(t[k].min()),int(t[k].max())] for k in ('A','N','Z')})
    stats['heavy_distribution'] = breakdown(test,heavy,stats['heavy_comparison']['disjoint'])
    stats['published_controls'] = dict(
        status='Added after independent review. The original checkpoint included Jiao even A only.',
        Fu='Averaged formula as quoted in Jiao (2018), Eq. 2, checked in Arima & Zhao (2012). In keV: 74 even, 74+69861/(A+1) odd. A >= 100.',
        Jiao='Eqs. 3 and 7. In keV: 13000/A even (A >= 42), 82900/A odd (A > 100).',
        AME='Only earlier # targets as competing forecasts against later experimental evaluations.',
        heavy_domains=domains(test),development_domains=domains(t[tr]),
        Jiao_refit=jk,shrunk_GK_lambda=lam,placements=gk_context(counts[te]),
        heavy_complete_GK=score(heavy,counts[te]==12))
    stats['weight_scan'] = dict(development=scan({k:e[tr] for k,e in err.items()}),heavy=scan(heavy))
    stats['review'] = dict(date=DATE,verdict='PASS_WITH_REVISIONS',reviewer='claude-fable-5-2',
        document='REDTEAM_AUDIT.md',sha256='f2ce7cf4918911576d4f2e587fec2376c4581188a51ab5126bcd3ef7f21ce975',
        audited_script='cb51e2b248d2e3aa4f2853d0082b8ffaa160d10ecbbbb5f22d99313d116fe960',
        scope='Independent AI review of the original package. Revised outputs have not been re-reviewed.',
        selection='GK-only target retained after examining AME2026. The 24 cases are not independent confirmation.')
    print('Heavy RMSE', {k:v['rmse'] for k,v in stats['heavy'].items() if isinstance(v,dict)})
    stats['strips'], se = blocked(t,'strips')
    stats['rectangles'], re = blocked(t,'rectangles')
    stats['rect_comparison'] = compare(t,re)
    stats['islands'] = recursive(t,m,labels)
    save_table(t.assign(**{'err_'+k:v for k,v in err.items()},
                  **{'rect_'+k:v for k,v in re.items()},**{'strip_'+k:v for k,v in se.items()}),
               'one_step.csv')
    print('CV:',stats['rectangles']['overall']['contrast3'],stats['islands']['overall']['law'],flush=True)
    # Historical transfer, without using 2020 neighbor values. The frozen
    # constants were selected with access to part of 2020, so this is retrospective.
    dated = table(set(m)-set(old),old,labels,amb,m)
    def locked(frame):
        vals = predict(design(frame),{})
        return {k:v for k,v in vals.items() if k in ['law','GK','global','local']}
    past = {k:v-dated.y.to_numpy() for k,v in locked(dated).items()}
    checks = edition_controls(dated,old,'mass16.txt',dated.actual.to_numpy(),past)
    stats['hindcast'] = dict(**checks,all=score(past),heavy=score(past,dated.Z>=68),
        previously_flagged=sum(k in oldflags for k in zip(dated.Z,dated.N)))
    save_table(dated.assign(**{'err_'+k:v for k,v in past.items()}),'hindcast.csv')
    outdomain = table(m,m,labels,amb,m,full=False)
    ext = {k:v-outdomain.y.to_numpy() for k,v in locked(outdomain).items()}
    stats['below_A42'] = score(ext,outdomain.A<42)
    # A conditional forecast spread, using empirical absolute errors. No
    # Gaussian assumption and no claim of nominal coverage at the frontier.
    q = np.quantile(abs(err['law'][tr]),.9,method='higher')
    stats['measurement_sensitivity'] = {}
    # Assess how much of the advantage could arise from mass noise.
    # Under centered errors, E[e^2] = e_true^2 + w^T Cov w. An upper
    # bound on the latter holds for any within-stencil correlation matrix.
    for threshold in [10,50,None]:
        cut = np.ones(len(test),bool) if threshold is None else test.max_sigma<=threshold
        tt = test[cut]
        sigmas = np.array([[m[k][1] for k in stencil(z,n)] for z,n in zip(tt.Z,tt.N)])
        advantage = np.mean(heavy['GK'][cut]**2-heavy['law'][cut]**2)
        bound = np.mean((sigmas@abs(G))**2)
        diag = np.mean((sigmas**2)@(G**2-W**2))
        stats['measurement_sensitivity'][str(threshold)] = dict(n=len(tt),
            observed_GK_minus_law_MSE=advantage,diagonal_noise_gap=diag,
            worst_GK_noise=bound,lower_after_worst_correction=advantage-bound)
    stats['calibration'] = dict(dev_abs90=q,heavy_fraction_inside=np.mean(abs(heavy['law'])<=q),
        heavy_abs90=np.quantile(abs(heavy['law']),.9,method='higher'),
        all_abs90=np.quantile(abs(err['law']),.9,method='higher'),
        heavy_sigma_median=np.median(test.sigma),heavy_sigma_law_median=np.median(test.sigma_law))
    future = table(flags,m,labels,amb)
    for k,v in locked(future).items():
        future[k] = future.base+v
    future['lower90_ref'] = future.law-q
    future['upper90_ref'] = future.law+q
    save_table(future,'predictions.csv')
    stats['predictions'] = future.to_dict('records')
    # Illustrative published measurement, arXiv:2210.10674 Table I and Sec. III F.
    rh = future[future.nuclide=='120Rh'].iloc[0]
    stats['external_example'] = dict(nuclide='120Rh',ME_keV=-58614.,sigma_keV=58.,
        law_error=rh.law+58614.,GK_error=rh.GK+58614.,source='https://arxiv.org/pdf/2210.10674')
    stats['counts'] = dict(eligible=len(m),one_step=len(t),support_nuclei=len(set(k for z,n in
        zip(t.Z,t.N) for k in stencil(z,n))),predictions=len(future),hindcast=len(dated))
    later = followup(stats,m,future,q,flags)
    stats['weight_scan']['pooled_transfer'] = scan({
        k:np.r_[past[k],later[k]] for k in ('global','local')})
    stats['counts']['transfer_total'] = len(dated)+len(later['law'])
    stats['counts']['transfer_heavy'] = int((dated.Z>=68).sum())+stats['temporal_2026']['heavy']['n']
    stats['covariance'] = covariance_test(t,err)
    stats['hardware'] = dict(platform=platform.platform(),logical_cpus=os.cpu_count(),
        model=next((l.split(':')[-1].strip() for l in Path('/proc/cpuinfo').read_text().splitlines()
                    if l.startswith('model name')),'unknown') if Path('/proc/cpuinfo').exists() else platform.processor())
    stats['versions'] = {'python':platform.python_version(),**{p:version(p) for p in
                         ('numpy','scipy','pandas','requests','matplotlib','imageio-ffmpeg','pillow')}}
    stats['seconds_numeric'] = time.perf_counter()-START
    dump('metrics.json',stats)
    dump('data_manifest.json',MAN)
    return stats,t,err,m,labels,future


INK, MUTE, BLUE, ORANGE, TEAL, LINE = '#132E44','#476278','#1764A1','#CE6419','#00796D','#D8E2EA'


def heat(t,err):
    return np.abs(err['GK'])-np.abs(err['law'])


def draw(stats,t,err,m,labels,future):
    from matplotlib.figure import Figure
    from matplotlib.backends.backend_agg import FigureCanvasAgg
    import matplotlib as mpl
    from matplotlib.colors import LinearSegmentedColormap, Normalize
    from matplotlib.patches import Rectangle
    cm = LinearSegmentedColormap.from_list('delta',[ORANGE,'#F3EDE3','#ECF3F8',BLUE],N=256)
    norm = Normalize(-160,160,clip=True)
    def figure():
        f = Figure(figsize=(13.6,7.6),facecolor='white')
        FigureCanvasAgg(f)
        return f
    def stamp(f,head,sub):
        f.text(.055,.923,head,fontsize=22,weight='bold',color=INK)
        f.text(.055,.872,sub,fontsize=12,color=MUTE)
        f.add_artist(mpl.lines.Line2D([.055,.955],[.842,.842],lw=1,color=LINE))
    def pretty(ax):
        ax.spines[['right','top']].set_visible(False)
        ax.spines[['left','bottom']].set_color('#A5B9C6')
        ax.tick_params(colors=MUTE,length=3,labelsize=10)
        ax.set_axisbelow(True)
    def title(x,s):
        f.text(x,.786,s,fontsize=13,weight='bold',color=INK)
    def save(name):
        f.savefig(ROOT/'figures'/name,dpi=300,facecolor='white')
    f = figure()
    stamp(f,'Where a local parity correction helps',
          'Atomic mass excess   /   AME2020 and NUBASE2020   /   Each colored square predicts one measured nucleus from eight neighbors.')
    title(.055,'A   |   Absolute error saved against single transverse GK')
    title(.698,'B   |   Heavy holdout')
    a = f.add_axes([.075,.165,.561,.568])
    pretty(a)
    a.set(xlim=(-3,183),ylim=(-3,121),xticks=np.arange(0,181,20),yticks=np.arange(0,121,20))
    a.set_xlabel('Neutron number  N',color=INK,labelpad=5)
    a.set_ylabel('Proton number  Z',color=INK,labelpad=5)
    for i in MAGIC:
        a.axvline(i,color=LINE,lw=.65,zorder=0)
        if i<120:
            a.axhline(i,color=LINE,lw=.65,zorder=0)
    a.axhspan(67.5,121,color='#F3F8FB',zorder=-1)
    a.axhline(67.5,color=MUTE,ls=(0,(4,3)),lw=.85)
    a.text(1,71,'Z ≥ 68   /   held back from fitting',color=MUTE,fontsize=10)
    # Data-sized cells, so no overlap even at print resolution.
    grid = np.zeros((121,184,4))
    for z,n in labels:
        grid[z,n] = mpl.colors.to_rgba('#BCCBD4' if (z,n) in m else '#E7ECF0')
    grid[t.Z,t.N] = cm(norm(heat(t,err)))
    a.imshow(grid,extent=[-.5,183.5,-.5,120.5],interpolation='nearest',origin='lower',aspect='auto',zorder=2)
    a.scatter(future.N,future.Z,marker='o',s=12,linewidths=.7,facecolors='none',edgecolors=INK,zorder=3)
    a.text(1,111,f'{len(t):,} one-step tests',fontsize=15,weight='bold',color=INK)
    a.text(1,104,f'{len(future)} open circles mark AME2020 gaps',fontsize=10,color=MUTE)
    a.text(1,98,'24 of them measured by AME2026',fontsize=10,color=MUTE)
    a.text(1,92,'Shell lines at 8, 20, 28, 50, 82, 126',fontsize=9,color=MUTE)
    cb = f.colorbar(mpl.cm.ScalarMappable(norm,cm),cax=f.add_axes([.235,.053,.25,.016]),
                    orientation='horizontal',ticks=[-160,0,160],extend='both')
    cb.outline.set_visible(False)
    cb.ax.tick_params(labelsize=9,length=2,colors=MUTE)
    f.text(.218,.055,'GK closer',ha='right',color=ORANGE,fontsize=10,weight='bold')
    f.text(.5,.055,'Half rule closer   ·   keV',color=BLUE,fontsize=10,weight='bold')
    a = f.add_axes([.697,.298,.24,.425])
    a.axis('off')
    a.set(xlim=(0,183),ylim=(-.5,5.85))
    for i,(k,lbl) in enumerate([('GK','Single transverse GK'),('Jiao','Jiao'),('Fu','Fu · average'),
                              ('diagonal3','Calibrated diagonal'),('law','Half rule'),('GK_average','Two-sided GK · extra data')]):
        y = 5-i
        val = stats['heavy'][k]['rmse']
        a.text(0,y+.27,lbl,fontsize=11,color=INK)
        a.barh(y,val,height=.32,color=BLUE if k=='law' else (ORANGE if k=='GK' else '#A9BBC7'))
        a.text(val+4,y,f'{val:.1f}',va='center',color=INK,weight='bold',fontsize=11)
    f.text(.698,.266,'RMSE in keV   /   lower is better',fontsize=10,color=MUTE)
    r = stats['heavy_comparison']['tiles5x8']['GK']
    f.text(.697,.171,f"{r['pct']:.1f}% lower RMSE",color=BLUE,weight='bold',fontsize=17)
    f.text(.698,.122,'vs. single GK on %d targets'%stats['heavy']['n'],color=INK,fontsize=11)
    f.text(.698,.081,'95%% tile interval   %.1f–%.1f%%'%tuple(r['ci95_pct']),color=MUTE,fontsize=10)
    save('chart.png')

    f = figure()
    stamp(f,'What the eight neighbors contribute',
          'A smooth symmetry term sets the background. The rule averages a global odd–even split with the local contrast.')
    title(.055,'A   |   The mass stencil')
    title(.388,'B   |   Held-out error')
    title(.7,'C   |   Nine hidden masses')
    a = f.add_axes([.075,.294,.234,.41])
    a.set(xlim=(-.5,2.5),ylim=(-.5,2.5))
    for i,j in OFF:
        j = -j
        key = 3*i+j
        v = -W[key]
        bg = INK if key==0 else (BLUE if v>0 else ORANGE)
        a.add_patch(Rectangle((1.53-j,i-.47),.94,.94,color=bg,lw=0))
        a.text(2-j,i,'?' if key==0 else f'{int(v*8):+d}/8',ha='center',va='center',fontsize=16,
               color='white',weight='bold')
    a.set_xticks([0,1,2],['N − 2','N − 1','N'])
    a.set_yticks([0,1,2],['Z','Z + 1','Z + 2'])
    a.tick_params(length=0,colors=INK,labelsize=10)
    a.spines[:].set_visible(False)
    f.text(.056,.193,'Numbers multiply neighbor mass excesses.',color=INK,fontsize=10)
    f.text(.056,.148,'Add the smooth background and the',color=MUTE,fontsize=10)
    f.text(.056,.111,'signed 1,500 / √A term in keV.',color=MUTE,fontsize=10)
    a = f.add_axes([.399,.294,.226,.41])
    pretty(a)
    a.grid(axis='y',color=LINE)
    codes = ['global','law','local','GK']
    yy = [stats['heavy'][k]['rmse'] for k in codes]
    a.bar(np.arange(4),yy,color=['#849AAA',BLUE,'#849AAA',ORANGE],width=.66)
    for i,q in enumerate(yy):
        a.text(i,q+4,f'{q:.1f}',ha='center',color=INK,weight='bold',fontsize=10)
    a.set_xticks(range(4),['Global','Half','Local','GK'])
    a.set_ylim(0,max(yy)*1.22)
    a.set_ylabel('RMSE   /   keV',color=MUTE)
    f.text(.388,.193,'Global and local isolate the two estimates',color=INK,fontsize=10)
    f.text(.388,.148,'of the same parity term. Both use the',color=MUTE,fontsize=10)
    f.text(.388,.111,'same smooth background.',color=MUTE,fontsize=10)
    a = f.add_axes([.725,.294,.218,.41])
    pretty(a)
    a.grid(axis='y',color=LINE)
    for k,label,c,marker in [('GK','GK',ORANGE,'s'),('diagonal3','Diag.',TEAL,'^'),('law','Half',BLUE,'o')]:
        yy = [stats['islands']['depth'][str(i)][k]['rmse'] for i in range(1,6)]
        a.plot(range(1,6),yy,marker=marker,color=c,lw=2,ms=5,label=label)
    a.set_xticks(range(1,6))
    a.set_ylim(0,a.get_ylim()[1]*1.17)
    a.set_ylabel('RMSE   /   keV',color=MUTE)
    a.legend(loc='upper left',frameon=False,fontsize=9,ncol=3,columnspacing=.8,handlelength=1.1)
    a.set_xlabel('Diagonal depth into the island',color=MUTE)
    f.text(.7,.193,f"{stats['islands']['patches']:,} overlapping 3 × 3 masks.",color=INK,fontsize=10)
    f.text(.7,.148,'Only the outer 16 masses are given.',color=MUTE,fontsize=10)
    f.text(.7,.111,'Heavy masks · 299 keV for half and GK.',color=MUTE,fontsize=10)
    save('tests.png')

    f = figure()
    stamp(f,'When the missing masses were measured',
          'Neighbors frozen at AME2020 values   /   All newly experimental targets in AME2026 with a complete one-step forecast')
    title(.055,'A   |   Absolute prediction error in keV')
    title(.677,'B   |   RMSE on the 24 gaps')
    new = stats['temporal_2026']
    entries = pd.DataFrame(new['records']).sort_values('A').reset_index(drop=True)
    a = f.add_axes([.103,.104,.49,.615])
    pretty(a)
    a.grid(axis='x',color=LINE,lw=.8)
    rr = np.arange(len(entries))[::-1]
    a.set_yticks(rr,entries.nuclide)
    a.set_ylim(-.75,len(rr)-.25)
    a.set_xlim(-10,560)
    a.set_xticks(np.arange(0,551,100))
    a.tick_params(axis='y',length=0,labelsize=9.5)
    a.set_xlabel('Absolute deviation from the new evaluation   /   keV',color=MUTE,labelpad=7)
    a.spines['left'].set_visible(False)
    half = abs(entries.law-entries.ME_2026)
    gk = abs(entries.GK-entries.ME_2026)
    for y,l,r0 in zip(rr,half,gk):
        a.plot([l,r0],[y,y],color='#B6C4CB',lw=1.8)
    a.scatter(half,rr,s=29,color=BLUE,zorder=4,label='Half rule',edgecolor='white',lw=.5)
    a.scatter(gk,rr,s=31,marker='s',color=ORANGE,zorder=3,label='Garvey–Kelson')
    a.legend(loc='lower right',frameon=True,facecolor='white',edgecolor='white',fontsize=11)
    a = f.add_axes([.678,.38,.252,.351])
    a.axis('off')
    a.set(xlim=(0,300),ylim=(-.4,5.65))
    for j,(k,label,color) in enumerate([('GK','Single transverse GK',ORANGE),
            ('law','Half rule',BLUE),('AME_estimate','AME2020 extrapolation',MUTE),
            ('Fu','Fu · average',MUTE),('global','Global only',TEAL),
            ('Jiao','Jiao',MUTE)]):
        val = new['all'][k]['rmse']
        y = 5-j
        a.barh(y,val,height=.26,color=color)
        a.text(0,y+.23,label,fontsize=11,color=INK)
        a.text(val+6,y,f'{val:.1f}',va='center',weight='bold',color=INK,fontsize=11)
    f.text(.679,.316,'Lower is better   /   keV',color=MUTE,fontsize=10)
    f.text(.677,.232,f"{new['winner_count']} of {len(entries)}",fontsize=21,weight='bold',color=BLUE)
    f.text(.678,.181,'forecasts closer than Garvey–Kelson.',color=INK,fontsize=11)
    f.text(.678,.122,'Global only beat the half rule.',color=MUTE,fontsize=10)
    f.text(.678,.086,'Fu and Jiao include out-of-range cases.',color=MUTE,fontsize=10)
    save('transfer.png')


def movie(stats,t,err,m,labels,future):
    """Sweep the actual blend parameter over [0,1]. Render each frame
    directly from the two mass predictors and the measured target masses."""
    import imageio_ffmpeg as ff
    from PIL import Image, ImageFont, ImageDraw
    from matplotlib.font_manager import findfont,FontProperties
    from matplotlib.colors import LinearSegmentedColormap
    from functools import lru_cache
    @lru_cache(None)
    def font(n,b=False):
        return ImageFont.truetype(findfont(FontProperties(family='DejaVu Sans',
                                   weight='bold' if b else 'normal')),n)
    def label(d,x,y,s,n=20,c=INK,b=False,anchor='lt'):
        d.text((x,y),s,font=font(n,b),fill=c,anchor=anchor)
    base = Image.new('RGB',(1600,900),'white')
    d = ImageDraw.Draw(base)
    label(d,70,38,'CONJECTURE LAB     /     NUCLEAR MASSES                                        AME2020     ×     NUBASE2020',18,TEAL,True)
    label(d,67,88,'How much of the local odd–even pattern transfers?',43,INK,True)
    d.line((70,165,1525,165),fill=LINE,width=2)
    label(d,70,196,'A    /    Error saved against Garvey–Kelson',25,INK,True)
    label(d,1110,196,'B    /    Heavy holdout',25,INK,True)
    def xy(z,n):
        return 115+5*int(n),800-5*int(z)
    for x in MAGIC:
        d.line((*xy(0,x),*xy(110,x)),fill=LINE,width=1)
        if x<110:
            d.line((*xy(x,0),*xy(x,180)),fill=LINE,width=1)
    for n in range(0,181,20):
        label(d,xy(0,n)[0],817,str(n),16,MUTE,anchor='mt')
    for z in range(0,111,20):
        label(d,97,xy(z,0)[1],str(z),16,MUTE,anchor='rm')
    label(d,560,852,'Neutrons  N',19,MUTE,anchor='mt')
    label(d,65,254,'Z',18,MUTE,True)
    for k in labels:
        x,y = xy(*k)
        d.rectangle((x-2,y-2,x+2,y+2),fill='#BACDD8' if k in m else '#EDF0F3')
    for i in range(115,1016,12):
        d.line((i,462,i+5,462),fill=MUTE,width=1)
    label(d,133,429,'Z ≥ 68   /   held back',18,MUTE)
    label(d,134,284,'Closer estimate',19,MUTE,True)
    for i,(c,l) in enumerate([(BLUE,'Weighted estimate'),(ORANGE,'Garvey–Kelson')]):
        d.rectangle((136,324+i*33,152,340+i*33),fill=c)
        label(d,165,323+i*33,l,19,INK)
    label(d,1110,253,f"{stats['heavy']['n']} measured targets   ·   Z ≥ 68",20,MUTE)
    label(d,1110,320,'LOCAL WEIGHT',17,MUTE,True)
    label(d,1110,442,'Global',18,MUTE)
    label(d,1309,442,'Half',18,MUTE,anchor='mt')
    label(d,1508,442,'Local',18,MUTE,anchor='rt')
    d.line((1110,417,1508,417),fill=LINE,width=7)
    label(d,1110,518,'RMSE   /   keV',18,INK,True)
    label(d,1110,578,'Weighted estimate',21,BLUE,True)
    label(d,1110,678,'Garvey–Kelson',21,ORANGE,True)
    d.rectangle((1110,719,1110+int(2.45*stats['heavy']['GK']['rmse']),739),fill=ORANGE)
    label(d,1508,678,f"{stats['heavy']['GK']['rmse']:.1f}",21,INK,True,'rt')
    label(d,1110,798,'Each estimate uses up to eight neighbors.',17,MUTE)
    label(d,1110,830,'Reference · single transverse GK',17,MUTE)
    cmap = LinearSegmentedColormap.from_list('c',[ORANGE,'#E5EDF2',BLUE])
    video = ff.write_frames(str(ROOT/'animations'/'animation.mp4'),(1600,900),fps=20,codec='libx264',
        pix_fmt_in='rgb24',pix_fmt_out='yuv420p',macro_block_size=1,quality=None,
        output_params=['-crf','16','-threads','3','-movflags','+faststart'],ffmpeg_log_level='error')
    video.send(None)
    pixels = [xy(z,n) for z,n in zip(t.Z,t.N)]
    for i in range(200):
        w = np.interp(i,[0,12,62,85,130,145,180,199],[0,0,.5,.5,1,1,.5,.5])
        e = (1-w)*err['global']+w*err['local']
        rms = np.mean(e[t.Z>=68]**2)**.5
        gain = abs(err['GK'])-abs(e)
        img = base.copy()
        d = ImageDraw.Draw(img)
        colors = cmap((gain+160)/320,bytes=True)[:,:3].tolist()
        for (x,y),c in zip(pixels,colors):
            d.rectangle((x-2,y-2,x+2,y+2),fill=tuple(c))
        cursor = round(1110+398*w)
        d.line((1110,417,cursor,417),fill=BLUE,width=7)
        d.ellipse((cursor-10,407,cursor+10,427),fill=BLUE)
        label(d,1508,313,f'{w:.0%}',32,BLUE,True,'rt')
        label(d,1508,578,f'{rms:.1f}',21,INK,True,'rt')
        d.rectangle((1110,619,1110+int(2.45*rms),639),fill=BLUE)
        video.send(img.tobytes())
    video.close()


def interactive(stats,t,err,m,labels,future):
    import io,base64
    from PIL import Image
    rows = {}
    for k,s in labels.items():
        z,n = k
        rows[k] = [z,n,s,*(m[k] if k in m else (None,None)),None,None,None,None]
    for i,row in enumerate(t.itertuples()):
        rows[row.Z,row.N][5:8] = [float(err[k][i]) for k in ['GK','global','local']]
    # Keep the original performance layer frozen. Forecast rings use the
    # latest eight-input table, including positions absent in AME2020.
    for item in stats['forecasts_2026']:
        z,n = item['Z'],item['N']
        rows.setdefault((z,n),[z,n,item['nuclide']]+[None]*6)[8] = [item['law'],item['sigma_in']]
    for item in stats['temporal_2026']['records']:
        rows[item['Z'],item['N']].append([item['ME_2026'],item['sigma_2026'],
                                           item['law']-item['ME_2026']])
    preview = io.BytesIO()
    with Image.open(ROOT/'figures'/'chart.png') as im:
        im.thumbnail((1500,900))
        im.save(preview,'PNG')
    html = """<!DOCTYPE html>
<html lang="en"><meta charset="utf-8"><meta name="viewport" content="width=device-width,initial-scale=1">
<title>The half rule | Atomic mass explorer</title>
<style>
*{box-sizing:border-box}body{font:16px/1.46 system-ui,sans-serif;color:#132e44;background:#fff;margin:0}
main{max-width:1180px;padding:clamp(12px,3vw,40px);margin:auto}
h1{font:600 clamp(26px,4vw,44px)/1.1 system-ui;letter-spacing:-.04em;margin:.4em 0}
small,.sub{color:#476278}p{margin:.5em 0 1em}b{font-weight:650}header{color:#00796d;font-weight:750;letter-spacing:.13em;font-size:12px}
fieldset,.scores{display:flex;flex-wrap:wrap;gap:18px;padding:16px 0;border:0;border-block:1px solid #d8e2ea;margin:18px 0 6px;align-items:center}
label{font-weight:600;font-size:14px}select,input,button{font:inherit;accent-color:#1764a1;max-width:100%}
input[type=range]{width:165px;display:block}input[type=search]{width:115px}select,button,input[type=search]{display:block;background:white;border:1px solid #9bb2bf;border-radius:6px;padding:6px;color:#132e44}
button{cursor:pointer;font-weight:650;background:#eff6fb;margin-top:16px}.scores{background:#f3f8fb;padding:10px 16px;justify-content:space-between;gap:8px;margin:0}
#wrap{position:relative}canvas,img{width:100%;height:auto;display:block}canvas{cursor:crosshair}#tip{position:absolute;display:none;background:#132e44;color:white;pointer-events:none;font-size:14px;padding:10px;border-radius:6px;max-width:235px}
#detail{border-left:4px solid #00796d;padding:8px 14px;background:#f3f8fb;min-height:54px}#key{padding:6px 0;font-size:14px;color:#476278}
@media(prefers-reduced-motion:reduce){*{animation:none!important;transition:none!important}}
@media(max-width:540px){fieldset{gap:10px}.scores{font-size:14px}#wrap{overflow:auto}canvas{min-width:630px}}
</style>
<main><header>CONJECTURE LAB &nbsp; / &nbsp; EXPERIMENTAL NUCLEAR MASSES</header>
<h1>How much local information helps?</h1>
<p class="sub">Slide between the global parity estimate and the nearby odd–even contrast. Halfway is the conjecture. The reference is one transverse Garvey–Kelson prediction.</p>
<div id="fallback"><img alt="Static nuclear chart and held-out RMSE comparison" src="data:image/png;base64,@PNG@"><p>@STATIC@</p></div>
<section hidden id="app"><fieldset aria-label="Explore nuclei">
<label>Local weight &nbsp; <output id="weight">50%</output><input id="w" type="range" min="0" max="100" step="1" value="50"></label>
<label>Region<select id="region"><option value="all">All eligible</option><option value="heavy" selected>Held out · Z ≥ 68</option><option value="light">Development · Z ≤ 65</option></select></label>
<label>Protons / neutrons<select id="par"><option value="-1">All parities</option><option value="0">Even / even</option><option value="1">Even / odd</option><option value="2">Odd / even</option><option value="3">Odd / odd</option></select></label>
<label>Find a nucleus<input type="search" id="find" placeholder="252Bk" list="names" autocomplete="off"></label><datalist id="names"></datalist>
<button id="reset" type="button">Reset</button></fieldset>
<div class="scores" id="score" aria-live="polite"></div>
<div id="key"><b style="color:#1764a1">■ Blend closer</b> &nbsp; <b style="color:#c65a14">■ GK closer</b> &nbsp; Saturation at ±160 keV &nbsp; ○ AME2026 forecast &nbsp; ▪ Gray context</div>
<div id="wrap"><canvas width="2200" height="1380" id="plot" aria-label="Nuclear chart. Search by mass number and element for a text result."></canvas><div id="tip"></div></div>
<div id="detail" aria-live="polite"></div>
<p><small>Hover or tap a cell, or search by isotope. Scores use AME2020 measurements. The 64 circles use AME2026 inputs and the fixed 50% rule. Input uncertainty excludes model error. Search 136Sn for a measured example.</small></p>
</section></main>
<script>
'use strict';
const rows=@ROWS@, byId=id=>document.getElementById(id), ctx=byId('plot').getContext('2d');
const w=byId('w'), region=byId('region'),par=byId('par'), find=byId('find'), tip=byId('tip');
const X=n=>68+n*5.4,Y=z=>632-z*5.0,lookup=new Map(rows.map(r=>[r[0]*1000+r[1],r]));
let selected=rows.find(r=>r[2]==='252Bk');
const use=r=>r[5]!==null&&(region.value==='all'||(region.value==='heavy'?r[0]>=68:r[0]<=65))&&(par.value==='-1'||2*(r[0]%2)+r[1]%2===Number(par.value));
const blend=r=>r[6]*(1-w.value/100)+r[7]*w.value/100;
function summary(r){
 const [z,n,name,m,sd,g,a,b,f,updated]=r;
 const fmt=v=>v.toLocaleString('en-US',{minimumFractionDigits:2,maximumFractionDigits:2});
 let s=name+' · Z '+z+' · N '+n;
 if(f)s+=' · AME2026 inputs · forecast '+fmt(f[0])+' keV · input σ '+fmt(f[1])+' keV';
 else if(updated)s+=' · AME2026 measured '+updated[0]+' ± '+updated[1]+' keV · 2020-input forecast error '+fmt(updated[2])+' keV';
 else if(m!==null)s+=' · AME2020 mass excess '+m+' ± '+sd+' keV';
 else s+=' · no eligible mass';
 if(g!==null)s+=' · signed error (keV)   GK '+g.toFixed(1)+'   blend '+blend(r).toFixed(1)+(use(r)?'':' · outside selection');
 return s;
}
function draw(){
 let tot=0,sg=0,sb=0;
 ctx.setTransform(2,0,0,2,0,0);ctx.clearRect(0,0,1100,690);
 ctx.strokeStyle='#dbe5ec';ctx.lineWidth=1;ctx.font='15px system-ui';ctx.fillStyle='#476278';
 for(const a of [8,20,28,50,82,126]){ctx.beginPath();ctx.moveTo(X(a),Y(0));ctx.lineTo(X(a),Y(120));if(a<120){ctx.moveTo(X(0),Y(a));ctx.lineTo(X(183),Y(a))}ctx.stroke()}
 for(let a=0;a<=180;a+=20){ctx.fillText(a,X(a)-7,654);if(a<=120)ctx.fillText(a,26,Y(a)+4)}
 ctx.fillText('Protons   Z',70,20);ctx.fillText('Neutrons   N',525,683);
 for(const r of rows){
  const [z,n,name,m,sd,g]=r;
  let color=m===null?'#e5ebef':'#b7c9d5';
  if(use(r)){const e=blend(r),v=Math.abs(g)-Math.abs(e),u=Math.min(1,Math.abs(v)/160);
    const c=v>=0?[23,100,161]:[206,100,25];
    color='rgb('+c.map(k=>Math.round(238*(1-u)+k*u)).join(',')+')';sg+=g*g;sb+=e*e;tot++}
  ctx.fillStyle=color;ctx.fillRect(X(n)-2.55,Y(z)-2.38,5.1,4.76);
  if(r[8]){ctx.strokeStyle='#132e44';ctx.beginPath();ctx.arc(X(n),Y(z),3.6,0,Math.PI*2);ctx.stroke()}
 }
 if(selected){ctx.lineWidth=2;ctx.strokeStyle='#00796d';ctx.beginPath();ctx.arc(X(selected[1]),Y(selected[0]),8,0,Math.PI*2);ctx.stroke();byId('detail').textContent=summary(selected)}
 byId('score').textContent=tot+' targets     ·     RMSE in keV     ·     Blend '+Math.sqrt(sb/tot).toFixed(2)+'     ·     GK '+Math.sqrt(sg/tot).toFixed(2)+'     ·     Reduction '+(100*(1-Math.sqrt(sb/sg))).toFixed(1)+'%';
 byId('weight').textContent=w.value+'%';
}
function locate(e){
 let b=e.target.getBoundingClientRect(),x=(e.clientX-b.left)*1100/b.width,y=(e.clientY-b.top)*690/b.height;
 return lookup.get(Math.round((632-y)/5)*1000+Math.round((x-68)/5.4));
}
byId('plot').onpointermove=e=>{const r=locate(e);tip.style.display=r?'block':'none';if(r){tip.textContent=summary(r);tip.style.left=Math.max(0,Math.min(e.offsetX+12,e.target.clientWidth-240))+'px';tip.style.top=Math.max(0,e.offsetY-118)+'px'}};
byId('plot').onpointerleave=()=>tip.style.display='none';
byId('plot').onclick=e=>{const r=locate(e);if(r){selected=r;draw()}};
for(const q of [w,region,par])q.oninput=draw;
for(const r of rows){const o=document.createElement('option');o.value=r[2];byId('names').appendChild(o)}
find.oninput=()=>{const r=rows.find(r=>r[2].toLowerCase()===find.value.toLowerCase().trim());if(r){selected=r;draw()}else byId('detail').textContent='Type the mass number first, then the element symbol.'};
byId('reset').onclick=()=>{w.value=50;region.value='heavy';par.value='-1';find.value='';selected=rows.find(r=>r[2]==='252Bk');draw()};
draw();byId('fallback').hidden=true;byId('app').hidden=false;
</script></html>"""
    html = html.replace('@PNG@',base64.b64encode(preview.getvalue()).decode()).replace(
        '@ROWS@',json.dumps(list(rows.values()),separators=(',',':'),allow_nan=False)).replace(
        '@STATIC@','Heavy test RMSE was %.2f keV for the half rule and %.2f keV for GK.'%
        (stats['heavy']['law']['rmse'],stats['heavy']['GK']['rmse']))
    (ROOT/'animations'/'interactive.html').write_text(html,encoding='utf-8')


def main():
    s,t,e,m,labels,future = calculate()
    draw(s,t,e,m,labels,future)
    movie(s,t,e,m,labels,future)
    interactive(s,t,e,m,labels,future)
    s['media'] = dict(fps=20,frames=200,duration_s=10,figure_dpi=300,
                      explorer_forecast_edition=2026,default='252Bk',score_edition=2020)
    s['seconds_total'] = time.perf_counter()-START
    dump('metrics.json',s)
    print('Finished',ROOT,s['seconds_total'])


if __name__=='__main__':
    main()

