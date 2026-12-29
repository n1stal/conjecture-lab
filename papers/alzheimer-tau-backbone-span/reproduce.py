#!/usr/bin/env python3
"""Measure two backbone centroids in public tau structures. Python 3.11+.
Default Colab output: /content/conjecture_lab_science/lane2_alzheimers/result.
Set TAU_ROOT to choose a workspace. No notebook state or private input required.
"""
from pathlib import Path
import concurrent.futures as futures
import hashlib, io, gzip, json, os, re, sys, time, itertools, platform, struct
from importlib.metadata import version
import requests
import numpy as np
from scipy import stats, ndimage, optimize
from Bio.PDB.MMCIF2Dict import MMCIF2Dict
from Bio.SeqUtils import seq1

START = time.perf_counter()
DATE = "2026-12-20"
ROOT = Path(os.environ.get("TAU_ROOT", "/content/conjecture_lab_science/lane2_alzheimers"
                            if Path("/content").is_dir() else "./tau_run")).resolve()
OUT = ROOT / "result"
for directory in [ROOT, OUT, OUT/"figures", OUT/"animations", OUT/"data"]:
    directory.mkdir(exist_ok=True, parents=True)

# Frozen RCSB search results. Repeat the query in data_manifest.json for an update.
TAU = """
10IJ 10IK 10LN 10MR 10MS 10NO 10NP 10NQ 10NR 10NT 11LU 11LV 11LW 22JY 28LJ 28LO 28LP 28LQ 33WM
33WP 34RF 37VX 37VY 5O3L 5O3O 5O3T 6CVJ 6CVN 6GX5 6HRE 6HRF 6NWP 6NWQ 6QJH 6QJM 6QJP 6QJQ 6TJO
6TJX 6VH7 6VHA 6VHL 6VI3 7MKF 7MKG 7MKH 7NRQ 7NRS 7NRT 7NRV 7NRX 7P65 7P66 7P67 7P68 7P6A 7P6B
7P6C 7P6D 7P6E 7PQC 7PQP 7QJV 7QJW 7QJX 7QJY 7QJZ 7QK1 7QK2 7QK3 7QK5 7QK6 7QKF 7QKG 7QKH 7QKI
7QKJ 7QKK 7QKL 7QKM 7QKU 7QKV 7QKW 7QKX 7QKY 7QKZ 7QL0 7QL1 7QL2 7QL3 7QL4 7R4T 7R5H 7SP1 7U0Z
7UPE 7UPF 7UPG 7YMN 7YPG 8AZU 8BGS 8BGV 8BYN 8CAQ 8CAX 8FNZ 8FUG 8OH2 8OHI 8OHP 8OI0 8ORE 8ORF
8ORG 8OT6 8OT9 8OTC 8OTG 8OTH 8OTI 8OTJ 8P34 8PPO 8Q27 8Q2J 8Q2K 8Q2L 8Q7F 8Q7L 8Q7M 8Q7P 8Q7T
8Q88 8Q8C 8Q8D 8Q8E 8Q8F 8Q8L 8Q8M 8Q8R 8Q8S 8Q8U 8Q8V 8Q8W 8Q8X 8Q8Y 8Q8Z 8Q92 8Q97 8Q98 8Q99
8Q9A 8Q9B 8Q9C 8Q9D 8Q9E 8Q9F 8Q9G 8Q9H 8Q9I 8Q9J 8Q9K 8Q9L 8Q9M 8Q9O 8QCP 8QCR 8QJJ 8R3T 8SEH
8SEI 8TTL 8TTN 8UQ7 8V1N 8WCP 8ZWL 8ZWM 8ZX6 9AXZ 9B3A 9B3C 9B4L 9B4M 9B4N 9B4O 9BBL 9BBM 9BXI
9BXO 9BXQ 9BXR 9CGX 9CGZ 9CZI 9CZL 9DA8 9DME 9EO7 9EO9 9EOE 9EOG 9EOH 9ERM 9ERN 9ERO 9FH6 9GG0
9GG1 9GG6 9H5G 9H5J 9HBB 9MC2 9MR8 9O6V 9O6W 9O6X 9O6Y 9O6Z 9O76 9O79 9O7B 9O7C 9O8E 9O8H 9OFW
9PGO 9PVA 9R2F 9R2H 9R88 9R89 9R8A 9R8D 9S2B 9SHS 9TZX 9WIT 9X6Y 9XGE 9XGF 9XGG 9XGH 9XGI 9XGJ
9XHU 9XHV 9XHW 9XHX 9XJJ 9XKV
""".split()
DECOYS = dict(Abeta="7Q4B 7Q4M 6SHS 6W0O", synuclein="6XYO 6XYP 8A9L",
              TDP43="7PY2 8CG3 8CGG 8CGH 8QX9 8QXA 8QXB",
              globular="1TEN 1TIT 1UBQ 1SHG 1CSP 1F41 1REI 1FNF",
              solenoid="1LXA 1PCL 2PEC 1KAP")
IDS = TAU + ' '.join(DECOYS.values()).split()
# Assign from structural annotations, not clinical diagnosis. TF is a separate assembly.
GROUPS = {
 'PHF': '5O3L 5O3O 6HRE 6VHL 7MKF 7MKH 7NRQ 7NRV 7UPE 7UPF 7UPG 8AZU 8BGS 8BGV 8FUG 8OTJ 8SEH 8UQ7 9B4L 9B4M 9B4N 9B4O 9BXI 9BXQ 9CZI 9EO7 9EOG 9FH6 9PGO 9R8A 34RF',
 'SF': '5O3T 6HRF 6VI3 7MKG 7NRS 7NRT 7NRX 8SEI 9BXO 9BXR 9CZL 9EO9 9R8D',
 'TF': '9EOE',
 'Pick': '6GX5 8P34 28LJ 28LO 28LP 28LQ',
 'CTE': '6NWP 6NWQ 8BYN 8CAQ 8CAX 8OT6 8OT9 8OTC 8OTG 8OTH 8OTI 9ERM 9ERN 9ERO 9R88 9R89 37VX 37VY',
 'VT': '10LN 10MR 10MS 10NO 10NP 10NQ 10NR 10NT',
 'CBD': '6TJO 6TJX 6VH7 6VHA', 'PSP': '7P65 7U0Z', 'GGT': '7P66 7P67 7P68',
 'LNT': '7P6A 7P6B 7P6C', 'AGD': '7P6D 7P6E',
 'P301': '9GG0 9GG1 9GG6', 'S305I': '10IJ 10IK'}
LABEL = {p:g for g,ps in GROUPS.items() for p in ps.split()}
TRIALS = [
 # pair key, PHF, SF, publication/deposition block
 ('AD 2017','5O3L','5O3T','Fitzpatrick'), ('AD 2018','6HRE','6HRF','Falcon'),
 ('AD 2020','6VHL','6VI3','Arakhamia'), ('PrP-CAA','7MKF','7MKG','Hallinan'),
 ('PART','7NRQ','7NRS','Shi'), ('APN-1607','7NRV','7NRX','Shi'),
 ('Down syndrome I','8SEH','8SEI','Fernandez'), ('Down syndrome II','9BXI','9BXO','Ghosh'),
 ('Down syndrome III','9BXQ','9BXR','Ghosh'), ('Inherited AD','9CZI','9CZL','Hoq'),
 ('V337M','9EO7','9EO9','Qi'), ('Football series','9R8A','9R8D','9R8')]
C0 = "5O3L 5O3O 5O3T 6HRE 6HRF 6VHL 6VI3 7MKF 7MKG 7MKH 7NRQ 7NRS 7NRT 7NRV 7NRX".split()
C1 = "6GX5 6NWP 6NWQ 6TJO 6TJX 6VH7 6VHA 7P65 7P66 7P67 7P68 7P6A 7P6B 7P6C 7P6D".split()
Q = {'query':{'type':'group','logical_operator':'and','nodes':[
    {'type':'terminal','service':'text','parameters':{'attribute':a,'operator':'exact_match','value':v}}
    for a,v in [('rcsb_polymer_entity_container_identifiers.reference_sequence_identifiers.database_accession','P10636'),
                ('exptl.method','ELECTRON MICROSCOPY')]]},'return_type':'entry','request_options':{'return_all_hits':True}}
sha = lambda z: hashlib.sha256(z).hexdigest()
def as_json(x):
    if isinstance(x, np.ndarray): return x.tolist()
    if isinstance(x, np.generic): return x.item()
    raise TypeError(str(type(x)))

def save(path, obj):
    path.write_text(json.dumps(obj, indent=2, sort_keys=True, ensure_ascii=False,
                               default=as_json, allow_nan=False)+'\n', encoding='utf-8')

def fetch(name, url):
    dest=ROOT/name
    if not dest.is_file():
        for n in range(4):
            try:
                r = requests.get(url, timeout=(16,100))
                r.raise_for_status()
                if name.endswith('.gz') and not r.content.startswith(b'\x1f\x8b'):
                    raise ValueError('Expected gzip')
                dest.write_bytes(r.content)
                break
            except (ValueError, requests.RequestException):
                if n==3: raise
                time.sleep(2**n)
    return dest

def cif(p):
    return fetch(p+'.cif.gz','https://files.rcsb.org/download/'+p+'.cif.gz')

def extract(p):
    """First coordinate model. Read named mmCIF columns. Preserve author numbering."""
    data=cif(p).read_bytes()
    raw=gzip.decompress(data)
    content=raw.decode()
    prefix, atom=content.split('\n_atom_site.group_PDB',1)
    loop, tail=atom.split('\n#',1)
    d=MMCIF2Dict(io.StringIO(prefix.rsplit('loop_',1)[0]+'\n#\n'+tail))
    def first(tag):
        return ' '.join(d.get('_'+tag,['?'])[0].split())
    assert first('entry.id').upper()==p
    cols=['group_PDB']+re.findall(r'^_atom_site\.(\S+)',loop,re.M)
    a,b,c,s,x,y,z,m=[cols.index(i) for i in ['label_atom_id','auth_asym_id','auth_comp_id','auth_seq_id',
                                                'Cartn_x','Cartn_y','Cartn_z','pdbx_PDB_model_num']]
    chains={}
    for line in loop.splitlines():
        if not line.startswith(('ATOM ','HETATM ')) or ' CA ' not in line: continue
        w=line.split()
        if w[a]!='CA' or w[m]!='1' or w[c]=='CA': continue
        chains.setdefault(w[b],{}).setdefault(int(w[s]),[seq1(w[c]),*map(float,w[x:z+1])])
    meta=dict(accession=p, url='https://files.rcsb.org/download/'+p+'.cif.gz', sha256=sha(data),
              decompressed_sha256=sha(raw), byte_count=len(data), chains_with_CA=len(chains),
              ca_count=sum(map(len,chains.values())), title=first('struct.title'),
              released=first('pdbx_audit_revision_history.revision_date'), method=first('exptl.method'),
              resolution=first('em_3d_reconstruction.resolution'), emdb=sorted(set(re.findall(r'EMD-\d+',content))))
    if p in MAPS:
        meta['helix']=dict(rise_A=float(first('em_helical_entity.axial_rise_per_subunit')),
                           twist_deg=float(first('em_helical_entity.angular_rotation_per_subunit')))
        meta['deposition_authors']=d.get('_audit_author.name',[])
        meta['journal']=first('citation.journal_abbrev')
        meta['article_doi']=first('citation.pdbx_database_id_DOI')
    return meta, chains

KEY=[347,348,349,368,369,370]
def coords(c,ids):
    return np.asarray([c[i][1:] for i in ids],float)
def endpoints(x):
    return x.reshape(2,3,3).mean(axis=1)
def span(x):
    a,b=endpoints(x)
    return float(np.linalg.norm(b-a))
def eligible(c):
    return ''.join(c.get(i,['?'])[0] for i in KEY)=='KDRNKK'
def med(x):
    return float(np.median(x))
def summary(x):
    return dict(n=len(x),minimum=min(x),median=med(x),maximum=max(x),mean=np.mean(x))
def index():
    with futures.ThreadPoolExecutor(6) as pool:
        list(pool.map(cif,IDS))
    return {p:extract(p) for p in IDS}

# EMDB primary maps, not half-maps. 6VI3 points to the same SF map as 6HRF.
MAPS = dict(zip([v for _,a,b,g in TRIALS for v in [a,b]],
                 '3741 3743 0259 0260 21207 0260 23871 23890 12549 12550 12551 12552 40411 40413 45005 45007 45008 45009 46417 46420 19846 19849 53809 53810'.split()))
def mapname(no):
    return 'emd_'+no+'.map.gz'
def mapurl(no):
    return 'https://files.wwpdb.org/pub/emdb/structures/EMD-'+no+'/map/'+mapname(no)
def pullmap(no):
    return fetch(mapname(no),mapurl(no))

def readmap(no):
    path=pullmap(no)
    with gzip.open(path,'rb') as f:
        h=f.read(1024)
        ii=np.frombuffer(h,'<i4')
        ff=np.frombuffer(h,'<f4')
        assert ii[3]==2 and set(ii[16:19])=={1,2,3}
        order=np.argsort(ii[16:19])
        pix=ff[10:13]/ii[7:10]
        origin=ff[49:52] if any(ff[49:52]) else ii[4:7][order]*pix
        f.read(int(ii[23]))
        vol=np.frombuffer(f.read(),'<f4').reshape(tuple(ii[:3][::-1])).T.transpose(tuple(order))
    return vol,origin,pix

def kabsch(x,y):
    u,_,vt=np.linalg.svd((x-x.mean(0)).T@(y-y.mean(0)))
    r=u@np.diag([1,1,np.linalg.det(u@vt)])@vt
    return r,y.mean(0)-x.mean(0)@r

def normalized(a):
    b=a.astype(float)-a.mean(dtype=float)
    return b/max(np.linalg.norm(b),1e-14)

def sample(m, pts):
    field,zero,step=m
    return ndimage.map_coordinates(field, ((pts-zero)/step).T, order=1, mode='constant')

def central(db,p,m):
    vol,org,pix=m
    mid=org+pix*(np.asarray(vol.shape)-1)/2
    return min([(k,c) for k,c in db[p][1].items() if eligible(c)],
               key=lambda kc:np.linalg.norm(coords(kc[1],range(306,379)).mean(0)-mid))

def patch_delta(db,a,b,ma,mb,radius):
    """Predict two landmark locations by matching local density, ignoring the
    target coordinates in and around each landmark during registration."""
    ka,ca=central(db,a,ma)
    kb,cb=central(db,b,mb)
    keep=[i for i in range(306,379) if min(abs(i-j) for j in [348,369])>4]
    r,t=kabsch(coords(ca,keep),coords(cb,keep))
    pts=endpoints(coords(ca,KEY))
    grid=np.mgrid[-radius:radius+1,-radius:radius+1,-radius:radius+1].reshape(3,-1).T
    grid=grid[np.linalg.norm(grid,axis=1)<=radius]
    pred=[];cc=[]
    # Exhaustive coarse translations and local subvoxel refinement. Both signs allowed.
    trans=np.mgrid[-4:5,-4:5,-4:5].reshape(3,-1).T
    trans=trans[np.linalg.norm(trans,axis=1)<=4]
    for pt in pts:
        ref=normalized(sample(ma,pt+grid))
        patch=(pt+grid)@r+t
        def loss(v):
            return -float(ref@normalized(sample(mb,patch+v)))
        v0=min(trans,key=loss)
        fit=optimize.minimize(loss,v0,method='Nelder-Mead',
                options={'initial_simplex':np.vstack([v0,v0+np.eye(3)*.3]),'xatol':.002,'fatol':1e-7})
        pred.append(pt@r+t+fit.x)
        cc.append([-loss(np.zeros(3)),-fit.fun])
    return dict(source=a,target=b,chains=[ka,kb],radius=radius,
                delta_A=float(np.linalg.norm(pred[1]-pred[0])-np.linalg.norm(pts[1]-pts[0])),
                correlations_before_after=cc,
                mean_CA_percentile=[float(np.mean(sample(m,coords(c,range(306,379)))[:,None]>
                          m[0][::9,::9,::9].ravel()[None,:][:,:30000])) for m,c in [(ma,ca),(mb,cb)]])

def density(db):
    pairs=[(a,b) for _,a,b,g in TRIALS if a!='6VHL']
    numbers=sorted({MAPS[p] for ab in pairs for p in ab})
    with futures.ThreadPoolExecutor(4) as pool:
        list(pool.map(pullmap,numbers))
    maps={n:dict(url=mapurl(n),sha256=sha(pullmap(n).read_bytes()),bytes=pullmap(n).stat().st_size,
                 entries=[p for ab in pairs for p in ab if MAPS[p]==n]) for n in numbers}
    for ab in pairs:
        for p in ab: assert 'EMD-'+MAPS[p] in db[p][0]['emdb']
    res=[]
    for a,b in pairs:
        ma,mb=readmap(MAPS[a]),readmap(MAPS[b])
        both=[]
        for radius in [6,5,7]:
            f=patch_delta(db,a,b,ma,mb,radius)
            rev=patch_delta(db,b,a,mb,ma,radius)
            both.append(dict(radius=radius,forward=f,reverse=rev,delta_A=(f['delta_A']-rev['delta_A'])/2))
        res.append(dict(PHF=a,SF=b,analysis=both))
        del ma,mb
    save(OUT/'data'/'registration.json',res)
    return maps,res

def decoys(db):
    """Slide the identical 24-position stencil over the first eligible chain."""
    result={}
    for group,ps in DECOYS.items():
        out={}
        for p in ps.split():
            ds=[]
            for k,c in db[p][1].items():
                for i in c:
                    if all(j in c for j in range(i,i+24)):
                        x=coords(c,range(i,i+24))
                        if np.all(np.linalg.norm(np.diff(x,axis=0),axis=1)<4.5):
                            ds.append(span(x[[0,1,2,21,22,23]]))
                if ds: break
            out[p]=dict(chain=k,n=len(ds),distances=ds)
        all_d=np.array([d for r in out.values() for d in r['distances']])
        result[group]=dict(entries=out,windows=len(all_d),below34=int(sum(all_d<34)),
                           in_observed_band=int(sum((all_d>=27)&(all_d<=33))),
                           median=med(all_d))
    return result

def ligand_audit(db):
    """Closest ligand heavy atom to each triplet C-alpha centroid, any copy."""
    out={}
    for p,code in [('8FUG','Y9H'),('8UQ7','X6R'),('8BYN','S9C')]:
        s=gzip.decompress(cif(p).read_bytes()).decode()
        cols=re.findall(r'^_atom_site\.(\S+)',s,re.M)
        ii=[cols.index(k) for k in ['label_comp_id','type_symbol','Cartn_x','Cartn_y','Cartn_z']]
        lig=np.array([[float(w[i]) for i in ii[2:]] for w in (l.split() for l in s.splitlines()
                       if l.startswith('HETATM ')) if w[ii[0]]==code and w[ii[1]] not in ['H','D']])
        pts=np.array([endpoints(coords(c,KEY)) for c in db[p][1].values() if eligible(c)])
        out[p]=dict(compound=code,heavy_atoms=len(lig),
                    closest_to_centroids_A=np.linalg.norm(pts[:,:,None]-lig,axis=-1).min(axis=(0,2)))
    return out


# Sensitivity grouping based on the deposited author teams and related papers.
# It is a proxy for pipeline dependence, not a count of independent donors.
LABS = {
    'LMB Cambridge': ['Fitzpatrick', 'Falcon', 'Shi', 'Qi', '9R8'],
    'Indiana': ['Hallinan', 'Fernandez', 'Hoq'],
    'UCSF / Gladstone': ['Ghosh'],
}

def sign_test(values):
    """Two-sided exact test on the magnitude of the mean, flipping whole units."""
    x=np.asarray(values, dtype=float)
    signs=np.asarray(list(itertools.product([-1.,1.],repeat=len(x))))
    mu=x.mean()
    null=np.abs((signs@x)/len(x))
    hits=int(np.count_nonzero(null>=abs(mu)-1e-10))
    return dict(n=len(x),mean_A=mu,assignments=len(null),hits=hits,p=hits/len(null))

def dependencies(metrics):
    tests=metrics['tests']
    groups=tests['groups']
    ids=[g for members in LABS.values() for g in members]
    assert sorted(ids)==sorted(groups)
    means={lab:np.mean([groups[g] for g in members]) for lab,members in LABS.items()}
    lab=sign_test(list(means.values()))
    drop=sign_test([x for g,x in groups.items() if g!='9R8'])
    tests.update(lab_groups=LABS,lab_means_A=means,lab_exact=lab,drop_9R8=drop)
    compact=dict(n_labs=lab['n'],lab_level_mean_A=lab['mean_A'],lab_level_p=lab['p'],
                 drop_9R8_mean_A=drop['mean_A'],drop_9R8_p=drop['p'])
    tests.update(compact)
    metrics.update(compact)

def localization(db,rows,metrics):
    """Single-Cα contrasts are separate from the original triplet-centroid search.
    Each cell of the distance matrix is the median over eligible chains.
    """
    def distance_matrix(p):
        x=np.stack([coords(c,range(306,379)) for c in db[p][1].values() if eligible(c)])
        return np.median(np.linalg.norm(x[:,:,None,:]-x[:,None,:,:],axis=-1),axis=0)
    worst={}
    spreads={}
    tail={}
    interface={}
    half=[]
    for pair in metrics['pairs']:
        if not pair['included']:
            continue
        a,b=pair['PHF'],pair['SF']
        for p in [a,b]:
            vals=list(rows[p]['chain_D_A'].values())
            spreads[p]=dict(chains=len(vals),lo_A=min(vals),hi_A=max(vals),
                            spread_A=max(vals)-min(vals) if len(vals)>1 else None)
        w=spreads[b]['lo_A']-spreads[a]['hi_A']
        pair['chain_worst_pair_delta_A']=w
        worst[a]=w
        changes=distance_matrix(b)-distance_matrix(a)
        # All 45 distinct pairs within the ten-residue reference segment.
        tail[a]=np.abs(changes[63:,63:][np.triu_indices(10,1)]).mean()
        interface[a]={str(i):changes[348-306,i-306] for i in [312,313,314,315,316,317,369]}
        # Use the depositor's helical parameters, not chain counts, to identify
        # approximate half-rung screw operations in the reconstruction metadata.
        for p in [a,b]:
            par=db[p][0]['helix']
            if 2.0 < par['rise_A'] < 2.7 and 170 < abs(par['twist_deg']) < 190:
                half.append(p)
    phfs=list(worst)
    assert set(half)<=set(phfs)
    worst_id=min(worst,key=worst.get)
    metrics.update(chain_worst_pair_delta_A=worst[worst_id],
                   chain_worst_pair_delta=worst[worst_id],
                   chain_worst_margin_A=worst[worst_id]-2.5)
    metrics['controls'].update(
        chain_worst_by_PHF_A=worst,chain_worst_PHF=worst_id,
        chain_worst_pair_delta_A=worst[worst_id],chain_spreads=spreads,
        example_PHF_spreads_A=summary([spreads[p]['spread_A'] for p in '5O3L 6HRE 8SEH'.split()]),
        example_SF_spreads_A=summary([spreads[p]['spread_A'] for p in '7NRS 7NRX 9CZL 9BXO 8SEI 9R8D 9EO9'.split()]),
        half_rise_PHF=half,full_rise_PHF=[p for p in phfs if p not in half],
        full_rise_SF=[pair['SF'] for pair in metrics['pairs'] if pair['included']],
        mean_abs_internal_369_378_A=tail,tail_all_A=summary(list(tail.values())),
        tail_first_two_A=summary([tail[p] for p in ['5O3L','6HRE']]),
        CA348_to_residue_delta_A=interface,
        CA348_313_delta_A={p:v['313'] for p,v in interface.items()})

def density_sensitivity(recs):
    """Local CC improvement measures a better fit, not travel in angstroms."""
    output=[]
    for radius in (5,6,7):
        patches=[next(t for t in r['analysis'] if t['radius']==radius) for r in recs]
        cc=np.array([t['forward']['correlations_before_after'] for t in patches])
        ds=[t['delta_A'] for t in patches]
        qi=next(i for i,r in enumerate(recs) if r['PHF']=='9EO7')
        output.append(dict(radius_A=radius,positive=sum(x>0 for x in ds),**summary(ds),
            min_pair_PHF=recs[int(np.argmin(ds))]['PHF'],
            forward_mean_CC_gain_348=np.mean(cc[:,0,1]-cc[:,0,0]),
            forward_mean_CC_gain_369=np.mean(cc[:,1,1]-cc[:,1,0]),
            V337M_CC348_before=cc[qi,0,0],V337M_CC348_after=cc[qi,0,1],
            V337M_delta_A=ds[qi]))
    return output

def analysis(db):
    # Reconstruct the discovery search, including all chains and both signs.
    I,J=np.triu_indices(71,10)
    def family(c):
        x=coords(c,range(306,379))
        y=(x[:-2]+x[1:-1]+x[2:])/3
        return np.linalg.norm(y[I]-y[J],axis=-1)
    F={p:np.stack([family(c) for c in db[p][1].values() if eligible(c)])
       for p in sorted(set(C0+C1+[q for _,a,b,g in TRIALS for q in [a,b]]))}
    A,B=[np.concatenate([F[p] for p in ps]) for ps in (C0,C1)]
    margin=np.maximum(B.min(0)-A.max(0),A.min(0)-B.max(0))
    k=np.argmax(margin)
    assert (I[k]+307,J[k]+307)==(348,369)
    old=(A[:,k].max()+B[:,k].min())/2
    screen=dict(centers=[348,369],candidates=len(I),margin=margin[k],cutoff=old,AD=C0,others=C1,
                AD_max_chain=A[:,k].max(),other_min_chain=B[:,k].min(),positive_margin_count=sum(margin>0))
    rows={}; records={}
    for p in TAU:
        m,chains=db[p]
        cs={ch:c for ch,c in chains.items() if eligible(c)}
        v={ch:span(coords(c,KEY)) for ch,c in cs.items()}
        row=dict(label=LABEL.get(p,'context'),title=m['title'],released=m['released'],resolution=m['resolution'],
                 chain_D_A=v,n=len(v),D_A=med(list(v.values())) if v else None)
        if v:
            records[p]={ch:coords(c,KEY) for ch,c in cs.items()}
            row['central_CA_A']=med([np.linalg.norm(xx[1]-xx[4]) for xx in records[p].values()])
        rows[p]=row
    save(OUT/'data'/'entries.json',rows)
    save(OUT/'data'/'landmarks.json',records)
    D={p:r['D_A'] for p,r in rows.items() if r['n']}
    ex=sorted(set(LABEL)&set(D))
    ph=[p for p in ex if LABEL[p]=='PHF']
    sf=[p for p in ex if LABEL[p]=='SF']
    other=[p for p in ex if LABEL[p] not in ['PHF','SF','TF']]
    screen['errors']=[p for p in other if D[p]<old]+[p for p in ph+sf if D[p]>=old]
    cutoff=(max(D[p] for p in ph if p in C0)+min(D[p] for p in sf if p in C0))/2
    def perf(ids,score=D,bound=cutoff):
        pos=[p for p in ids if LABEL[p]=='SF']
        neg=[p for p in ids if LABEL[p]=='PHF']
        errors=[p for p in pos+neg if (score[p]>=bound)!=(p in pos)]
        return dict(PHF=summary([score[p] for p in neg]),SF=summary([score[p] for p in pos]),
                    n=len(pos+neg),correct=len(pos+neg)-len(errors),errors=errors,
                    gap=min(score[p] for p in pos)-max(score[p] for p in neg),
                    AUROC=np.mean([float(score[a]>score[b])+.5*float(score[a]==score[b]) for a in pos for b in neg]))
    test=[p for p in ph+sf if p not in C0]
    lo=max(min(float(rows[p]['resolution']) for p in group) for group in [ph,sf])
    hi=min(max(float(rows[p]['resolution']) for p in group) for group in [ph,sf])
    same_res=[p for p in ph+sf if lo<=float(rows[p]['resolution'])<=hi]
    blocks={}; paired=[]
    for name,a,b,g in TRIALS:
        delta=D[b]-D[a]
        pair=dict(name=name,PHF=a,SF=b,group=g,PHF_A=D[a],SF_A=D[b],delta_A=delta,
                  included=a!='6VHL',resolution_delta_A=float(rows[b]['resolution'])-float(rows[a]['resolution']))
        paired.append(pair)
        if pair['included']:
            blocks.setdefault(g,[]).append(np.median(F[b],0)-np.median(F[a],0))
    mat=np.stack([np.mean(v,0) for v in blocks.values()])
    n=len(mat)
    signs=np.array(list(itertools.product([-1.,1.],repeat=n)))
    perm=np.abs(signs@mat/n)
    effect=mat.mean(0)
    pv=(perm>=np.abs(effect)[None,:]-1e-10).mean(0)
    qv=stats.false_discovery_control(pv)
    mx=perm.max(axis=1)
    x=mat[:,k]
    ci=np.percentile(np.random.default_rng(348369).choice(x,size=(50000,n)).mean(1),[2.5,97.5])
    valid=[r for r in paired if r['included']]
    later=[r for r in valid if r['PHF'] not in C0]
    null=dict(groups=dict(zip(blocks,x)),n_blocks=n,permutations=len(signs),observed_A=effect[k],
              bootstrap_CI95_A=ci,bootstrap_seed=348369,bootstrap_draws=50000,
              p_two_sided=pv[k],BH_q=qv[k],maxT_p=np.mean(mx>=abs(effect[k])-1e-10),
              leave_one_block_out_means={g:np.delete(x,i).mean() for i,g in enumerate(blocks)},
              holdout_blocks=sorted({r['group'] for r in later}),holdout_p_two_sided=2/2**len({r['group'] for r in later}),
              maxT_95=np.quantile(mx,.95),number_all_positive=(mat.min(0)>0).sum())
    save(OUT/'data'/'sign_flip.json',dict(centers=np.stack([I+307,J+307],axis=1),estimates=effect,p=pv,q=qv,
                                          block_order=list(blocks),contrasts=mat,max_null_A=mx))
    def span_by_chain(group):
        return summary([v for p in group for v in rows[p]['chain_D_A'].values()])
    controls=dict(early=perf(C0),later=perf(test),all=perf(ph+sf),overlap_resolution_A=[lo,hi],
        matched_resolution=perf(same_res),matched_resolution_pairs=summary([r['delta_A'] for r in valid if abs(r['resolution_delta_A'])<=.21]),
        later_pair_deltas=summary([r['delta_A'] for r in later]),single_CA_with_original_cut=perf(ph+sf,{p:rows[p]['central_CA_A'] for p in ph+sf}),
        chain_ranges={s:span_by_chain(ids) for s,ids in [('PHF',ph),('SF',sf),('other',other)]},
        other=summary([D[p] for p in other]),closest_other=min(other,key=D.get),
        excluded=sorted(set(LABEL)-set(ex)),triplet_missing=sorted(set(TAU)-set(D)),
        other_below34=[p for p in other if D[p]<34],
        synthetic_PHF={p:D[p] for p in '7QL4 7YMN 8Q8M 8Q8R 9BBM 9EOH 9HBB 9H5G 9H5J'.split()},
        CTE_like_in_vitro={p:D[p] for p in '7QJW 8Q9M 8Q9O 8QJJ'.split()},
        origin_uncertain={p:D[p] for p in '9XHU 9XHV 9XHW 9XHX 9XJJ 9XKV'.split()},
        PHF_beyond_cut_in_context=[p for p in D if p not in LABEL and D[p]>=cutoff and
              (' phf' in ' '+rows[p]['title'].lower() or 'paired helical' in rows[p]['title'].lower())],
        ligand=ligand_audit(db))
    # Paired test that guards against uniform coordinate scaling. Normalize each
    # chain by its median adjacent C-alpha step on the same 73-residue core.
    scaled={}
    for p in ph+sf:
        scaled[p]=med([span(coords(c,KEY))*3.8/med(np.linalg.norm(np.diff(coords(c,range(306,379)),axis=0),axis=1))
                       for c in db[p][1].values() if eligible(c)])
    controls['length_scaled']=perf(ph+sf,scaled)
    controls['scaled_min_delta']=min(scaled[r['SF']]-scaled[r['PHF']] for r in valid)
    controls['single_CA_delta']=summary([rows[r['SF']]['central_CA_A']-rows[r['PHF']]['central_CA_A'] for r in valid])
    controls['pair_delta']=summary([r['delta_A'] for r in valid])
    controls['alt_models']=dict(pronase=D['5O3T']-D['5O3O'],PART_alt=D['7NRT']-D['7NRQ'])
    dec=decoys(db)
    save(OUT/'data'/'decoys.json',dec)
    controls['decoys']={k:{s:v for s,v in r.items() if s!='entries'} for k,r in dec.items()}
    return dict(counts=dict(tau=len(TAU),tau_scorable=len(D),human_panel=len(LABEL),human_eligible=len(ex),
                            human_chains=sum(rows[p]['n'] for p in ex),decoy_PDBs=len(IDS)-len(TAU)),
                screen=screen, distance_A=D, threshold_A=cutoff,bands_post_hoc_A=[cutoff,34],pairs=paired,
                tests=null,controls=controls),rows,mx

import matplotlib as mpl
from matplotlib.figure import Figure
from matplotlib.backends.backend_agg import FigureCanvasAgg
from matplotlib.lines import Line2D
from matplotlib.ticker import MaxNLocator
from PIL import Image, ImageDraw, ImageFont
import imageio_ffmpeg as ffmpeg
import base64

INK='#122d40'; BLUE='#00718b'; RED='#b74616'; GREY='#506576'; GRID='#dbe4e8'; GOLD='#896305'
def config():
    return {'font.family':'DejaVu Sans','font.size':10,'axes.spines.top':False,
            'axes.spines.right':False,'axes.spines.left':False,'axes.edgecolor':GRID,
            'axes.labelcolor':INK,'text.color':INK,'xtick.color':GREY,'ytick.color':GREY,
            'xtick.major.size':0,'ytick.major.size':0,'axes.labelpad':9,'axes.titlepad':15}
def page(title,sub,h=6):
    fig=Figure(figsize=(11,h),dpi=125,facecolor='white')
    FigureCanvasAgg(fig)
    fig.text(.052,.947,title,fontsize=19,weight='bold',va='top')
    fig.text(.053,.947-.39/h,sub,fontsize=10.5,color=GREY,va='top')
    return fig
def title(ax,t):
    ax.set_title(t,loc='left',size=12,weight='bold',color=INK)
def finish(fig,n,note):
    fig.text(.053,.038,note,fontsize=9,color=GREY)
    fig.savefig(OUT/'figures'/n,dpi=300,facecolor='white')
    fig.clear()
def trace_data(db):
    """Put all traces in one physical frame for display, never for calculating D."""
    out={}
    ids=range(306,379)
    for _,a,b,_ in TRIALS:
        for p in [a,b]:
            cs=[(ch,coords(c,ids)) for ch,c in db[p][1].items() if eligible(c)]
            def key(x):
                return span(x[np.array(KEY)-306])
            m=med([key(x) for ch,x in cs])
            ch,x=min(cs,key=lambda z:abs(key(z[1])-m))
            if not out:
                ref=x-x.mean(0)
                _,_,vt=np.linalg.svd(ref,full_matrices=False)
                ref=ref@vt.T
                if ref[42,0]>0: ref[:,[0,2]]*=-1
                if ref[42,1]<ref[63,1]: ref[:,[1,2]]*=-1
                if np.linalg.det(vt)<0: ref[:,2]*=-1
            r,t=kabsch(x,ref)
            y=x@r+t
            out[p]=dict(chain=ch,xyz=y,centers=endpoints(y[np.array(KEY)-306]),D=key(x))
    return out

def plots(db,metrics,rows,mx,tr):
    D=metrics['distance_A']
    pairs=[r for r in metrics['pairs'] if r['included']]
    c=metrics['controls']; tests=metrics['tests']; cut=metrics['threshold_A']
    first='5O3L'; second='5O3T'
    fig=page('The KDR arc in the Alzheimer tau fold',
             'The dashed line connects the KDR arc to a reference on the same chain. Both traces span residues 306–378.',7.4)
    xy=np.vstack([tr[p]['xyz'][:,:2] for p in [first,second]])
    xy0=(xy.max(0)+xy.min(0))/2
    for i,(pid,color,lab) in enumerate([(first,BLUE,'A    Paired helical'),(second,RED,'B    Straight')]):
        ax=fig.add_axes([.053+.478*i,.477,.422,.323])
        title(ax,lab+'   ·   '+pid+' / '+tr[pid]['chain'])
        ax.axis('off');ax.set_aspect('equal',adjustable='box')
        x=tr[pid]['xyz'][:,:2]-xy0
        v=tr[pid]['centers'][:,:2]-xy0
        ax.plot(*x.T,lw=2.1,color='#698191',marker='o',ms=2.9)
        ax.plot(*v.T,ls=(0,(3,2)),color=color,lw=2.2)
        for j,q in enumerate([42,63]):
            ax.plot(*x[q-1:q+2].T,lw=5,solid_capstyle='round',color=color)
            ax.scatter(*v[j],s=70,color=color,edgecolor='white',lw=1.4,zorder=6)
        mid=v.mean(0)
        ax.text(*mid,f"{tr[pid]['D']:.2f} Å",color=color,ha='center',va='center',size=12,weight='bold',
                bbox=dict(facecolor='white',alpha=.96,boxstyle='round,pad=.27',edgecolor='none'))
        ax.set_xlim(-np.ptp(xy,axis=0)[0]/2-3,np.ptp(xy,axis=0)[0]/2+3)
        ax.set_ylim(-np.ptp(xy,axis=0)[1]/2-4,np.ptp(xy,axis=0)[1]/2+4)
    fig.text(.053,.442,'Colored segments mark K347–D348–R349 and N368–K369–K370. Dashed lines join their Cα centroids in 3D.',color=GREY,fontsize=10)
    ax=fig.add_axes([.203,.146,.745,.205])
    fig.text(.053,.37,'C    One median per human brain model',fontsize=12,weight='bold')
    ax.axvspan(cut,34,color='#fdf1e9')
    for i,(label,color) in enumerate([('Paired helical',BLUE),('Straight',RED),('Other folds',GREY)]):
        vals=sorted([D[p] for p,g in LABEL.items() if p in D and (g==['PHF','SF'][i] if i<2 else g not in ['PHF','SF','TF'])])
        for j,v in enumerate(vals):
            ax.scatter(v,2-i+(.085*((j*3)%7-3)),s=31,edgecolor='white',lw=.65,facecolor=color,alpha=.88,zorder=3)
        ax.text(24.4,2-i,f'{label}  ({len(vals)})',color=color,va='center',ha='right',size=10)
    ax.axvline(cut,lw=1.2,ls='--',color=INK);ax.axvline(34,lw=1,ls=':',color=GREY)
    ax.annotate('P301L  ·  9GG0',xy=(D['9GG0'],-.23),xytext=(38,.8),fontsize=9,arrowprops=dict(arrowstyle='-',color=GREY))
    ax.set(yticks=[],xlim=(25,64),ylim=(-.53,2.55),xlabel='Within-chain span  D  (Å)')
    ax.set_xticks([25,30,35,40,45,50,55,60]);ax.grid(axis='x',color=GRID,lw=.7)
    finish(fig,'01_backbone.png',f"Dashed line at {cut:.2f} Å separates the two assemblies here. The dotted 34 Å boundary was chosen after seeing P301L. Triple filament omitted.")
    fig=page('Straight filaments have a longer span in every comparison',
             'We removed 6VHL/6VI3 from inference because 6VI3 and 6HRF share the same map, EMD-0260.',6.8)
    ax=fig.add_axes([.214,.193,.348,.578]);bx=fig.add_axes([.64,.193,.316,.578])
    title(ax,'A    Entry medians');title(bx,'B    Change within a pair')
    ax.axvline(cut,ls='--',lw=1,color=GREY)
    bx.axvline(0,color=GREY,lw=1.2)
    for j,r in enumerate(pairs):
        y=len(pairs)-j-1
        v,w=r['PHF_A'],r['SF_A']
        ax.plot([v,w],[y,y],lw=1.8,color='#aebdc3')
        ax.scatter([v,w],[y,y],c=[BLUE,RED],s=52,edgecolor='white',lw=.65,zorder=5)
        ax.text(27.15,y,r['name'],ha='right',va='center',fontsize=9.2)
        u=r['delta_A']; m=metrics['map_check']['delta_by_PHF'][r['PHF']]
        bx.plot([u,m],[y+.12,y-.12],lw=1,color=GREY)
        bx.scatter(u,y+.12,s=37,color=INK,zorder=5)
        bx.scatter(m,y-.12,s=38,marker='D',color=GOLD,edgecolor='white',lw=.5,zorder=5)
    for a in [ax,bx]:
        a.set_ylim(-.65,len(pairs)-.3)
        a.set_yticks(range(len(pairs)),labels=['']*len(pairs));a.grid(axis='y',lw=.65,color=GRID)
        a.set_axisbelow(True)
    ax.set(xlim=(27.3,33.4),xlabel='Backbone span  D  (Å)')
    bx.set(xlim=(-.23,max(5.1,max(metrics['map_check']['delta_by_PHF'].values())+.3)),xlabel='Straight minus paired helical  (Å)')
    for pos,s,col in [(.216,'●  Paired helical',BLUE),(.393,'●  Straight',RED),(.641,'●  Model',INK),(.765,'◆  Map registration',GOLD)]:
        fig.text(pos,.101,s,color=col,weight='bold',fontsize=10)
    finish(fig,'02_pairs.png','Map registration compares local density around each landmark after alignment outside the two regions. Both measurements use the same reconstructions.')
    fig=page('Could resolution or the search explain the split?',
             'Entry-level resolution check and a sign-flip null that repeats the search across every candidate span.',5.65)
    ax=fig.add_axes([.106,.228,.358,.467]);bx=fig.add_axes([.594,.228,.353,.467])
    title(ax,'A    Overlapping resolution ranges');title(bx,'B    Largest null effect per flip')
    ax.axhline(cut,ls='--',color=GREY,lw=1)
    ax.axvspan(*c['overlap_resolution_A'],color='#edf3f4')
    for group,color,marker in [('PHF',BLUE,'o'),('SF',RED,'^')]:
        ids=[p for p in D if LABEL.get(p)==group]
        ax.scatter([float(rows[p]['resolution']) for p in ids],[D[p] for p in ids],c=color,marker=marker,
                   edgecolor='white',linewidth=.65,s=49,label=group,zorder=4)
    ax.set(xlabel='Reported resolution (Å)',ylabel='Backbone span  D  (Å)',ylim=(26.5,34))
    ax.legend(frameon=False,ncol=2,loc='upper left',borderaxespad=.15,fontsize=9)
    bx.hist(mx,bins=np.arange(0,max(4.5,max(mx)+.25),.2),color='#8da7b6',ec='white',lw=.8)
    bx.axvline(tests['observed_A'],color=RED,lw=2)
    bx.text(.97,.93,f"Observed   {tests['observed_A']:.2f} Å\nAdjusted p   {tests['maxT_p']:.4f}",transform=bx.transAxes,
            ha='right',va='top',fontsize=10.2,color=RED,bbox={'fc':'white','ec':'none','pad':2})
    bx.set(xlabel='Maximum absolute mean shift (Å)',ylabel='Sign assignments')
    bx.yaxis.set_major_locator(MaxNLocator(integer=True))
    for a in [ax,bx]: a.set_axisbelow(True);a.grid(axis='y',color=GRID,linewidth=.7)
    finish(fig,'03_controls.png',f"Shading marks common resolution support. Panel B uses {tests['permutations']} flips across {tests['n_blocks']} study groups. Grouping by {tests['n_labs']} labs gives p = {tests['lab_level_p']:.2f}.")

def movie(tr):
    from matplotlib.font_manager import findfont,FontProperties
    cache={}
    def font(n,b=False):
        if (n,b) not in cache:
            file=findfont(FontProperties(family='DejaVu Sans',weight='bold' if b else 'normal'))
            cache[n,b]=ImageFont.truetype(file,n*2)
        return cache[n,b]
    writer=ffmpeg.write_frames(str(OUT/'animations'/'animation.mp4'),(1600,900),fps=24,codec='libx264',
                               quality=8,pix_fmt_out='yuv420p',macro_block_size=1,
                               output_params=['-threads','3','-movflags','+faststart'])
    writer.send(None)
    # Display the exact chosen chains, never an interpolated fold.
    cols=['5O3L','5O3T']
    allpts=np.vstack([tr[p]['xyz'] for p in cols])
    extent=np.max(np.linalg.norm(allpts,axis=1))
    for it in range(192):
        a=2*np.pi*it/192
        u=.77*np.sin(a); v=.31*np.cos(a)
        rot=np.array([[np.cos(u),0,np.sin(u)],[0,1,0],[-np.sin(u),0,np.cos(u)]])@np.array(
              [[1,0,0],[0,np.cos(v),np.sin(v)],[0,-np.sin(v),np.cos(v)]])
        im=Image.new('RGB',(3200,1800),'#f6f9fa')
        draw=ImageDraw.Draw(im)
        def label(x,y,s,n,col=INK,b=False,anchor='mm'):
            draw.text((x*2,y*2),s,fill=col,font=font(n,b),anchor=anchor)
        label(78,62,'TAU   /   CRYO-EM                                   ALZHEIMER FOLD',21,BLUE,True,'lm')
        label(78,124,'The KDR arc in the Alzheimer tau fold',50,INK,True,'lm')
        for i,(p,color,lab) in enumerate(zip(cols,[BLUE,RED],['Paired helical','Straight'])):
            cx=432+i*736
            draw.rounded_rectangle((2*(cx-352),370,2*(cx+352),1488),radius=34,fill='white',outline=GRID,width=3)
            label(cx,235,lab,31,color,True)
            label(cx,279,f"PDB {p}   /   chain {tr[p]['chain']}",20,GREY)
            center=np.array([cx*2,953,0])
            x=tr[p]['xyz']@rot*min(606/extent,346/max(abs(allpts[:,1])))+center
            pts=tr[p]['centers']@rot*min(606/extent,346/max(abs(allpts[:,1])))+center
            for j in np.argsort(x[:-1,2]):
                highlight=j in [41,42,62,63]
                col=color if highlight else ('#839aa7' if x[j,2]<0 else '#466477')
                w=19 if highlight else 9
                draw.line([tuple(x[j,:2]),tuple(x[j+1,:2])],fill=col,width=w)
                xx,yy=x[j,:2];rr=12 if highlight else 6
                draw.ellipse((xx-rr,yy-rr,xx+rr,yy+rr),fill=col)
            for t in np.linspace(0,.96,16):
                draw.line([tuple((pts[0]+(pts[1]-pts[0])*q)[:2]) for q in (t,t+.034)],fill=color,width=8)
            for xx,yy,z in pts:
                draw.ellipse((xx-19,yy-19,xx+19,yy+19),fill=color,outline='white',width=4)
            label(cx,695,f"{tr[p]['D']:.2f} Å",42,color,True)
        label(800,800,'KDR arc (347–349) to reference (368–370)  ·  Cα centroid distance',28,INK,True)
        label(800,850,'One chain per model  ·  equal scale  ·  view rotates while the measured distances stay fixed',22,GREY)
        small=im.resize((1600,900),Image.Resampling.LANCZOS)
        writer.send(small.tobytes())
        if it in [0,42]: small.save(ROOT/f'frame{it}.png')
    writer.close()

def interactive(tr,m):
    fallback=base64.b64encode((OUT/'figures'/'02_pairs.png').read_bytes()).decode()
    data=dict(traces=tr,pairs=[p for p in m['pairs'] if p['included']],cut=m['threshold_A'],
              maps=m['map_check']['delta_by_PHF'])
    html="""<!doctype html>
<html lang="en"><head><meta charset="utf-8"><meta name="viewport" content="width=device-width,initial-scale=1">
<title>Explore the Alzheimer tau fold</title>
<style>
*{box-sizing:border-box}body{margin:0;background:#f5f8f9;font:16px/1.45 system-ui,sans-serif;color:#122d40}
main{max-width:1020px;margin:auto;padding:clamp(14px,3vw,30px)}
h1{font-size:clamp(23px,4vw,36px);line-height:1.15;margin:6px 0 12px;letter-spacing:-.035em}
.eyebrow{font-size:12px;font-weight:720;color:#00718b;letter-spacing:.14em}
p{margin:8px 0 15px;color:#496173}label{font-weight:600}select,input,button{font:inherit;accent-color:#00718b}
select,button{background:white;border:1px solid #aac0c9;color:inherit;padding:8px 10px;border-radius:6px}
.controls{display:flex;gap:12px;align-items:center;flex-wrap:wrap;margin:20px 0}
input{width:125px;vertical-align:middle}button{cursor:pointer}output{font-variant-numeric:tabular-nums}
.panels{display:grid;grid-template-columns:1fr 1fr;gap:12px}
article{background:white;border:1px solid #dbe4e8;border-radius:14px;padding:14px;text-align:center;min-width:0}
h2{margin:0;font-size:clamp(17px,2.5vw,22px)}article:first-child{color:#00718b}article:last-child{color:#b74616}
svg{display:block;width:100%;max-height:325px;margin:8px auto;overflow:visible}
small{display:block;color:#506576;font-size:13px}strong{font-size:24px;font-variant-numeric:tabular-nums}
.summary{padding:14px 0;margin:14px 0 0;border-top:1px solid #c3d3d9;line-height:1.7}
#tip{min-height:1.8em;color:#425c6a;font-size:14px}circle[data-aa]:hover{fill:#d59400;stroke:#122d40}
img{max-width:100%}summary{cursor:pointer;font-weight:600}
@media(max-width:530px){.panels{grid-template-columns:1fr}svg{max-height:207px}article{padding:10px}.controls{gap:8px}}
@media(prefers-reduced-motion:reduce){*{animation:none!important;transition:none!important}}
</style></head><body><main><div class="eyebrow">STRUCTURAL BIOLOGY &nbsp; / &nbsp; HUMAN TAU</div>
<h1>The KDR arc in the Alzheimer tau fold</h1>
<p>Choose a study and turn the two deposited chains together. The line connects a short turn at residues 347–349 to a relatively stable reference at 368–370. The distance is measured in 3D.</p>
<section id="app" hidden><div class="controls"><label for="pair">Study</label><select id="pair"></select>
<label for="angle">View</label><input id="angle" type="range" min="-85" max="85" step="1" value="0">
<output id="deg" for="angle">0°</output><button id="reset">Reset view</button></div>
<div class="panels"><article id="ph"></article><article id="sf"></article></div>
<div id="tip">Hover over a dot to identify its residue. The two traces use the same scale.</div>
<div class="summary" id="delta" aria-live="polite"></div>
<small>One representative chain is shown per entry. The comparison below each pair uses all eligible chains. The map estimate uses a 6 Å patch in the same reconstructions. The 11 pairs come from just three laboratory groups. These measurements cannot diagnose disease.</small>
</section>
<details open id="static"><summary>All eleven comparisons</summary><img alt="Every straight-filament model has a larger span than its paired helical counterpart." src="data:image/png;base64,FALLBACK"></details>
<script>
const data=PAYLOAD;
const get=id=>document.getElementById(id), pair=get('pair'),angle=get('angle');
data.pairs.forEach((p,i)=>pair.add(new Option(p.name,i)));
function show(){
 let r=data.pairs[+pair.value],a=Number(angle.value)*Math.PI/180;
 get('deg').textContent=angle.value+'°';
 let maxX=1,maxY=1;
 const project=([x,y,z])=>[x*Math.cos(a)-z*Math.sin(a),-y];
 for(const id of [r.PHF,r.SF])for(const pt of data.traces[id].xyz){
  maxX=Math.max(maxX,Math.hypot(pt[0],pt[2]));maxY=Math.max(maxY,Math.abs(pt[1]));
 }
 const k=Math.min(213/maxX,133/maxY);
 const xy=v=>{let [x,y]=project(v);return [230+k*x,150+k*y]};
 for(const [node,id,n,col] of [['ph',r.PHF,'Paired helical','#00718b'],['sf',r.SF,'Straight','#b74616']]){
  let t=data.traces[id],pts=t.xyz.map(xy),[p,q]=t.centers.map(xy);
  let svg='<svg viewBox="0 0 460 300" role="img" aria-label="Backbone of '+id+'"><polyline fill="none" stroke="#637e8c" stroke-width="3.5" points="'+pts.join(' ')+'"/>';
  svg+='<line x1="'+p[0]+'" y1="'+p[1]+'" x2="'+q[0]+'" y2="'+q[1]+'" stroke="'+col+'" stroke-width="3.5" stroke-dasharray="6 4"/>';
  pts.forEach(([x,y],i)=>{let m=i+306,h=(m>=347&&m<=349)||(m>=368&&m<=370);
   svg+='<circle data-aa="'+id+' · residue '+m+'" cx="'+x+'" cy="'+y+'" r="'+(h?6:3)+'" fill="'+(h?col:'#637e8c')+'"><title>Residue '+m+'</title></circle>'});
  get(node).innerHTML='<h2>'+n+'</h2><small>'+id+' · chain '+t.chain+'</small>'+svg+'</svg><strong>'+t.D.toFixed(2)+' Å</strong>';
 }
 get('delta').textContent='Straight minus paired helical, using entry medians  +'+r.delta_A.toFixed(2)+' Å.  Local map estimate  '+(data.maps[r.PHF]>0?'+':'')+data.maps[r.PHF].toFixed(2)+' Å.';
}
get('app').addEventListener('pointerover',e=>{if(e.target.dataset.aa)get('tip').textContent=e.target.dataset.aa});
angle.oninput=pair.onchange=show;get('reset').onclick=()=>{angle.value=0;show()};
show();get('static').open=false;get('app').hidden=false;
</script></main></body></html>"""
    (OUT/'animations'/'interactive.html').write_text(html.replace('PAYLOAD',json.dumps(data,default=as_json,
        ensure_ascii=False)).replace('FALLBACK',fallback),encoding='utf-8')

def run():
    import shutil
    db=index()
    stats_out,rows,mx=analysis(db)
    dependencies(stats_out)
    localization(db,rows,stats_out)
    maps,recs=density(db)
    track={p['PHF']:p['analysis'][0]['delta_A'] for p in recs}
    sections=density_sensitivity(recs)
    stats_out['density_by_radius']=sections
    stats_out['map_check']=dict(delta_by_PHF=track,by_radius=sections,display_radius_A=6,
                   n_maps=len(maps),forward_positive=sum(p['analysis'][0]['forward']['delta_A']>0 for p in recs),
                   reverse_negative=sum(p['analysis'][0]['reverse']['delta_A']<0 for p in recs))
    stats_out['predictions']=dict(population='New paired human brain PHF and SF models assigned Alzheimer fold without D',
              paired_difference_min_A=2.5,validation_pairs=10,required_passes=9,threshold_A=stats_out['threshold_A'])
    tr=trace_data(db)
    save(OUT/'data'/'traces.json',tr)
    with mpl.rc_context(config()):
        plots(db,stats_out,rows,mx,tr)
    interactive(tr,stats_out)
    movie(tr)
    package_names=['numpy','scipy','biopython','requests','matplotlib','pillow','imageio-ffmpeg']
    cpu=Path('/proc/cpuinfo')
    machine=next((l.split(':',1)[1].strip() for l in cpu.read_text().splitlines()
                  if l.startswith('model name')),platform.machine()) if cpu.exists() else platform.machine()
    stats_out['receipt']=dict(date=DATE,runtime_seconds=time.perf_counter()-START,cpu=machine,
                  logical_cpus=os.cpu_count(),python=platform.python_version(),platform=platform.platform(),
                  libraries={p:version(p) for p in package_names},ffmpeg=ffmpeg.get_ffmpeg_version(),
                  frames=192,fps=24,width=1600,height=900)
    save(OUT/'metrics.json',stats_out)
    files={str(f.relative_to(OUT)):dict(sha256=sha(f.read_bytes()),bytes=f.stat().st_size)
           for f in sorted((OUT/'data').glob('*.json')) if f.name!='literature.json'}
    save(OUT/'data_manifest.json',dict(retrieval_date=DATE,search_url='https://search.rcsb.org/rcsbsearch/v2/query',
              query=Q,search_result_count=len(TAU),frozen_ids=TAU,sorted_ID_string_sha256=sha(' '.join(sorted(TAU)).encode()),
              hand_labels=GROUPS,decoy_panels=DECOYS,records=len(IDS),pdb={p:db[p][0] for p in IDS},
              primary_map_count=len(maps),emdb=maps,processed=files,
              processed_records={'entries':len(rows),'landmarks':stats_out['counts']['tau_scorable'],
                 'registration':len(recs),'sign_flip':len(mx),'traces':len(tr),'decoys':len(IDS)-len(TAU)},
              literature_audit={'crossref_records': 23, 'date': '2026-12-20', 'europe_pmc_queries': 3, 'file': 'data/literature.json', 'scope': 'Session literature verification, separate from numerical reproduction. Per-response checksums are in the audit file.', 'sha256': '42c421e21a6ac8cb1774a8dab765f93a688a1a26108fdf143fd11957467517be'},
              catalog_check=dict(titles=270,sha256='830ee261d75e19a70643e9977a160f000cc2d3035b5d391e44ad400f83aa4fb1',
                  title_or_path_matches=0)))
    print(json.dumps({k:v for k,v in stats_out.items() if k!='distance_A'},default=as_json))
    print('Outputs:',OUT)
    # Bundle only reproducible outputs for a single file-locked Colab download.
    import zipfile
    paths=[OUT/'metrics.json',OUT/'data_manifest.json',OUT/'animations/animation.mp4',
           OUT/'animations/interactive.html',*sorted((OUT/'figures').glob('*.png'))]
    paths.extend(OUT/p for p in files)
    with zipfile.ZipFile(ROOT/'tau-release.zip','w',compression=zipfile.ZIP_DEFLATED) as bundle:
        for path in paths:
            bundle.write(path,str(path.relative_to(OUT)))
        for path in sorted((OUT/'figures').glob('*.png')):
            with Image.open(path) as im:
                print(path.name,im.size,im.info['dpi'])
                im.thumbnail((1080,850))
                buf=io.BytesIO()
                im.save(buf,format='PNG')
                bundle.writestr('.qa/'+path.name,buf.getvalue())
        bundle.write(ROOT/'frame0.png','.qa/frame0.png')
    print('Release SHA-256',sha((ROOT/'tau-release.zip').read_bytes()))
if __name__=='__main__':
    run()
