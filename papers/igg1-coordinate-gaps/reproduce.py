#!/usr/bin/env python3
"""Recompute the IgG1 model coverage study from pinned RCSB accessions.

Run in a fresh Colab session with the standard science stack. Downloaded
records, the optional parser dependency and all outputs stay in the lane.
Set LANE_HOME to use a clean subdirectory for an independent run.
"""
from pathlib import Path
import requests, os, json, hashlib, time, sys, subprocess, platform
from urllib.parse import urlencode
import importlib.metadata as versions
D=Path(os.environ.get('LANE_HOME','/content/conjecture_lab_science/lane3a_vaccines'))
D.mkdir(exist_ok=True,parents=True)
start=time.perf_counter()
for part in ['figures','animations']:(D/part).mkdir(exist_ok=True)
import importlib.util
sys.path.insert(0,str(D/'deps'))
for name,spec in [('gemmi','gemmi==0.7.3'),('imageio_ffmpeg','imageio-ffmpeg==0.8.2')]:
    if not importlib.util.find_spec(name):
        subprocess.run([sys.executable,'-m','pip','install','--no-deps','--target',str(D/'deps'),spec],check=True)
sources={}
def digest(data):return hashlib.sha256(data).hexdigest()
def save(fname,obj):
    (D/fname).write_text(json.dumps(obj,indent=2,sort_keys=True,allow_nan=False,default=lambda v:v.item())+'\n')


import concurrent.futures as cf, gzip, re
def getraw(url,fn,params=None):
    f=D/fn
    if not f.exists():
        for j in range(5):
            try:
                r=requests.get(url,params=params,timeout=45)
                r.raise_for_status()
                if not r.content: raise ValueError(url)
                f.write_bytes(r.content)
                break
            except Exception:
                if j>=4: raise
                time.sleep(1+j*2)
    data=f.read_bytes()
    records=len(json.loads(data)) if fn.startswith(('bcell-','tcell-')) else 1
    if fn.startswith('q') and fn.endswith('json'):records=json.loads(data)['total_count']
    sources[fn]=dict(url=url+('?'+urlencode(params) if params else ''),bytes=len(data),sha256=digest(data),records=records)
    return data
def search(key,query):
    a={'query':query,'return_type':'entry','request_options':{'return_all_hits':True,'results_content_type':['experimental']}}
    return {x['identifier'] for x in json.loads(getraw('https://search.rcsb.org/rcsbsearch/v2/query','q'+key+'.json',{'json':json.dumps(a)}))['result_set']}
def term(s):
    return {'type':'terminal','service':'full_text','parameters':{'value':s}}
def raw(id):
    return getraw('https://files.rcsb.org/download/'+id+'.cif.gz',id+'.cif.gz')
def reference():
    return ''.join(getraw('https://rest.uniprot.org/uniprotkb/P01857.fasta','P01857.fasta').decode().splitlines()[1:])[:98]
def screen():
    keys=['hemagglutinin','influenza','"respiratory syncytial"','RSV','orthopneumovirus','metapneumovirus','hMPV','parainfluenza','Fab','antibody','immunoglobulin']
    with cf.ThreadPoolExecutor(4) as pool:
        results=list(pool.map(lambda z:search(str(z[0]),term(z[1])),enumerate(keys)))
    print([len(a) for a in results])
    a,b,*_=results
    ids=((a & b) | set.union(*results[2:8])) & set.union(*results[8:])
    print('all',len(ids))
    return sorted(ids)


import collections, itertools
import gemmi
def inspect_id(p):
    block=gemmi.cif.read_string(gzip.decompress(raw(p))).sole_block()
    def val(k):
        return gemmi.cif.as_string(block.find_value('_'+k) or '?')
    def col(k):
        return [gemmi.cif.as_string(x) for x in block.find_values('_'+k)]
    meth=val('exptl.method')
    res=val('em_3d_reconstruction.resolution' if meth=='ELECTRON MICROSCOPY' else 'refine.ls_d_res_high') or 'nan'
    names=dict(zip(col('entity.id'),col('entity.pdbx_description')))
    seq={k:s.replace('\n','').replace(' ','') for k,s in zip(col('entity_poly.entity_id'),col('entity_poly.pdbx_seq_one_letter_code_can'))}
    sources=dict(zip(col('entity_src_gen.entity_id'),col('entity_src_gen.pdbx_gene_src_scientific_name')))
    cs=[(k,s.find(ref)) for k,s in seq.items() if ref in s and s.find(ref)>=90]
    if not cs: return
    title=val('struct.title').replace('\n',' ')
    pmids=col('citation.pdbx_database_id_PubMed')
    authors=[a for a,b in zip(col('citation_author.name'),col('citation_author.citation_id')) if b=='primary']
    author=authors[-1] if authors else ''
    e=[(k,names[k],sources.get(k,'')) for k,s in seq.items() if k not in dict(cs) and (len(s)>230 or re.search('hemagglutinin|fusion|ha1|ha2|ha |glycoprotein',names[k],re.I))]
    return dict(pdb=p,method=meth,res=float(res),title=title,pmid=pmids[0] if pmids else '',author=author,antigens=e,date=val('pdbx_database_status.recvd_initial_deposition_date')),block,seq,cs
ref=reference()


import numpy as np
def coords(m):
    z,block,seq,cs=m
    table=block.find('_atom_site.',['label_entity_id','label_asym_id','label_seq_id','label_atom_id','occupancy','Cartn_x','Cartn_y','Cartn_z','B_iso_or_equiv','type_symbol','pdbx_PDB_model_num','auth_asym_id','auth_seq_id'])
    data={}
    for row in table:
        if row[0] not in dict(cs) or row[10]!='1' or row[2] in ('?','.'):continue
        k=row[0]; i=int(row[2])-dict(cs)[k]
        if not 1<=i<=98 or float(row[4])<=0 or row[9] in ('H','D'): continue
        chain=data.setdefault((k,row[1]),{})
        chain.setdefault(i,{}).setdefault(row[3],([float(x) for x in [row[5],row[6],row[7]]],float(row[8]),row[9],row[11],row[12]))
    return [(k,c,seq[k][:dict(cs)[k]],v) for (k,c),v in sorted(data.items())]
def missing(ch):
    return [i for i in range(1,99) if 'CA' not in ch.get(i,{})]


from scipy.spatial import ConvexHull, distance, cKDTree
from scipy.sparse.csgraph import connected_components
from scipy.stats import binomtest, fisher_exact, false_discovery_control
from Bio.Align import PairwiseAligner
T=list(range(14,23))
# The declared segment is an antibody constant domain. We only count its
# coordinate coverage. No antigen or antigen-contact features enter the test.
# The declared segment is an antibody constant domain. We only count its
# coordinate coverage. No antigen or antigen-contact features enter the test.
def author_key(author):
    import unicodedata
    clean=unicodedata.normalize('NFKD',author).encode('ascii','ignore').decode().lower()
    surname,_,initials=clean.partition(',')
    surname=re.sub(r'\s+(?:jr|sr|iii|ii)\.?\s*$','',surname.strip())
    surname=re.sub('[^a-z]','',surname) or 'unattributed'
    first=re.sub('[^a-z]','',initials)[:1] or '?'
    return surname+'_'+first

def light_ref(accession):
    fn=accession+'.fasta'
    s=getraw('https://rest.uniprot.org/uniprotkb/'+fn,fn).decode()
    assert accession in s.splitlines()[0]
    return ''.join(s.splitlines()[1:])

LIGHT_REFS={acc:light_ref(acc) for acc in ('P01834','P0DOY2')}
def light_coverage(m):
    """Align the two human CL references to non-CH1 polymer sequences.
    Record positive-occupancy model-1 C-alpha coverage in every mapped copy.
    With multiple antibodies this is a deposition-level CL check, not pairing.
    """
    z,block,seq,cs=m
    align=PairwiseAligner(mode='local',match_score=2,mismatch_score=-1,open_gap_score=-6,extend_gap_score=-1)
    mapped={}
    for e,s in seq.items():
        if e in dict(cs) or len(s)<80:continue
        hits=[]
        for acc,q in LIGHT_REFS.items():
            a=next(iter(align.align(q,s)),None)
            if a is None:continue
            ix,iy=a.indices
            pairs=[(i,j) for i,j in zip(ix,iy) if min(i,j)>=0]
            identities=sum(q[i]==s[j] for i,j in pairs)
            if identities>=.70*len(q) and len(pairs)>=.80*len(q):
                hits.append((identities,acc,{int(j+1) for _,j in pairs}))
        if hits:
            mapped[e]=max(hits)
    chains={str(a[0]):str(a[1]) for a in block.find('_struct_asym.',['id','entity_id']) if str(a[1]) in mapped}
    sites={c:set() for c in chains}
    for e,c,i,name,occ,model in block.find('_atom_site.',['label_entity_id','label_asym_id','label_seq_id','label_atom_id','occupancy','pdbx_PDB_model_num']):
        if c in chains and name=='CA' and model=='1' and i.isdigit() and float(occ)>0:
            sites[c].add(int(i))
    result=[]
    for c,e in chains.items():
        n,acc,ix=mapped[e]
        result.append(dict(chain=c,entity=e,reference=acc,identity_count=n,aligned=len(ix),
                           start=min(ix),end=max(ix),modeled=len(ix & sites[c]),
                           modeled_offsets=sorted(i-min(ix)+1 for i in ix & sites[c]),
                           whole_chain_observed=len(sites[c]),
                           chain_length=len(seq[e]),last_observed=max(sites[c],default=0)))
    return result

def intact_fab():
    """Use all non-hydrogen protein atoms from 5WCA label chains A and B.
    CH1 is scored on chain A. Its heavy-chain neighbors and chain B occlude
    surface points. Retain the first atom of each name among alternate sites.
    """
    m=inspect_id('5WCA')
    _,block,seq,cs=m
    e,c,v,ch=coords(m)[0]
    assert c=='A' and not missing(ch)
    partners={}
    for row in block.find('_atom_site.',['label_asym_id','label_seq_id','label_atom_id','occupancy','Cartn_x','Cartn_y','Cartn_z','type_symbol','pdbx_PDB_model_num']):
        chain,i,name,occ,x,y,z,element,model=row
        if chain not in ('A','B') or not i.isdigit() or float(occ)<=0 or element in ('H','D') or model!='1':continue
        if chain=='A' and 1<=int(i)-len(v)<=98:continue
        partners.setdefault((chain,i,name),([float(x),float(y),float(z)],0,element))
    assert {k[0] for k in partners}=={'A','B'}
    return ch,list(partners.values())

def exposed(ch,partners):
    """Shrake-Rupley CH1 surface with the complete Fab as occluder."""
    radius={'C':1.70,'O':1.52,'S':1.80,'N':1.55}
    xyz,owner,rad=[],[],[]
    for i in sorted(ch):
        for pos,b,elem,*_ in ch[i].values():
            xyz.append(pos)
            owner.append(i)
            rad.append(radius[elem]+1.4)
    for pos,_,elem in partners:
        xyz.append(pos)
        owner.append(0)
        rad.append(radius[elem]+1.4)
    xyz=np.array(xyz)
    rad=np.array(rad)
    count=960
    ii=np.arange(count)+0.5
    z=1-2*ii/count
    phi=ii*np.pi*(3-np.sqrt(5))
    rr=np.sqrt(1-z*z)
    points=np.c_[rr*np.cos(phi),rr*np.sin(phi),z]
    sasa=np.zeros(99)
    tree=cKDTree(xyz)
    for j,(center,r) in enumerate(zip(xyz,rad)):
        if owner[j]==0: continue
        idx=sorted(set(tree.query_ball_point(center,r+rad.max()))-{j})
        mask=(distance.cdist(points*r+center,xyz[idx],'sqeuclidean')>=rad[idx]**2).all(axis=1)
        sasa[owner[j]]+=mask.mean()*4*np.pi*r*r
    return sasa

def match(ch,partners):
    """Match exposed area and projected footprint without inspecting any gap outcomes."""
    sasa=exposed(ch,partners)
    xyz=np.vstack([[0,0,0]]+[ch[i]['CA'][0] for i in range(1,99)])
    def area(ix):
        a=xyz[ix]-xyz[ix].mean(axis=0)
        _,_,v=np.linalg.svd(a,full_matrices=False)
        return ConvexHull(a@v[:2].T).volume
    target=np.array([sasa[T].sum(),area(T)])
    eligible=sorted(set(range(3,97))-set(range(11,26)))
    # Candidate patches of 9 residues around surface centroids. Permit skipping
    # inaccessible neighbors, then remove duplicates and enforce connectivity.
    pool=set()
    for limit in (0,10,20,30,40,50,60,70,80):
        ix=np.array([i for i in eligible if sasa[i]>=limit])
        centers=np.vstack([xyz[ix]]+[(xyz[i]+xyz[j])/2 for i,j in itertools.combinations(ix,2)
                                             if np.linalg.norm(xyz[i]-xyz[j])<=16])
        for indices in distance.cdist(centers,xyz[ix]).argsort(axis=1)[:,:9]:
            if len(indices)==9:pool.add(tuple(sorted(map(int,ix[indices]))))
    matches=[]
    for ip in sorted(pool):
        x=list(ip)
        if abs(sasa[x].sum()/target[0]-1)>0.10: continue
        if connected_components(distance.cdist(xyz[x],xyz[x])<=8,return_labels=False)!=1:continue
        ratio=np.array([sasa[x].sum(),area(x)])/target
        if abs(ratio[1]-1)<=0.10:
            matches.append(dict(pos=x,sasa=sasa[x].sum(),area=area(x),distance=np.linalg.norm(ratio-1)))
    matches.sort(key=lambda x:x['distance'])
    # Retain the original positions for a direct comparison of occlusion.
    def patch_metrics(ix):
        return dict(pos=ix,sasa=float(sasa[ix].sum()),area=area(ix),
                    mean_ca_b=np.mean([ch[i]['CA'][1] for i in ix]),
                    centroid_distance=np.linalg.norm(xyz[ix].mean(axis=0)-xyz[1:].mean(axis=0)))
    for p in matches:p.update(patch_metrics(p['pos']))
    audited=[T,list(range(72,81)),[53,54,55,56,57,58,59,62,63],[54,55,56,57,58,59,61,62,63]]
    assert matches and all(abs(p['sasa']/target[0]-1)<=.1 and abs(p['area']/target[1]-1)<=.1 for p in matches)
    return dict(target=target.tolist(),patches=matches,candidates=len(pool),
                reference='5WCA',label_chains=['A','B'],landmarks=[patch_metrics(ix) for ix in audited])


def cluster(rows, threshold=0.9):
    """Transitive clusters. Edit similarity is a redundancy proxy, not lineage inference."""
    align=PairwiseAligner(mode='global',match_score=0,mismatch_score=-1,open_gap_score=-1,extend_gap_score=-1)
    adj=np.eye(len(rows),dtype=bool)
    for i,j in itertools.combinations(range(len(rows)),2):
        a,b=rows[i],rows[j]
        if any(1+align.score(v,w)/max(len(v),len(w))>=threshold
               for v in a['vh'] for w in b['vh']):
            adj[i,j]=adj[j,i]=True
    _,labels=connected_components(adj)
    representatives=[min((r for r,label in zip(rows,labels) if label==c),key=lambda r:(r['res'],r['pdb'])) for c in sorted(set(labels))]
    return sorted(representatives,key=lambda r:r['pdb'])

def subset(rows,key):
    bins=collections.defaultdict(list)
    for r in rows:bins[r[key]].append(r)
    return bins
def pair(rows,year=None,caliper=.3,same_family=True):
    from scipy.optimize import linear_sum_assignment
    x,em=[subset(rows,'mode')[t] for t in ('X','EM')]
    cost=np.full((len(x),len(em)),1e5)
    for i,a in enumerate(x):
        for j,b in enumerate(em):
            d=abs(a['res']-b['res'])
            dy=abs(a['year']-b['year'])
            if d<=caliper+1e-8 and (year is None or dy<=year) and (not same_family or a['family']==b['family']):
                cost[i,j]=d+0.001*dy
    u,v=linear_sum_assignment(cost)
    return [(x[i],em[j]) for i,j in zip(u,v) if cost[i,j]<1e5]


def collect(ids,grouping):
    """Keep one CH1 chain per deposition. No variable sequence participates in a score."""
    rows=[]
    for p in ids:
        if p not in grouping:continue
        m=inspect_id(p)
        if not m: continue
        z,block,seq,cs=m
        if not np.isfinite(z['res']) or z['method'] not in ('X-RAY DIFFRACTION','ELECTRON MICROSCOPY'):continue
        opts=sorted((str(a[1]),str(a[0])) for a in block.find('_struct_asym.',['id','entity_id']) if str(a[1]) in dict(cs))
        k,c=opts[0]
        v=seq[k][:dict(cs)[k]]
        bychain={(h,y):d for h,y,_,d in coords(m)}
        ch=bychain.get((k,c),{})
        mode='X' if z['method']=='X-RAY DIFFRACTION' else 'EM'
        study=z['pmid'] or p
        group=author_key(z['author'])
        masks={h+':'+y:missing(bychain.get((h,y),{})) for h,y in opts}
        cl=light_coverage(m) if mode=='EM' or p in ('4R8W','6II8') else None
        rows.append(dict(pdb=p,mode=mode,chain=c,entity=k,offset=len(v),family=grouping[p],
                    res=z['res'],year=int(z['date'][:4]),study=study,group=group,vh=sorted({seq[e][:offset] for e,offset in cs}),
                    missing=missing(ch),copies=masks,light=cl,chosen_hash=digest(v.encode()),b={i:d['CA'][1] for i,d in ch.items() if 'CA' in d}))
    
    return rows
def human_iedb(studies):
    output={}
    for k in ['bcell','tcell']:
        assays=[]
        for j in range(0,len(studies),30):
            pp=studies[j:j+30]
            pr={'select':k+'_id,pubmed_id,pdb_id,qualitative_measure,host_organism_iri','host_organism_iri':'eq.NCBITaxon:9606',
                'pubmed_id':'in.('+','.join(pp)+')','order':k+'_id.asc','limit':1000}
            u='https://query-api.iedb.org/'+k+'_search'
            for page in range(100):
                if page:pr['offset']=page*1000
                fname=k+'-'+hashlib.sha256(json.dumps(pr).encode()).hexdigest()[:12]+'.json'
                response=json.loads(getraw(u,fname,pr))
                assays.extend(response)
                if len(response)<1000:break
        assert len({x[k+'_id'] for x in assays})==len(assays)
        output[k]=dict(records=len(assays),measures=dict(collections.Counter(x['qualitative_measure'] for x in assays)),
                       papers=sorted({str(x['pubmed_id']) for x in assays}),
                       pdb_ids=sorted({str(x['pdb_id']).upper() for x in assays if x['pdb_id']}))
    return output


def mark(rows,decoys,span=98):
    for r in rows:
        ix=set(r['missing'])
        r['gap']=int(bool(ix))
        r['local']=int(bool(ix) and ix<=set(T))
        r['blank']=int(len(ix)>=90)
        r['partial']=int(bool(ix) and not r['blank'] and not r['local'])
        r['omitted']=int(len(ix)==span)
        r['correct']=r['local'] if r['mode']=='X' else r['blank']
        r['decoy']=np.mean([int(bool(ix) and ix<=set(z['pos'])) for z in decoys['patches']])
        r['score']=r['blank']-r['local']
        r['hit']=int(17 in ix)
def stats_by_method(rows):
    out={}
    for m in ['X','EM']:
        g=[r for r in rows if r['mode']==m]
        n=len(g)
        u=[r for r in g if r['gap']]
        out[m]=dict(total=n,incomplete=len(u),complete=n-len(u),**{k:sum(r[k] for r in u) for k in ['local','blank','omitted','partial','correct']},
                    correct_rate=np.mean([r['correct'] for r in u]) if u else None,
                    decoy_rate=np.mean([r['decoy'] for r in u]) if u else None,
                    median_resolution=np.median([r['res'] for r in u]) if u else None)
    if min(out[m]['incomplete'] for m in ['X','EM']):
        out['balanced']=np.mean([out[m]['correct_rate'] for m in ['X','EM']])
        out['delta_blank']=out['EM']['blank']/out['EM']['incomplete']-out['X']['blank']/out['X']['incomplete']
        out['delta_local']=out['X']['local']/out['X']['incomplete']-out['EM']['local']/out['EM']['incomplete']
    return out
def bootstrap(rows,unit):
    v=[]
    for group in subset(rows,unit).values():
        g=subset(group,'mode')
        v.append([x for m in ('X','EM') for x in (sum(r['correct'] for r in g[m]),len(g[m]))])
    v=np.array(v)
    rng=np.random.default_rng(41071)
    m=rng.multinomial(len(v),np.full(len(v),1/len(v)),size=20000)@v
    ok=m[(m[:,1]>0)&(m[:,3]>0)]
    balanced=(ok[:,0]/ok[:,1]+ok[:,2]/ok[:,3])/2
    return dict(balanced95=np.quantile(balanced,[.025,.975]).tolist(),valid=len(ok))
def crossvalidation(rows):
    from sklearn.metrics import roc_auc_score,balanced_accuracy_score
    out=[]
    for name,test in subset(rows,'group').items():
        train=[r for r in rows if r['group']!=name]
        def freq(g):return (sum(x['mode']=='EM' for x in g)+1)/(len(g)+2)
        for r in test:
            p=freq([x for x in train if x['score']==r['score']])
            near=sorted(train,key=lambda x:abs(x['res']-r['res']))[:9]
            out.append([r['mode']=='EM',p,freq(near)])
    y,profile,resolution=np.array(out).T
    return {k:dict(brier=np.mean((y-a)**2),auc=roc_auc_score(y,a),balanced_accuracy=balanced_accuracy_score(y,a>=.5)) for k,a in
            [('resolution',resolution),('profile',profile)]}
def exact_permutation(rows):
    """Enumerate the label null with fixed X and EM counts in the single-paper table."""
    from math import comb
    n=len(rows); e=sum(r['mode']=='EM' for r in rows)
    l=sum(r['local'] for r in rows); b=sum(r['blank'] for r in rows); o=n-l-b
    observed=sum(r['correct'] for r in rows)
    possible=comb(n,e)
    extreme=sum(comb(l,i)*comb(b,j)*comb(o,e-i-j) for i in range(l+1) for j in range(b+1)
                if 0<=e-i-j<=o and l-i+j>=observed)
    return dict(n=n,successes=observed,tail=extreme,assignments=possible,p=extreme/possible)
def panel(rows):
    rr=cluster(rows)
    inc=[r for r in rr if r['gap']]
    one=[min(g,key=lambda r:(r['res'],r['pdb'])) for g in subset(inc,'study').values()]
    group=[min(g,key=lambda r:(r['res'],r['pdb'])) for g in subset(inc,'group').values()]
    pairs=pair(inc,same_family=False)
    recent=pair(inc,year=3,same_family=False)
    def paired(v):
        vals=[np.sign(b['score']-a['score']) for a,b in v]
        p=vals.count(1); n=vals.count(-1)
        return dict(n=len(v),favorable=p,reverse=n,ids=[[a['pdb'],b['pdb']] for a,b in v],
                    exact_p=binomtest(p,n+p).pvalue if p+n else 1.,performance=stats_by_method([r for ab in v for r in ab]))
    stats=dict(before_cluster=stats_by_method(rows),main=stats_by_method(rr),groups=len(subset(inc,'group')),
               studies=len(subset(inc,'study')),study_block=bootstrap(inc,'study'),group_block=bootstrap(inc,'group'),
               one_per_paper=stats_by_method(one),one_per_group=stats_by_method(group),
               permutation=exact_permutation(one),group_permutation=exact_permutation(group),
               cv=crossvalidation(inc),matched=paired(pairs),recent=paired(recent),
               by_family={k:stats_by_method(v) for k,v in subset(rr,'family').items()},
               omit_family={k:stats_by_method([r for r in rr if r['family']!=k]) for k in subset(rr,'family')},
               leave_group_out={k:stats_by_method([r for r in rr if r['group']!=k]).get('balanced') for k in subset(inc,'group')},
               alternative_cluster={str(t):stats_by_method(cluster(rows,t)) for t in (.85,.95,1)})
    return rr,stats


def separate(discovery,external):
    align=PairwiseAligner(mode='global',match_score=0,mismatch_score=-1,open_gap_score=-1,extend_gap_score=-1)
    papers=set(subset(discovery,'study'))
    known={v for r in discovery for v in r['vh']}
    return [r for r in external if r['study'] not in papers and not any(
        1+align.score(v,w)/max(len(v),len(w))>=.9 for v in r['vh'] for w in known)]
def gap_kind(ix):
    if not ix:return 'complete'
    if len(ix)>=90:return 'domain'
    return 'local' if set(ix)<=set(T) else 'other'

def alternate_copy(rr,decoys,fewest=True):
    """Re-score the same deposited representatives. Break ties in chain order."""
    out=[]
    for r in rr:
        options=list(r['copies'].values())
        pick=(min if fewest else max)(options,key=len)
        out.append(dict(r,missing=pick))
    mark(out,decoys)
    return stats_by_method(out)

def cl_summary(rows):
    em=[r for r in rows if r['mode']=='EM' and r['blank']]
    absent=[r['pdb'] for r in em if not r['light']]
    positive=[r['pdb'] for r in em if any(x['modeled'] for x in r['light'])]
    # Distinguish literal zero coordinates from loss of the domain as a unit.
    # Do not classify deposits with no declared light chain as zero-coverage
    # mapped sequences. Report maxima over all copies and the exact offsets.
    counts={r['pdb']:max(x['modeled'] for x in r['light']) for r in em if r['light']}
    offsets={r['pdb']:sorted({i for x in r['light'] for i in x['modeled_offsets']})
             for r in em if r['pdb'] in positive}
    return dict(n=len(em),no_reference_match=absent,with_any_cl_ca=positive,
                max_observed_per_copy=max(counts.values(),default=None),observed_boundary_positions=offsets,
                aligned_counts=dict(collections.Counter(map(str,counts.values()))),
                deposits_with_no_cl_beyond_position_2=len(em)-sum(any(i>2 for i in pos) for pos in offsets.values()),
                mapped_but_no_coordinates=len(em)-len(positive)-len(absent))

def revise_stats(stats,panels,first,rows,selected,decoys):
    stats['segment']=dict(uniprot='P01857',span=[1,98],eu_span=[118,215],
                          window=[14,22],eu_window=[131,139],sequence=ref[13:22])
    assert ref[13:22]=='SSKSTSGGT'
    # Preserve the surname-only audit as a sensitivity analysis.
    for label,groupkey in [('surname_only',lambda r:r['group'].split('_')[0]),
                           ('surname_and_initial',lambda r:r['group'])]:
        authors={groupkey(r) for r in first}
        covered=[r for r in panels['external'] if groupkey(r) in authors]
        free=[r for r in panels['external'] if groupkey(r) not in authors]
        stats['overlap_'+label]=dict(count=len(covered),fraction=len(covered)/len(panels['external']),
            by_group=dict(collections.Counter(groupkey(r) for r in covered)),without_shared=stats_by_method(free))
    stats['light_chain']=dict(clustered=cl_summary(selected),before_cluster=cl_summary(rows),
        nonblank_incomplete={r['pdb']:dict(missing=r['missing'],light=r['light']) for r in rows
                             if r['mode']=='EM' and r['gap'] and not r['blank']},
        near_blank={r['pdb']:len(r['missing']) for r in rows if r['mode']=='EM' and r['blank'] and not r['omitted']})
    stats['different_copy_classes']=[r['pdb'] for r in rows if len({gap_kind(ix) for ix in r['copies'].values()})>1]
    for key,rr in panels.items():
        s=stats[key]
        s['copy_selection']={name:alternate_copy(rr,decoys,flag) for name,flag in [('fewest',True),('most',False)]}
        s['CL']=cl_summary(rr)
        # Fisher comparisons describe the denominator and sit outside the
        # original ten-test family. Adjust those two comparisons separately.
        s['complete_fisher_p']=fisher_exact([[s['main'][m]['complete'],s['main'][m]['incomplete']]
                                           for m in ('X','EM')],alternative='two-sided').pvalue
        s['unconditional_balanced']=(s['all_models_local_rate']['X']+s['all_models_blank_rate']['EM'])/2
        s['full_profile']={}
        for mode,records in subset(rr,'mode').items():
            inc=[r for r in records if r['gap']]
            done=[r for r in records if not r['gap']]
            years=[r['year'] for r in inc]
            s['full_profile'][mode]=dict(complete_fraction=len(done)/len(records),
                median_year_incomplete=np.median(years),year_range_incomplete=[min(years),max(years)],
                median_complete_A=np.median([r['res'] for r in done]),median_incomplete_A=np.median([r['res'] for r in inc]))
        s['year_shift']=s['full_profile']['EM']['median_year_incomplete']-s['full_profile']['X']['median_year_incomplete']
        xs=[r for r in rr if r['mode']=='X' and r['gap']]
        def touched(ix):return [r['pdb'] for r in xs if set(ix).intersection(r['missing'])]
        s['surface_control'].update(target_any=touched(T),ef_any=touched(range(72,81)),
            ef_and_ab=sorted(set(touched(range(72,81)))&set(touched(T))),
            any_rates=[len(touched(p['pos']))/len(xs) for p in decoys['patches']])
        s['surface_control']['max_any']=max(s['surface_control']['any_rates'])
    for key,q in zip(panels,false_discovery_control([stats[k]['complete_fisher_p'] for k in panels])):
        stats[key]['complete_fisher_q_two']=q
    # Full search frame, before manual selection or cluster reduction.
    ids=json.loads((D/'screen.json').read_text())['exact']
    all_rows=collect(ids,{p:'full_screen' for p in ids})
    assert len(all_rows)==len(ids)
    mark(all_rows,decoys)
    stats['all_129']=stats_by_method(all_rows)
    kept={r['pdb'] for r in first}
    stats['excluded_exceptions']={r['pdb']:dict(mode=r['mode'],missing_n=len(r['missing']),light=r['light'])
                                  for r in all_rows if r['pdb'] not in kept and
                                  ((r['mode']=='X' and r['blank']) or (r['mode']=='EM' and r['local']))}
    stats['full_screen_gaps']={r['pdb']:dict(mode=r['mode'],chain=r['chain'],missing=r['missing']) for r in all_rows}
    stats['comparison_examples']={}
    for a,b in [('4JHW','27RI'),('4JPV','7PC2'),('4JPV','9BIO')]:
        x,y=[next(r for r in rows if r['pdb']==p) for p in (a,b)]
        stats['comparison_examples'][a+'_'+b]=dict(same_upstream=bool(set(x['vh'])&set(y['vh'])),
            chosen_chain_equal=(x['chosen_hash']==y['chosen_hash']),missing=[len(x['missing']),len(y['missing'])],
            resolution=[x['res'],y['res']])
    print('Co-omission',stats['light_chain']['clustered'],stats['light_chain']['before_cluster'])
    print('Score sensitivity',stats['all_129']['balanced'],stats['overlap_surname_and_initial']['count'])
    print('Intact Fab target and match count',decoys['target'],len(decoys['patches']))

def pipeline():
    grouping={p:k for k,v in GROUPS.items() for p in v.split()}
    first=collect(sorted(grouping),grouping)
    other=collect(sorted(VALID),{p:'External' for p in VALID})
    second=separate(first,other)
    keys=sorted({r['study'] for r in first if r['study'].isdigit()})
    result=human_iedb(keys)
    decoys=match(*intact_fab())
    mark(first,decoys)
    mark(second,decoys)
    stats={}
    rows=[]
    selected=[]
    for key,data in [('vaccine',first),('external',second)]:
        ss,report=panel(data)
        print(key,len(data),len(ss),report['main'],report['cv'],report['permutation'])
        stats[key]=extra_controls(ss,report,decoys)
        rows+=data
        selected+=ss
    print('IEDB',[(k,v['records'],len(v['papers']),len(v['pdb_ids']),v['measures']) for k,v in result.items()])
    stats['cohort_counts']=dict(discovery_screen=662,discovery_exact=129,manual_candidates=len(grouping),
                                eligible=len(first),external_screen=540,external_exact=len(VALID),
                                external_eligible=len(other),external_after_removing_overlap=len(second))
    direct=set(result['bcell']['pdb_ids'])
    linked=[r for r in selected if r['family']!='External' and r['pdb'] in direct]
    stats['linked_bcell']=stats_by_method(linked)
    stats['surface']=dict(landmarks=decoys['landmarks'],reference='5WCA',chains=['A','B'],count=len(decoys['patches']),target_areas=decoys['target'],candidates=decoys['candidates'])
    # Additional descriptive checks. These add no new significance tests.
    panels=parts(selected)
    training_names={r['group'] for r in first}
    fresh=[r for r in panels['external'] if r['group'] not in training_names]
    stats['external_new_groups']=stats_by_method(fresh)
    for k,rr in panels.items():
        incomplete=[r for r in rr if r['gap']]
        matches=pair(incomplete,same_family=True)
        stats[k]['family_match']=stats_by_method([r for ab in matches for r in ab])
        stats[k]['has_pmid']=stats_by_method([r for r in rr if r['study'].isdigit()])
        stats[k]['fixed_range']=list(map(float,[min(stats[k]['leave_group_out'].values()),max(stats[k]['leave_group_out'].values())]))
        stats[k]['surface_balanced']=(stats[k]['main']['X']['decoy_rate']+stats[k]['main']['EM']['correct_rate'])/2
        stats[k]['n_incomplete']=len(incomplete)
        stats[k]['n_total']=len(rr)
        stats[k]['n_complete']=len(rr)-len(incomplete)
        stats[k]['method_exact95']={m:list(binomtest(stats[k]['main'][m]['correct'],stats[k]['main'][m]['incomplete']).proportion_ci()) for m in ['X','EM']}
    stats['screening_pilot']={}
    for p in json.loads((D/'screen.json').read_text())['exact']:
        pilot=inspect_id(p)
        method=pilot[0]['method']
        d=stats['screening_pilot'].setdefault(method,dict(n=0,retained=0))
        d['n']+=1
        copies=coords(pilot)
        d['retained']+=int(bool(copies) and len(missing(copies[0][-1]))<=25)
    revise_stats(stats,panels,first,rows,selected,decoys)
    adjust(stats)
    return rows,selected,stats,decoys,result
def extra_controls(rr,stats,decoys):
    x=[r for r in rr if r['mode']=='X' and r['gap']]
    em=[r for r in rr if r['mode']=='EM' and r['gap']]
    # Compare a paper's mean local-only hit with its average over the same decoys.
    diffs=[np.mean([r['local']-r['decoy'] for r in group]) for group in subset(x,'study').values()]
    wins=sum(d>0 for d in diffs)
    losses=sum(d<0 for d in diffs)
    stats['surface_control']=dict(papers=len(diffs),wins=wins,losses=losses,
        p=binomtest(wins,wins+losses).pvalue if wins+losses else 1.,
        rates=[np.mean([set(r['missing'])<=set(p['pos']) for r in x]) for p in decoys['patches']])
    stats['exactly_empty_rate']=np.mean([r['omitted'] for r in em])
    stats['other_contiguous']=max(np.mean([set(r['missing'])<=set(range(i,i+9)) for r in x])
                               for i in range(1,91) if not set(range(i,i+9)).intersection(T))
    stats['within_family_pairs']=len(pair(x+em,same_family=True))
    stats['unique_papers_full']=len(subset(rr,'study'))
    stats['unique_groups_full']=len(subset(rr,'group'))
    stats['all_models_blank_rate']={k:np.mean([r['blank'] for r in v]) for k,v in subset(rr,'mode').items()}
    stats['all_models_local_rate']={k:np.mean([r['local'] for r in v]) for k,v in subset(rr,'mode').items()}
    # Conditional gap composition after ignoring minor terminal-coordinate losses.
    trimmed=[]
    for r in rr:
        ix=[i for i in r['missing'] if 3<=i<=96]
        trimmed.append(dict(r,missing=ix))
    mark(trimmed,decoys,94)
    stats['terminal_trim']=stats_by_method(trimmed)
    for k,entry in [('matched',stats['matched']),('recent',stats['recent'])]:
        ids={r['pdb']:r for r in rr}
        if entry['n']:
            entry['max_delta_A']=max(abs(ids[a]['res']-ids[b]['res']) for a,b in entry['ids'])
    return stats
def adjust(stats):
    tests={}
    for key in ['vaccine','external']:
        s=stats[key]
        for k in ['permutation','group_permutation','matched','recent','surface_control']:
            tests[key+'_'+k]=s[k]['p'] if 'p' in s[k] else s[k]['exact_p']
    stats['p']=tests
    stats['bh_q']=dict(zip(tests,false_discovery_control(list(tests.values()))))
    stats['prediction']=dict(balanced_min=.70,each_min=.60,minimum_missing_em=90,local_only=T)


GROUPS={"HA":"3WHE 4KVN 4UBD 5GJS 5GJT 5K9K 5K9O 5K9Q 5KAQ 6NZ7 6PDX 6URM 6XSK 7X6L 7X6O 8TXM 8UZC 8VEB 8VED 8VEF 9B2M 9B7G 9DRU 9N5Y 9NJ3 9NJ6 9NJ9 9NJA 9OM5 9X5W 9X5X 9X5Y 9X5Z 9X60 9X61 9Y3X 9Y3Z","RSV F":"27RI 27UC 28DJ 4JHW 4ZYP 5TPN 6APB 6APD 6DC5 6OE5 6OUS 7LUE 7MMN 7MPG 7UJA 8DZW 8KG5 9MKN 9WDP","hMPV F":"7SEM 7TJQ 7TL0 8CW9 8E2U 8EBP 8T9Z 9CB1","PIV F":"6MJZ 8TQK"}
def ext_screen():
    def union(v):return dict(type='group',logical_operator='or',nodes=v)
    def both(v):return dict(type='group',logical_operator='and',nodes=v)
    def title(s):return dict(type='terminal',service='text',parameters=dict(attribute='struct.title',operator='contains_words',value=s))
    targets='EGFR HER2 PD-1 PD-L1 CD20 CD19 CD3 CD40 CD38 TNF VEGF interleukin insulin CGRP integrin complement albumin transferrin'.split()
    return sorted(search('valid',both([union([title('Fab'),title('antibody')]),union([title(s) for s in targets])])))

import imageio_ffmpeg as ff, matplotlib as mpl
from matplotlib.figure import Figure
from matplotlib.backends.backend_agg import FigureCanvasAgg
from matplotlib.ticker import PercentFormatter
from PIL import Image
INK='#142c42'
XCOL='#ad4612'
EMCOL='#126392'
MUTED='#50677a'
GRID='#dbe4e9'
GOLD='#f8e7ba'
COL={'X':XCOL,'EM':EMCOL}
DISPLAY={'X':'X-ray','EM':'Electron microscopy'}
def canvas(w,h,dpi=120):
    fig=Figure(figsize=(w,h),dpi=dpi,facecolor='white')
    FigureCanvasAgg(fig)
    return fig
def style(ax):
    ax.spines[:].set_visible(False)
    ax.tick_params(colors=MUTED,length=0,pad=6)
    ax.yaxis.grid(True,color=GRID,lw=.75)
    ax.set_axisbelow(True)
    ax.set_facecolor('white')
def heading(f,over,title,sub):
    f.text(.06,.935,over,weight='bold',color='#236e69',size=10)
    f.text(.06,.862,title,weight='bold',size=21,color=INK)
    f.text(.06,.804,sub,size=11,color=MUTED)

def parts(rr):
    return {k:[r for r in rr if (r['family']=='External')==(k=='external')] for k in ['vaccine','external']}
def raster(rows):
    return np.array([[1 if i in r['missing'] else 0 for i in range(1,99)] for r in rows])
def ordered(rows,m):
    return sorted([r for r in rows if r['mode']==m and r['gap']],key=lambda r:(len(r['missing']),r['pdb']))
def stripes(ax,mat,m):
    n=len(mat)
    ax.imshow(mat,cmap=mpl.colors.ListedColormap(['#eff3f5',COL[m],'#ffffff']),vmin=0,vmax=2,interpolation='nearest',
              extent=(.5,98.5,n+.5,.5),aspect='auto')
    for i in range(1,n):ax.axhline(i+.5,color='white',lw=min(1.,35/n))
    for i in [13.5,22.5]:
        ax.axvline(i,color='white',lw=2.1)
        ax.axvline(i,color=INK,lw=1.1,ls='--')
    ax.set_xticks([1,14,22,40,60,80,98])
    ax.set_yticks([])
    ax.tick_params(length=0,labelsize=9,pad=4,colors=MUTED)
    ax.spines[:].set_visible(False)
def figures(rr,stats):
    f=canvas(12.6,9.65)
    heading(f,'01     /     COORDINATE COVERAGE','A short gap in a loop or the entire CH1 domain?',
            'Colored marks show missing Cα coordinates. Each row is an incomplete model. The dashed lines enclose positions 14–22.')
    for i,(k,g) in enumerate(parts(rr).items()):
        for j,m in enumerate(['X','EM']):
            sample=ordered(g,m)
            x=.065+.475*j
            y=.479-.352*i
            stripes(f.add_axes([x,y,.408,.194]),raster(sample),m)
            name=['Vaccine complexes','External panel'][i]
            u=stats[k]['main'][m]
            n=u['total']
            target='loop only' if m=='X' else '≥90 missing'
            hits=u['correct']
            f.text(x,y+.282,'ABCD'[2*i+j]+'    '+name+'   /   '+DISPLAY[m],color=INK,weight='bold',size=12)
            f.text(x,y+.249,f"Complete    {u['complete']}/{n}  ({u['complete']/n:.1%})      ·      {target} in all models    {hits}/{n}  ({hits/n:.1%})",
                   size=9.75,color=MUTED)
            f.text(x,y+.213,f'Among incomplete models    {hits}/{len(sample)}   ({hits/len(sample):.1%})   {target}',
                   color=COL[m],weight='bold',size=10.3)
    f.text(.065,.061,'Horizontal axis    ·    Human IgG1 CH1, positions 1–98 of P01857. Each panel is sorted by missing count, then by PDB ID.',
           color=MUTED,size=10)
    f.text(.065,.029,'Including complete models lowers the two-method mean from 85.7% to 69.5% in vaccine complexes and from 83.8% to 56.1% externally.',
           color=INK,size=10)
    f.savefig(D/'figures/01_coverage.png',dpi=300)
    f=canvas(13.5,9.3)
    heading(f,'02     /     ROBUSTNESS','How often does the two-part rule hold?',
            'Each method receives half the weight. The final row isolates the X-ray control. Horizontal bars show 95% study-bootstrap intervals.')
    for j,(key,name) in enumerate([('vaccine','Vaccine complexes'),('external','External panel')]):
        s=stats[key]
        x=.247+.366*j
        a=f.add_axes([x,.195,.336,.494])
        style(a)
        f.text(x,.728,('A    ' if j==0 else 'B    ')+name,color=INK,size=13,weight='bold')
        labels=['Primary panel','85% similarity','95% similarity','One per study','One per author group',
                'Most complete copy','Least complete copy','Matched resolution','Matched year + resolution',
                'Decoys with fixed EM','X-ray decoys alone']
        vals=[s['main']['balanced'],s['alternative_cluster']['0.85']['balanced'],s['alternative_cluster']['0.95']['balanced'],
              s['one_per_paper']['balanced'],s['one_per_group']['balanced'],s['copy_selection']['fewest']['balanced'],
              s['copy_selection']['most']['balanced'],s['matched']['performance'].get('balanced'),
              s['recent']['performance'].get('balanced'),s['surface_balanced'],s['main']['X']['decoy_rate']]
        a.set_xlim(-.025,1.3)
        a.set_ylim(.4,len(labels)+.6)
        a.set_yticks(range(1,len(labels)+1),labels[::-1] if j==0 else ['']*len(labels))
        a.set_xticks(np.arange(0,1.01,.25))
        a.xaxis.set_major_formatter(PercentFormatter(1,decimals=0))
        a.axvline(.70,ls='--',color=MUTED,lw=1.3)
        for i,v in enumerate(vals):
            y=len(labels)-i
            if v is None:
                a.text(.04,y,'No pairs',color=MUTED,va='center')
                continue
            tx=v
            if i==0:
                lo,hi=s['study_block']['balanced95']
                a.plot([lo,hi],[y,y],color=EMCOL,lw=2,zorder=3)
                tx=hi
            a.plot(v,y,'o',color=EMCOL if i<9 else XCOL,ms=7.4,zorder=4)
            a.text(tx+.037,y,f'{v:.2%}',va='center',color=INK,weight='bold',size=10)
            if i in (7,8):
                test=s['matched' if i==7 else 'recent']
                txt=f"n = {test['n']} pairs"
                if i==8:txt+=f"    p = {test['exact_p']:.3g}"
                a.text(.018,y,txt,va='center',color=MUTED,size=9.4,
                       bbox=dict(facecolor='white',edgecolor='none',pad=1.2))
    f.text(.06,.108,'The dashed line marks the 70% forecast for the combined score. Only four vaccine pairs matched on both year and resolution.',
           size=10.5,color=INK)
    f.text(.06,.064,'Orange points replace the A–B loop with intact-Fab surface patches. No X-ray gap set fell entirely inside a decoy.',
           size=10.5,color=MUTED)
    f.text(.06,.032,'The fixed EM arm alone contributes the 50.00% and 41.30% composite scores. The 70% threshold does not apply to the last row.',
           size=10.5,color=MUTED)
    f.savefig(D/'figures/02_controls.png',dpi=300)

def movie(rows):
    f=canvas(12.8,7.2,120)
    heading(f,'HUMAN IgG1     /     COORDINATE COVERAGE','Two patterns of missing coordinates','Each colored mark is a missing Cα in an incomplete model. Dotted lines enclose antibody positions 14–22.')
    ax=[f.add_axes([.065+.48*j,.222,.406,.43]) for j in range(2)]
    title=f.text(.065,.711,'',size=13,color=INK,weight='bold')
    values=[f.text(x,.112,'',size=13,weight='bold',color=c) for x,c in [(.065,XCOL),(.545,EMCOL)]]
    f.text(.065,.047,'Positions 1–98 of UniProt P01857. Rows are ordered by missing count. No intermediate structures are inferred.',size=11,color=MUTED)
    h,w=int(f.bbox.height),int(f.bbox.width)
    enc=ff.write_frames(str(D/'animations/animation.mp4'),(w,h),fps=20,codec='libx264',quality=8,macro_block_size=16,output_params=['-movflags','+faststart'])
    enc.send(None)
    for panel,group in parts(rows).items():
        title.set_text('01    Vaccine complexes' if panel=='vaccine' else '02    External antibody panel')
        imgs=[]
        series=[]
        mats=[]
        for j,m in enumerate(['X','EM']):
            ax[j].clear()
            sample=ordered(group,m)
            mat=raster(sample)
            stripes(ax[j],mat,m)
            series.append(sample)
            mats.append(mat)
            imgs.append(ax[j].images[0])
        previous=None
        for t in range(100):
            sizes=[min(len(s),1+int(t*len(s)/57)) for s in series]
            if sizes!=previous:
                for j,k in enumerate(sizes):
                    a=mats[j].copy()
                    a[k:]=2
                    imgs[j].set_data(a)
                    n=sum(r['correct'] for r in series[j][:k])
                    values[j].set_text((f'X-ray     {n} / {k}   local gaps only' if j==0 else f'EM     {n} / {k}   missing ≥90 positions'))
                f.canvas.draw()
                frame=np.ascontiguousarray(np.asarray(f.canvas.buffer_rgba())[:,:,:3])
                previous=sizes
            enc.send(frame)
    enc.close()

def interactive(rr):
    groups={'Vaccine complexes':parts(rr)['vaccine'],'External panel':parts(rr)['external']}
    data={}
    for name,g in groups.items():
        data[name]={}
        for m in ['X','EM']:
            sub=ordered(g,m)
            if sub:data[name][m]=[r['missing'] for r in sub]
    totals={name:{k:sum(r['mode']==k for r in g) for k in ['X','EM']} for name,g in groups.items()}
    template="""<!doctype html>
<html lang="en"><head><meta charset="UTF-8"><meta name="viewport" content="width=device-width, initial-scale=1">
<title>A window on antibody model coverage</title>
<style>
*{box-sizing:border-box}body{background:white;color:#12243a;font:16px/1.5 system-ui,sans-serif;margin:0}
article{max-width:920px;margin:auto;padding:clamp(16px,4vw,38px)}header{font-size:.76em;letter-spacing:.14em;color:#216560;font-weight:bold}
h1{font-size:clamp(25px,4.5vw,40px);line-height:1.12;margin:12px 0}p{margin:10px 0 20px}strong{font-variant-numeric:tabular-nums}
section{display:flex;gap:16px;align-items:center;flex-wrap:wrap;border-top:1px solid #ccd8dd;padding-top:15px}
button,select{background:#f3f7f9;border:1px solid #afc0c8;border-radius:6px;color:inherit;padding:7px 10px;font:inherit}
label{font-size:14px}input{flex:1;min-width:110px;accent-color:#216560}
svg{width:100%;display:block}#read{display:flex;gap:18px;flex-wrap:wrap;align-items:center;margin-top:18px}
#read b{display:block;font-size:1.75em;font-variant-numeric:tabular-nums}
#read div{flex:1;min-width:140px}#read div:first-child{color:#ad4612}#read div:last-child{color:#126392}
footer{color:#476074;font-size:14px;border-top:1px solid #ccd8dd;padding-top:16px}
#tip{display:block;text-align:center;min-height:30px;font-size:14px}
@media(prefers-reduced-motion:reduce){*{animation:none!important;transition:none!important}}
</style></head>
<body><article><header>HUMAN IgG1 &nbsp; / &nbsp; STRUCTURAL IMMUNOLOGY</header>
<h1>Which coordinates are missing?</h1>
<p>Move the nine-position window. The X-ray count includes models with all gaps inside it. The EM count uses the fixed cutoff of 90 missing positions. The lines show the fraction missing each position among incomplete models. Positions 14–22 cover the CH1 A–B loop, SSKSTSGGT.</p>
<noscript>@@FALLBACK@@</noscript>
<section><label>Panel <select id="family"></select></label>
<label for="win">Window <strong id="range"></strong></label><input type="range" id="win" min="1" max="90" value="14">
<button type="button" id="reset">Return to 14–22</button></section>
<p id="complete" style="margin:16px 0 0;color:#476074"></p>\n<div id="read" aria-live="polite"></div>
<svg id="chart" viewBox="0 0 810 328" role="img" aria-label="Fraction of models missing a C alpha at each of the first 98 positions"></svg>
<output id="tip">Point at a position for the exact counts.</output>
<footer>Only incomplete models are plotted, one per antibody cluster. Among all 38 EM representatives missing at least 90 CH1 positions, no light-chain constant domain had more than two modeled Cα positions. A missing coordinate means a positive-occupancy Cα was absent in the deposited model. Complete coordinates alone cannot establish local map quality. Positions follow UniProt P01857. Small panels are descriptive.</footer>
</article>
<script>
const totals=@@TOTALS@@, raw=@@DATA@@, el=id=>document.getElementById(id), family=el("family"), win=el("win"), plot=el("chart");
const modes=["X","EM"],name={X:"X-ray",EM:"Electron microscopy"},color={X:"#ad4612",EM:"#126392"};
Object.keys(raw).forEach(k=>family.add(new Option(k,k)));
function draw(){
 const start=Number(win.value),d=raw[family.value],x=i=>62+7.36*(i-1),y=f=>266-f*222;
 const all=totals[family.value];
 el("tip").textContent="Point at a position for the exact counts.";
 el("complete").textContent="Complete models excluded from the chart   ·   "+modes.map(k=>{
 const n=all[k]-d[k].length;
 return name[k]+" "+n+"/"+all[k]+" ("+(100*n/all[k]).toFixed(1)+"%)";
 }).join("   ·   ");
 el("range").textContent=start+"–"+(start+8);
 el("read").innerHTML=modes.map(k=>{
 const a=d[k]||[],n=a.filter(r=>k==='X'?r.every(i=>i>=start && i<=start+8):r.length>=90).length;
 return '<div>'+name[k]+'<b>'+(a.length?n+" / "+a.length+" · "+(100*n/a.length).toFixed(1)+"%":"No models")+'</b><small>All models   '+n+' / '+all[k]+'  ·  '+(100*n/all[k]).toFixed(1)+'%</small></div>';
 }).join("");
 let svg='<g font-family="system-ui" font-size="15" fill="#476074"><rect x="'+(x(start)-3.68)+'" y="42" width="66.24" height="224" fill="#f5e6bd"/>';
 for(const p of [0,.25,.5,.75,1])svg+='<path stroke="#d5dfe3" d="M54 '+y(p)+'H785"/><text x="47" y="'+(y(p)+5)+'" text-anchor="end">'+p*100+'%</text>';
 for(const i of [1,10,20,30,40,50,60,70,80,90,98])svg+='<text text-anchor="middle" x="'+x(i)+'" y="288">'+i+'</text>';
 svg+='<text x="416" y="320" text-anchor="middle">Position in P01857</text><text x="54" y="24">Missing Cα per position</text>';
 const values=Array.from({length:98},(_,i)=>modes.map(k=>(d[k]||[]).filter(r=>r.includes(i+1)).length));
 modes.forEach((k,j)=>{if(d[k]) svg+='<polyline stroke="'+color[k]+'" stroke-width="3" fill="none" '+(j?'stroke-dasharray="7 4"':'')+' points="'+values.map((v,i)=>x(i+1)+','+y(v[j]/d[k].length)).join(' ')+'"/>';});
 plot.innerHTML=svg+'</g>';
 plot.onpointermove=e=>{const pt=new DOMPoint(e.clientX,e.clientY).matrixTransform(plot.getScreenCTM().inverse()),i=Math.round((pt.x-62)/7.36);
 if(i>=0&&i<98)el("tip").textContent="Position "+(i+1)+" · "+modes.map((k,j)=>d[k]?name[k]+" "+values[i][j]+"/"+d[k].length:"").filter(Boolean).join(" · ");};
}
win.oninput=family.onchange=draw;el("reset").onclick=()=>{win.value=14;draw()};draw();
</script></body></html>"""
    fallback='At 14–22 the conditional scores are 85.7% for vaccine complexes and 83.8% externally. Including complete models gives 69.5% and 56.1%, respectively.'
    (D/'animations/interactive.html').write_text(template.replace('@@TOTALS@@',json.dumps(totals)).replace('@@DATA@@',json.dumps(data)).replace('@@FALLBACK@@',fallback))

def document(rows,rr,stats,decoys,result):
    # The processed panel has no antigen sequence or contact coordinates.
    def public(r):
        a={k:v for k,v in r.items() if k!='vh'}
        a['variable_hashes']=[digest(s.encode()) for s in r['vh']]
        a['selected']=r['pdb'] in {x['pdb'] for x in rr}
        return a
    save('panel.json',[public(r) for r in rows])
    save('surface.json',decoys)
    stats['iedb']=result
    stats['software']={k:versions.version(k) for k in ['biopython','numpy','scipy','scikit-learn','matplotlib','requests','imageio-ffmpeg','Pillow']}
    stats['software'].update(python=platform.python_version(),gemmi=gemmi.__version__,ffmpeg=ff.get_ffmpeg_version())
    stats['machine']=dict(cpu_count=os.cpu_count(),architecture=platform.machine(),
                          cpu=next((x.split(':')[-1].strip() for x in (Path('/proc/cpuinfo').read_text().splitlines() if Path('/proc/cpuinfo').exists() else []) if 'model name' in x),platform.processor()))
    stats['elapsed_seconds']=time.perf_counter()-start
    save('metrics.json',stats)
    save('data_manifest.json',dict(retrieved='2026-12-20',raw=sources,
        catalog=dict(name='claude_conjectures_270.json',count=270,sha256='830ee261d75e19a70643e9977a160f000cc2d3035b5d391e44ad400f83aa4fb1'),
        processed={f:dict(records=n,sha256=digest((D/f).read_bytes())) for f,n in [('screen.json',len(json.loads((D/'screen.json').read_text())['discovery'])+len(json.loads((D/'screen.json').read_text())['external'])),('panel.json',len(rows)),('surface.json',len(decoys['patches']))]}))
    print('Runtime',stats['elapsed_seconds'])
    print(stats["machine"],stats["software"])
    print('IEDB',[(k,v['records'],len(v['papers']),len(v['pdb_ids']),v['measures']) for k,v in result.items()])


# Freeze both search frames. A live search is for auditing changes only.
DISCOVERY_IDS="""12AO 12ID 12IE 12IF 12IU 12IV 1BRV 1DLH 1EO8 1FRG 1FYT 1HGD 1HGE 1HGF 1HGG 1HGH 1HGI 1HGJ 
1HIL 1HIM 1HIN 1HXY 1IFH 1J8H 1KEN 1MQL 1PYW 1QFU 1QLF 1R4G 1R5I 1RUY 1RUZ 1RV0 1RVT 1SHA 
1TI8 1WBX 1ZTM 21BO 21BP 24KR 27RI 27UC 28DJ 2B9B 2CII 2G9H 2HMG 2HT5 2HTY 2HWZ 2IAD 2IPK 
2OJE 2VAB 2VE6 2VIR 2VIS 2VIT 2VIU 2XN9 33SD 39HQ 39HU 3FKU 3GBM 3GBN 3HMG 3IXT 3LZF 3MGO 
3MGT 3O41 3O45 3O4N 3O9J 3QHF 3QHZ 3QQ9 3QRG 3QWO 3RKI 3RRR 3RRT 3S4S 3SDY 3WHE 3ZTJ 3ZTN 
4C56 4DAG 4EDA 4EDB 4EEF 4F15 4FNK 4FP8 4FQH 4FQI 4FQJ 4FQK 4FQR 4FQV 4FQY 4GIP 4GMS 4GMT 
4GXU 4GXX 4HF5 4HFU 4HG4 4HKX 4HLZ 4HMG 4I5B 4JHA 4JHW 4JLR 4KVN 4LVH 4M4Y 4M5Y 4M5Z 4MC5 
4MHH 4MHI 4MHJ 4MMQ 4MMS 4MMT 4MMU 4MMV 4N9G 4NM4 4NM8 4NRJ 4NRK 4NRL 4O58 4O5I 4O5N 4PG9 
4PGB 4PGC 4PGD 4PGE 4PY7 4PY8 4QN5 4R8W 4UBD 4UNY 4UO1 4UO4 4WSG 4XNM 4XNQ 4XRC 4YJZ 4YK4 
4ZYK 4ZYP 5A3I 5C0R 5C0S 5CJQ 5CJS 5DUM 5DUP 5DUR 5DUT 5GJS 5GJT 5H94 5HMG 5IBL 5ITB 5J3D 
5JO4 5JQD 5JW3 5JW4 5K9K 5K9O 5K9Q 5KAN 5KAQ 5KV8 5TG8 5TG9 5TGO 5TGU 5TGV 5TH0 5TH1 5THB 
5THC 5THF 5TOJ 5TOK 5TP3 5TPN 5TY6 5U4R 5U68 5UDC 5UDD 5UDE 5UG0 5UGY 5UJZ 5UK0 5UK1 5UK2 
5UMN 5V2A 5VAG 5VTQ 5VTR 5VTU 5VTV 5VTW 5VTX 5VTY 5VTZ 5VU4 5W08 5W0D 5W23 5W24 5W42 5W6C 
5W6G 5WCA 5WCC 5WCD 5WKO 5WN9 5WNA 5WNB 5XHV 5XKU 5XRS 5XRT 5Y2L 5Y2M 5YMW 6A0Z 6A4K 6A67 
6APB 6APC 6APD 6B3M 6BLH 6BLI 6CK8 6CNV 6CNW 6CXC 6D0U 6D8W 6DC3 6DC4 6DC5 6DL8 6DLA 6DLB 
6E3H 6E4X 6E56 6FYS 6FYT 6FYU 6FYW 6GB5 6GB7 6HJP 6HJQ 6HKG 6II4 6II8 6II9 6IUT 6IUV 6JP7 
6JU0 6JWC 6MJZ 6ML8 6MLM 6MYA 6N41 6N5B 6N5D 6N5E 6NZ7 6OBZ 6OC3 6OCB 6OE4 6OE5 6ONA 6OSR 
6OUS 6P3R 6P3S 6PDX 6Q0E 6Q0H 6Q0I 6Q0L 6Q0O 6Q18 6Q19 6Q1A 6Q1E 6Q1G 6Q1J 6Q1K 6QN7 6QN8 
6QN9 6QNA 6R0E 6S3D 6UIG 6UR5 6URM 6UVO 6UYN 6VTW 6W16 6W52 6W5D 6WEX 6WEZ 6WF0 6WF1 6WHK 
6WIZ 6WJ1 6WRP 6WXL 6WZT 6XGC 6XPO 6XPQ 6XPR 6XPX 6XPY 6XPZ 6XQ0 6XQ2 6XQ4 6XSK 6XXV 7DKJ 
7FAH 7JIX 7JP4 7JPD 7K37 7K39 7K3A 7K3B 7KC1 7KEI 7KQG 7KQH 7KQI 7L0L 7LUC 7LUD 7LUE 7LVU 
7LVW 7MEM 7MFG 7MMN 7MPG 7SCN 7SCO 7SEM 7T3D 7T8W 7TJQ 7TL0 7TRH 7TRI 7TZ5 7U8J 7U8L 7U8M 
7UJA 7UMM 7UMN 7UR4 7WVD 7WVG 7WVI 7X6L 7X6O 7YHK 8CT6 8CW9 8D21 8DG8 8DG9 8DIM 8DIS 8DIU 
8DZW 8E2U 8EAY 8EBP 8EUQ 8F38 8F6X 8G5A 8G5B 8GHK 8GV4 8GV5 8GV6 8GV7 8IB1 8IUY 8IUZ 8IV0 
8JRU 8JRV 8KG5 8PJE 8PJF 8PJG 8T1G 8T7A 8T9Z 8TNL 8TOA 8TP2 8TP3 8TP4 8TP5 8TP6 8TP7 8TP9 
8TPA 8TQI 8TQK 8TW3 8TW4 8TW6 8TX3 8TXM 8TXP 8TXT 8TXU 8TY7 8U44 8UDG 8ULH 8ULJ 8ULK 8UME 
8UR5 8UR7 8US0 8UT3 8UT4 8UT5 8UT6 8UT7 8UT8 8UT9 8UWA 8UZC 8UZP 8V7O 8VEB 8VED 8VEE 8VEF 
8VQL 8VQM 8VQN 8VS7 8VS8 8VUE 8WSQ 8WZ3 8WZ4 8WZ5 8WZE 8YH2 8YH3 8YH5 8YH6 8ZDW 8ZYM 9AZR 
9AZT 9AZV 9B2M 9B2W 9B7G 9B7H 9B7I 9BDF 9BDG 9BT5 9BU6 9BU8 9C0U 9C0V 9C0X 9C22 9CB1 9CJY 
9CJZ 9CQA 9CQB 9CQD 9CU7 9DBX 9DIO 9DIP 9DIQ 9DM0 9DN2 9DO2 9DRU 9DS1 9DS2 9DWE 9DZQ 9E69 
9E6J 9EBC 9EI8 9EI9 9EKF 9F90 9F91 9FM1 9FM2 9HJ9 9HVW 9J5L 9JE3 9JNO 9L8Z 9LHO 9LLY 9MER 
9MEV 9MKN 9MML 9MMV 9MQ1 9MQ2 9MQ3 9MQ7 9MQ8 9MQ9 9MQA 9MQD 9MTF 9MTG 9MTH 9MTI 9MTJ 9MTK 
9MTL 9MTM 9N4E 9N4F 9N5Y 9N5Z 9N7Q 9N7S 9N7T 9N7V 9NH7 9NJ3 9NJ6 9NJ9 9NJA 9NR2 9NR5 9NRB 
9O8Q 9O8R 9O8S 9O8T 9OCD 9OD8 9OEB 9OEC 9OEZ 9OF9 9OI2 9OI3 9OM5 9ORE 9OS5 9OSS 9OST 9OSU 
9P9Q 9P9R 9P9S 9P9T 9PDX 9PDY 9PHD 9PHQ 9PHS 9PHT 9PIB 9PR3 9U74 9V0N 9V0P 9V0Q 9V0S 9V0T 
9V2O 9V2Q 9V2R 9VH4 9VH5 9VWE 9VWF 9WDP 9X5W 9X5X 9X5Y 9X5Z 9X60 9X61 9XSX 9XTH 9Y3X 9Y3Y 
9Y3Z 9Y40 9Y41 9YQ6 9YTS 9YWT 9ZB5 9ZTJ 9ZV0 9ZV1 9ZV4 9ZV9 9ZVH 9ZVL""".split()
EXTERNAL_IDS="""6NMU 7XJ9 7UTU 3MLU 6JBT 5SY8 6CDM 6UM5 4R4B 8TL3 7L77 9P97 4XC3 9YHQ 9YHT 2B4C 3TNM 7UHZ 
8FBW 4JO1 3Q1S 4BSV 5I1I 8U32 7Z4T 4RDQ 6N1V 8Z2E 8GC1 8ERR 9GGP 1CFQ 9HUD 3W13 4LSP 6MAR 
5CD5 6DB6 6LXI 7L79 2NY2 5CJX 4ZPT 4JZN 5GRJ 4JM2 9IUT 3OAU 1FSK 3BKJ 4RQQ 7URX 9DD8 5X08 
5MVZ 9W43 6IAP 6BF4 6N2X 9D98 5VYF 8KFA 8F0G 9D90 5IW3 1S5I 8ACI 9OCN 8H01 6CDE 9PAT 8YEI 
8C7J 6U6O 3TWC 6BFT 6SNE 3I9G 7YDS 6LKT 1N8Z 3P0V 6X98 6OGE 8R38 4LSQ 5K9J 8E8L 9Y90 3UJI 
8ONI 8H3M 8VIF 9BNL 9IB0 6Y97 5L7X 1RUR 6X9U 5TE7 8TJO 5CJO 6NMR 4YDI 7Y0W 6NNJ 9UK5 2P8P 
9T2B 6BGT 6ATT 8B7H 3DRQ 9BIO 3WSQ 4FZ8 7MNO 1RHH 7LKF 7M7G 3P0Y 9RII 1NJ0 4ONF 8VTP 5LGH 
9YII 6CXG 4JY6 1HH9 5E8E 4NHC 8RPB 6ULC 4D9L 7LS9 4OCW 9U04 4OLW 6Y90 4S1R 5BZD 9C2K 3BAE 
9IB1 1RUK 6E5P 7TFO 6LXJ 8TNU 1RUM 1U8I 9OJ9 3MLR 5CCK 5VPL 6NQD 8ZYE 2B1A 9LOY 8TVJ 3MLS 
4JB9 8E8Z 7DM1 7PC2 7RI1 9MI0 5WB9 6D2P 6AL5 3FN0 3MLW 3HI1 9D1W 3LEV 9D7H 2F58 8VUA 7LOK 
9DD9 3H3B 9T46 4IOF 7WWI 7KLC 8C0Y 7BEJ 6CT7 4HCR 9Z0S 7UVI 7MN8 8TV5 5WDF 5MP6 4OM0 4NRZ 
5VPG 5I8H 4XNY 6AVR 9JY2 2NY1 4OLV 6C5J 9JZQ 9T2C 9Q5H 7UI0 7WT7 4OSU 9B44 9DD6 8HC6 2FJF 
9Q0W 5UOE 6VBP 6VMJ 4FZE 1U91 8D01 7KF1 9YIB 1XF4 6B7Z 9GFF 7AMQ 1G9M 4LLD 8GAU 4LST 2FJH 
4OD3 5IFA 6MSY 8TNI 9O7H 4POZ 8TO7 3UJJ 5I8C 6VTT 6NM6 7R74 5TDN 8IPC 5IQ7 1U95 6CDP 6NB3 
4JAN 8H3N 5UY3 4JPV 1KEL 1NIZ 12TS 8ITU 6MPH 9B9J 5CEX 9WB3 6SND 9E7D 4LSU 4YDJ 1RZJ 6B3S 
3IDJ 4S1S 6ARU 9GOX 6Z7X 8TYC 8TM1 1RZI 7T76 8TJN 3TNN 8KEO 9PC6 1P7K 9PYH 7EW5 7T0G 7MNN 
2NY4 5U3O 1F58 2GJZ 3QEG 8GJE 4YO0 5T33 3EOB 9CQ4 5IQ9 8VGW 8FR6 8C7V 2PW1 9YBH 4JY4 1RUL 
9MSC 2HMI 6OEJ 1F90 4YNY 8GZZ 2AJ3 6MU3 1U6V 8YX1 7A3O 7TQU 3V4P 4NRY 4R26 3LEX 4ZXB 8VGV 
7KDD 6AVU 9EVZ 7N28 4JDT 1BOG 6O3L 4F58 4R4N 9DMF 3U1S 7V5K 6M58 9ZGA 6K0Y 4OT1 1FVC 2F5B 
7F7H 9GVN 6X9V 6OLP 3NGB 6Z7W 2GJJ 7K8X 6OPA 5I8E 8UF7 9VXL 6NB6 5BZW 6V4R 5T5N 4XMP 8K0C 
8DLS 5WT9 7LO6 9THL 4NGH 7WG3 1CFT 6ICC 4RIS 4TOY 4YC2 2XKN 6DCQ 1YYM 1NAK 8E6K 6VMK 1TJI 
3LEY 6WAQ 4ODH 6FAX 2J5L 1HH6 8P13 4XCF 37YD 2P8M 7WOQ 3MLX 1RZ7 9DD7 3QEH 9BTV 9MII 3EGS 
9D8Y 8GY5 9BF6 9YEM 6OZ4 7T73 8VUC 6E8V 5W3P 9BTL 9IND 2QHR 9T2A 8G9X 5ESZ 4R4H 6FY3 6AL4 
9MZ8 7N05 6W4M 8GPK 5GGR 9NAB 5XXY 9VX2 7UZA 9CQ7 4U6H 3IDI 5W3M 7N0U 7RI2 6NMS 8VTR 3P30 
2FX7 4G3Y 8D5C 4ONG 7UCE 7VNC 4JO2 9Q3S 4LAJ 3F58 5EA0 3C09 6HX4 6MYY 6XCM 8TL2 1RZF 6I8S 
9BOF 6U59 7L8A 6AL0 8VWE 8G4M 4CMH 9Q68 6XKR 5I1L 3MLY 5KJR 7L86 4HC1 7WLZ 4ORG 3IDM 9I5N 
5IES 3GIZ 6Z7Z 8TO9 4YDV 6O3J 8TMB 7TFN 6OSY 5F89 6X97 4OJF 9UVI 7Y0V 1RUA 7AMP 9THF 1NLD 
9O7D 5W3O 3GHB 7N0X 5IW6 6NMV 3W12 1RZ8 9DMB 9MZ7 6X96 2J4W 4NPY 5W4L 7DWT 2IPU 8TMA 5TDP 
3DRT 9EIT 1FPT 5IF0 7WWK 2B0S 4FFZ 2NXY 9GFG 1U8K 9P8X 9PY5 8C7M 2I9L 6VOR 2B1H 8VFU 9BDH 
4UAO 6VOS 1Q9K 4L5F 5OPY 6XRJ 5TDO 4HIJ 3U4E 7LKH 3SE9 7T75 7UZ8 3QYC 4OCR 8REK 3SE8 9IB3""".split()

def validation_candidates():
    screen_ids=DISCOVERY_IDS
    candidates=EXTERNAL_IDS
    assert len(set(screen_ids+candidates))==1202
    # Record original cached queries when available. On clean machines the
    # embedded IDs remain authoritative even if the archive has grown.
    if all((D/('q'+i+'.json')).exists() for i in [str(j) for j in range(11)]+['valid']):
        screen()
        ext_screen()
    with cf.ThreadPoolExecutor(6) as pool:
        for _ in pool.map(lambda i:len(raw(i)),screen_ids+candidates):pass
    discovery=[p for p in screen_ids if inspect_id(p)]
    assert len(discovery)==129 and len(screen_ids)==662, 'A raw record changed. Compare against the study manifest.'
    save('screen.json',dict(discovery=screen_ids,exact=discovery,external=candidates))
    return [p for p in candidates if inspect_id(p)]

VALID=validation_candidates()
print('external matches',len(VALID))
def generate():
    rows,rr,stats,decoys,result=pipeline()
    figures(rr,stats)
    interactive(rr)
    movie(rr)
    document(rows,rr,stats,decoys,result)
    from zipfile import ZipFile,ZIP_DEFLATED
    with ZipFile(D/'results.zip','w',compression=ZIP_DEFLATED) as z:
        for f in ['screen.json','panel.json','surface.json','metrics.json','data_manifest.json','figures/01_coverage.png','figures/02_controls.png','animations/animation.mp4','animations/interactive.html']:
            z.write(D/f,f)
        for key in ['01_coverage','02_controls']:
            img=Image.open(D/f'figures/{key}.png')
            print(key,img.size,img.info.get('dpi'))
            img.thumbnail((1070,850))
            img.save(D/f'{key}.png')
            z.write(D/f'{key}.png',key+'.png')
        reader=ff.read_frames(str(D/'animations/animation.mp4'),pix_fmt='rgb24')
        meta=next(reader)
        print(meta)
        n=0
        for j,frame in enumerate(reader):
            n+=1
            if j in [78,172]:
                img=Image.frombytes('RGB',meta['size'],frame)
                img.thumbnail((900,550))
                img.save(D/f'frame{j}.png')
                z.write(D/f'frame{j}.png',f'frame{j}.png')
        assert n==200
    print('zip', (D/'results.zip').stat().st_size)
if __name__=='__main__':
    generate()
