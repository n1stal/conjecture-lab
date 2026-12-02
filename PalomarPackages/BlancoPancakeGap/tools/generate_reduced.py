import sys
from m5_bond_certificate import *
from pathlib import Path
import json
OUT=Path("reduced");OUT.mkdir(exist_ok=True)
def vec(n,c,t):
    ind,w=word_operator(n,c);N=ind.shape[1]
    def mv(x):return n*x-(w*x[ind]).sum(axis=0)/S
    if N==1:v=np.ones(1);lam=mv(v)[0]
    else:
        e,V=eigsh(LinearOperator((N,N),matvec=mv,dtype=float),k=1,which='SA',v0=np.ones(N),tol=1e-9,maxiter=1000)
        lam=e[0];v=np.abs(V[:,0])
    if lam<=t:return None
    for scale in [10**3,10**4,10**5,10**6,10**7,10**8,10**9]:
        V=np.maximum(1,np.rint(v/np.max(v)*scale)).astype(np.int64)
        res=(n*S-int(S*t))*V-(w*V[ind]).sum(axis=0)
        if np.min(res)>0:break
    else:raise Exception((n,c,t))
    keys=word_keys(n,c);P=5**np.arange(n,dtype=np.int64);words=(keys[:,None]//P[None,:])%5
    return {tuple(map(int,w)):int(v) for w,v in zip(words,V)}
def export(n,c,t,data,alpha=False):
    name='Small'+str(n)+'C'+''.join(map(str,c)) if not alpha else 'SmallAllFive'
    root={}
    for word, val in data.items():
        here=root
        for d in word[:-1]:here=here.setdefault(d,{})
        here[word[-1]]=val
    defs=[]
    def render(d,depth=0,pre=""):
        if isinstance(d,int):return f'(leaf {d})'
        if not d:return 'nil'
        body='(node '+' '.join(render(d.get(i,{}),depth+1,pre+str(i)) for i in range(5))+')'
        if depth in [2,4] and len(body)>150:
            subname='sub'+name+pre
            defs.append('def '+subname+' : WordTrie := '+body)
            return subname
        return body
    body=render(root)
    todo=[0]*(n-len(c))+list(c)
    lines=["import WordTrie","namespace Pancake","open WordTrie","set_option maxRecDepth 1000000","set_option maxHeartbeats 0"]+defs+[f"def tree{name} : WordTrie := {body}"]
    def arr(l):return '['+','.join(map(str,l))+']'
    checks=[]
    def make(pref,remaining):
        nm='check'+name+('P'+''.join(map(str,pref)) if pref else '')
        if alpha:
            expr=f"checkAlphabet {n} {int(S*t)} tree{name} {n-len(pref)} {arr(pref[::-1])}"
        else:
            expr=f"checkRest {n} {int(S*t)} tree{name} {len(remaining)} {arr(remaining)} {arr(pref[::-1])}"
        N=4**(n-len(pref)) if alpha else math.factorial(len(remaining))//math.prod(math.factorial(remaining.count(i)) for i in range(5))
        if N<=16:
            checks.append(f"theorem {nm} : {expr}=true := by decide +kernel")
        else:
            subs=[]
            for d in ([1,2,3,4] if alpha else sorted(set(remaining))):
                rem=remaining.copy()
                if not alpha:rem.remove(d)
                subs.append(make(pref+[d],rem))
            es=' && '.join(x[0] for x in subs)
            # all folds right and ends true
            checks.append(f"theorem {nm} : {expr}=true := by\n  change ({es} && true) = true\n  rw [{','.join(x[1] for x in subs)}]")
        return expr,nm
    _,check=make([],todo)
    lines += checks
    if not alpha:lines += [f"theorem verify{name} : verifyTrie {n} {int(S*t)} {arr(todo)} tree{name}=true := {check}"]
    else:lines += [f"theorem verify{name} : checkAlphabet {n} {int(S*t)} tree{name} {n} []=true := {check}"]
    lines += [f"#print axioms verify{name}","end Pancake"]
    (OUT/(name+'.lean')).write_text('\n'.join(lines)+'\n')
    return dict(name=name,n=n,c=c,t=int(S*t),count=len(data))
def excluded(n,c):
    # include both conjugate forms
    c=min(c,tuple(sorted(5-x for x in c)))
    return (len(c)==2 and sum(c)%5==0) or (n<=3 and c==(1,2)) or (n<=4 and c==(1,2,2)) or (n<=6 and c==(2,2,3)) or (n<=8 and c==(2,2,3,3))
if __name__=="__main__":
    high=F(955,1000)
    cases=[]
    plan={}
    for q in range(2,5):
        for c in itertools.combinations_with_replacement(range(1,5),q):
            if q==2 and sum(c)%5==0:continue
            cand=[]
            for n in range(q,17):
                if excluded(n,c):continue
                # a previous certificate at smaller n with sufficient threshold is valid
                t=beta_bounds(n)[1]
                if any(a["t"]>=int(S*t) for a in cand):continue
                data=vec(n,c,high)
                targ=high if data is not None else t
                if data is None:data=vec(n,c,t)
                assert data is not None,(n,c,t)
                case=export(n,c,targ,data);cases.append(case);cand.append(case);print(case,flush=True)
                if targ==high:break
            plan[str(c)]=cand
    D={}
    for c in itertools.combinations_with_replacement(range(1,5),5):
        data=vec(5,c,F(93,100))
        assert data is not None,c
        D.update(data)
    print(export(5,(),F(93,100),D,alpha=True))
    (OUT/'cases.json').write_text(json.dumps(cases))
    print("TOTAL",sum(x["count"] for x in cases)+len(D),flush=True)
