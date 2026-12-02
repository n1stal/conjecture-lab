from generate_reduced import *
OUT=Path("masked");OUT.mkdir(exist_ok=True)
def exportPacked(n,c,t,data,alpha=False,chunk=16):
    name='Mask'+str(n)+'C'+''.join(map(str,c)) if not alpha else 'MaskAllFive'
    bits=max(data.values()).bit_length()
    packed=sum(v<<(bits*i) for i,(w,v) in enumerate(sorted(data.items())))
    todo=[0]*(n-len(c))+list(c)
    def arr(l):return '['+','.join(map(str,l))+']'
    if alpha:
        func=f'alphaVal {bits} 0x{packed:x}'
        defs=[]
    else:
        buckets={}
        for w,v in data.items():
            mask=sum((d!=0)*(1<<i) for i,d in enumerate(w))
            code=sum(d*5**i for i,d in enumerate(x for x in w if x))
            buckets[code]=buckets.get(code,0)+(v<<(bits*mask))
        defs=[f'def buckets{name} : ℕ→ℕ']+[f'| {c} => 0x{v:x}' for c,v in sorted(buckets.items())]+['| _ => 0']
        func=f'maskVal {bits} buckets{name}'
    lines=["import PackedCheck","namespace Pancake","set_option maxRecDepth 1000000","set_option maxHeartbeats 0",*defs,f"def val{name} : List (Fin 5) → ℕ := {func}"]
    checks=[]
    def make(pref,remaining):
        nm='check'+name+('P'+''.join(map(str,pref)) if pref else '')
        if alpha:expr=f"checkAlphaPacked {n} {int(S*t)} val{name} {n-len(pref)} {arr(pref[::-1])}"
        else:expr=f"checkPacked {n} {int(S*t)} val{name} {len(remaining)} {arr(remaining)} {arr(pref[::-1])}"
        N=4**(n-len(pref)) if alpha else math.factorial(len(remaining))//math.prod(math.factorial(remaining.count(i)) for i in range(5))
        if N<=chunk:checks.append(f"theorem {nm} : {expr}=true := by decide +kernel")
        else:
            subs=[]
            for d in ([1,2,3,4] if alpha else sorted(set(remaining))):
                rem=remaining.copy()
                if not alpha:rem.remove(d)
                subs.append(make(pref+[d],rem))
            es=' && '.join(x[0] for x in subs)
            checks.append(f"theorem {nm} : {expr}=true := by\n  change ({es} && true) = true\n  rw [{','.join(x[1] for x in subs)}]\n  rfl")
        return expr,nm
    _,check=make([],todo)
    lines+=checks
    if not alpha:lines+=[f"theorem verify{name} : checkPacked {n} {int(S*t)} val{name} {n} {arr(todo)} []=true := {check}"]
    else:lines+=[f"theorem verify{name} : checkAlphaPacked {n} {int(S*t)} val{name} {n} []=true := {check}"]
    lines += [f"#print axioms verify{name}","end Pancake"]
    (OUT/(name+'.lean')).write_text('\n'.join(lines)+'\n')
if __name__=='__main__':
    if len(sys.argv)>1 and sys.argv[1]=='all':
      D={}
      for c in itertools.combinations_with_replacement(range(1,5),5):
        D.update(vec(5,c,F(93,100)))
      exportPacked(5,(),F(93,100),D,alpha=True,chunk=16)
    else:
      n=int(sys.argv[1]);c=tuple(map(int,sys.argv[2]));t=F(int(sys.argv[3]),S)
      exportPacked(n,c,t,vec(n,c,t),chunk=16)
