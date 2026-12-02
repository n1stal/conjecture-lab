import re,sys
from pathlib import Path
for fn in sys.argv[1:]:
 p=Path(fn);s=p.read_text()
 patt=r'(^theorem (check\w+)\s*:\s*checkPacked (\d+) (\d+) (\w+) (\d+) (\[[0-9,]*\]) (\[[0-9,]*\])=true\s*:=\s*by\n)  change [^\n]*\n  rw \[([^\]]*)\]\n  rfl\n'
 def repl(m):
  hdr,name,n,t,val,fuel,todo,pref,kids=m.groups()
  digs=sorted(set(eval(todo))) # all entries sorted in original
  k=kids.split(',')
  assert len(k)==len(digs),(name,k,digs)
  out=hdr+'  rw [checkPacked]\n  apply List.all_eq_true.mpr\n  intro d hd\n  change d ∈ ('+str(digs).replace(' ','')+' : List (Fin 5)) at hd\n  simp only [List.mem_cons,List.not_mem_nil,or_false] at hd\n'
  if len(digs)==1:return out+'  subst d\n  exact '+k[0]+'\n'
  out+='  rcases hd with '+'|'.join('he'+str(i) for i in range(len(digs)))+'\n'
  for child in k:out+='  · subst d\n    exact '+child+'\n'
  return out
 ns,num=re.subn(patt,repl,s,flags=re.M)
 print(fn,num,flush=True);p.write_text(ns)
