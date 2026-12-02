from pathlib import Path
def code(chain,n):
 a=[]
 for i in range(5):a.append(n%5); n//=5
 ed=[(1,0),(2,0),(2,1),(3,1),(3,2),(4,2),(4,3)] if chain else [(1,0),(2,0),(2,1),(3,0),(3,1),(4,0),(4,1)]
 return sum((0 if a[i]<a[j] else 1 if a[i]==a[j] else 2)*3**e for e,(i,j) in enumerate(ed))
def codes(chain,start,length):
 return '{'+','.join(map(str,sorted(set(code(chain,n) for n in range(start,start+length)))))+'}'
def head(imports):
 return 'module\n'+''.join('public import '+m+'\n' for m in imports)+'@[expose] public section\nnamespace LWWFree\nopen Finset\nset_option maxHeartbeats 0\nset_option maxRecDepth 100000\n'
modules=[]
for chain in [False,True]:
 mode=str(chain).lower(); pref='chain' if chain else 'fan'
 for g in range(5):
  mod=f'FaceCert{pref.title()}{g}'
  modules.append(mod)
  s=head(['FaceBlock'])
  def emit(a,b):
   nonlocal_s=[]
   nm=f'{pref}Block{a}_{b}'
   start=a*125; length=(b-a)*125
   if b-a==1:
    nonlocal_s.append(f'theorem {nm} : profileBlock {mode} {start} {length} = {codes(chain,start,length)} := by decide\n')
   else:
    c=(a+b)//2
    ln,ltext=emit(a,c); rn,rtext=emit(c,b)
    nonlocal_s.extend([ltext,rtext])
    l=(c-a)*125; r=(b-c)*125
    nonlocal_s.append(f'theorem {nm} : profileBlock {mode} {start} {length} = {codes(chain,start,length)} := by\n  calc\n    _ = profileBlock {mode} {start} {l} ∪ profileBlock {mode} {c*125} {r} := profileBlock_split {mode} {start} {l} {r}\n    _ = _ := by rw [{ln},{rn}]; decide\n')
   return nm,''.join(nonlocal_s)
  nm,body=emit(g*5,g*5+5)
  s+=body+f'#print axioms {nm}\nend LWWFree\n'
  Path(mod+'.lean').write_text(s)
mod='FaceCertAll'
s=head(modules)
for chain in [False,True]:
 mode=str(chain).lower(); pref='chain' if chain else 'fan'
 def emit(a,b):
  nm=f'{pref}Block{5*a}_{5*b}'
  start=a*625; length=(b-a)*625
  if b-a==1:return nm,''
  c=(a+b)//2; ln,ltext=emit(a,c); rn,rtext=emit(c,b); l=(c-a)*625; r=(b-c)*625
  return nm,ltext+rtext+f'theorem {nm} : profileBlock {mode} {start} {length} = {codes(chain,start,length)} := by\n  calc\n    _ = profileBlock {mode} {start} {l} ∪ profileBlock {mode} {c*625} {r} := profileBlock_split {mode} {start} {l} {r}\n    _ = _ := by rw [{ln},{rn}]; decide\n'
 nm,body=emit(0,5)
 count=269 if chain else 277
 s+=body+f'theorem {pref}_profile_count : (profileSet {mode}).card={count} := by\n  rw [←code_card_eq,profileCodeSet_block,{nm}]\n  decide\n#print axioms {pref}_profile_count\n'
s+='end LWWFree\n'
Path(mod+'.lean').write_text(s)
Path('FACE-CERT-MODULES.txt').write_text('\n'.join(modules+[mod])+'\n')
