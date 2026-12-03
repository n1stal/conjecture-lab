#!/usr/bin/env python3
"""Use constant array functions and small row proof groups for the three exact
finite-field anchor rank certificates. Does not change any rows or inputs."""
from pathlib import Path
import re
L=Path(__file__).resolve().parent/'lean'
for k in ('s','a','h'):
    M='OrdExAnchor'+k.upper();p=L/(M+'.lean')
    s=p.read_text()
    if 'def ws' in s: continue
    n=207 if k=='h' else 180;g=23 if k=='h' else 18;m=n//g
    gname='g'+k
    w=re.search(r'  words:=!\[([\s\S]*?)\]\n  rows:=!',s)[1]
    rows=re.search(r'  rows:=!\[(.*?)\]\n',s)[1]
    inv=re.search(r'  inv:=!\[(.*?)\]\n',s)[1]
    h=s[:s.find('def anchor_')]
    h+=f'''def ws{k}(i:Fin {n}):SingleWord:=(#[{w}] : Array SingleWord).getD i.val ⟨⟨⟨0,0,0,0⟩,⟨0,0,0,0⟩⟩,(0,0)⟩
def rows{k}(i:Fin {n}):TernaryRank.Packed:=(#[{rows}] : Array TernaryRank.Packed).getD i.val (0,0)
def inv{k}(i:Fin {n}):TernaryRank.Packed:=(#[{inv}] : Array TernaryRank.Packed).getD i.val (0,0)
def aidx{k}(i:Fin {g})(j:Fin {m}):Fin {n}:=finProdFinEquiv (i,j)
def mat{k}(i j:Fin {n}):ℤ:={'anchorRowH' if k=='h' else 'anchorRow '+gname} (ws{k} i) j
'''
    (L/(M+'Data.lean')).write_text(h+'end OrdinaryExcess\n')
    mods=[]
    for start in range(0,g,3):
        u=f'{M}Check{start//3:02}';mods.append(u)
        ss='module\npublic import '+M+'Data\n@[expose] public section\nnamespace OrdinaryExcess\nset_option maxRecDepth 30000\nset_option maxHeartbeats 0\n'
        for t in range(start,min(g,start+3)):
            ss+=f'''theorem ck{k}{t:02}_t:∀j:Fin {m},singleCheck (ws{k} (aidx{k} {t} j)):=by decide +kernel
theorem ck{k}{t:02}_m:∀j:Fin {m},∀i:Fin {n},TernaryRank.val (rows{k} (aidx{k} {t} j)) i.val=(mat{k} (aidx{k} {t} j) i:ZMod 3):=by decide +kernel
theorem ck{k}{t:02}_i:∀j:Fin {m},TernaryRank.combine rows{k} (inv{k} (aidx{k} {t} j))=TernaryRank.unit (aidx{k} {t} j).val:=by decide +kernel
'''
        (L/(u+'.lean')).write_text(ss+'end OrdinaryExcess\n')
    ss='module\n'+''.join('public import '+u+'\n' for u in mods)+f'''@[expose] public section
namespace OrdinaryExcess
set_option maxRecDepth 30000
set_option maxHeartbeats 0
theorem span_{k}(P:Fin {n}→Prop)(H:∀i:Fin {g},∀j:Fin {m},P (aidx{k} i j)):∀x,P x:=by
  intro x
  obtain ⟨⟨i,j⟩,h⟩:=(finProdFinEquiv (m:={g}) (n:={m})).surjective x
  rw[←h]
  exact H i j
def anchor_{k} : {'AnchorCertH' if k=='h' else 'AnchorCert '+gname} where
  words:=ws{k}
  rows:=rows{k}
  inv:=inv{k}
  tight:=by
    apply span_{k}
    intro i
    fin_cases i
'''+''.join(f'    · exact ck{k}{t:02}_t\n'for t in range(g))+f'''  matchRows:=by
    unfold squareMatches
    apply span_{k}
    intro i
    fin_cases i
'''+''.join(f'    · exact ck{k}{t:02}_m\n'for t in range(g))+f'''  inverse:=by
    unfold squareInverse
    apply span_{k}
    intro i
    fin_cases i
'''+''.join(f'    · exact ck{k}{t:02}_i\n'for t in range(g))+'end OrdinaryExcess\n'
    p.write_text(ss)
    mods_file=L/'DATA-MODULES.txt';ms=mods_file.read_text().splitlines();i=ms.index(M);ms[i:i+1]=[M+'Data']+mods+[M];mods_file.write_text('\n'.join(ms)+'\n')
