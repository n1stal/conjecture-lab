import json
c=json.load(open('five/special.json'))
def arr(p):return '['+','.join(map(str,p))+']'
def counts(p):return tuple(p.count(i) for i in range(1,5))
def code(p):
 a,b,c,d=counts(p);return a+6*b+36*c+216*d
codes=[code(x["c"]) for x in c]
s='''import FiniteDispatch
import WordPair
namespace Pancake
open scoped BigOperators
open Finset
noncomputable section
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def fiveCode (w:List (Fin 5)):ℕ:=w.count 1+6*w.count 2+36*w.count 3+216*w.count 4

theorem fiveCode_flip (k:ℕ) (w:List (Fin 5)):fiveCode (flipA k w)=fiveCode w:=by
  have hp:(flipA k w).Perm w:=flipL_perm w k
  unfold fiveCode
  rw[hp.count_eq 1,hp.count_eq 2,hp.count_eq 3,hp.count_eq 4]

def nonspecial5 (w:List(Fin 5)):Prop := fiveCode w ∉ '''
s+=arr(codes)+'\n\n'
s+='''instance (w:List (Fin 5)):Decidable (nonspecial5 w):=by unfold nonspecial5;infer_instance

def fivePotential (w:List (Fin 5)):ℕ:=((List.range 5).map fun k=>weightA (prefixA (k+1) w)).sum

'''
for a in range(1,5):
 for b in range(1,5):
  s+=f'''theorem potential{a}{b}: ∀ c d e:Fin 5,c≠0→d≠0→e≠0→nonspecial5 [{a},{b},c,d,e]→fivePotential [{a},{b},c,d,e]≤407000000:=by
  decide +kernel
'''
s+='''theorem potential_nonspecial (w:List (Fin 5)) (hw:w.length=5)(hNZ:∀d∈w,d≠0)(hNS:nonspecial5 w):
    fivePotential w≤407000000:=by
  obtain ⟨a,b,c,d,e,rfl⟩ : ∃ a b c d e:Fin 5,w=[a,b,c,d,e] := by
    cases w with
    | nil=>simp at hw
    | cons a w=>
      cases w with
      | nil=>simp at hw
      | cons b w=>
        cases w with
        | nil=>simp at hw
        | cons c w=>
          cases w with
          | nil=>simp at hw
          | cons d w=>
            cases w with
            | nil=>simp at hw
            | cons e w=>
              have he:w=[]:=by
                apply List.length_eq_zero_iff.mp
                simp at hw
                omega
              subst w
              exact ⟨a,b,c,d,e,rfl⟩
  have ha:a≠0:=hNZ _ (by simp)
  have hb:b≠0:=hNZ _ (by simp)
  have hc:c≠0:=hNZ _ (by simp)
  have hd:d≠0:=hNZ _ (by simp)
  have he:e≠0:=hNZ _ (by simp)
  have hs:∀z:Fin 5,z≠0→z=1∨z=2∨z=3∨z=4:=by decide
  rcases hs a ha with ha|ha|ha|ha <;> subst a <;>
    rcases hs b hb with hb|hb|hb|hb <;> subst b
'''
for a in range(1,5):
 for b in range(1,5):s+=f'  · exact potential{a}{b} c d e hc hd he hNS\n'
s+='\nstructure FiveCertBundle where\n'
for x in c:s+=f"  {x['name']} : WordCert 5 93000000 {arr(x['c'])}\n"
s+='\ndef allFiveVal (cert:FiveCertBundle) (w:List(Fin 5)):ℕ:=\n'
for x in c:s+=f"  if fiveCode w={code(x['c'])} then cert.{x['name']}.val w else\n"
s+='  1\n\n'
s+='''theorem allFive_rows (cert:FiveCertBundle) (w:List (Fin 5)) (hw:w.length=5)(hNZ:∀d∈w,d≠0):
    0<allFiveVal cert w ∧
    ((List.range 5).map fun k=>weightA (prefixA (k+1) w)*allFiveVal cert (flipA (k+1) w)).sum ≤
      (500000000-93000000)*allFiveVal cert w:=by
  have hA:w.count 1≤5:=by rw[←hw];exact List.count_le_length
  have hB:w.count 2≤5:=by rw[←hw];exact List.count_le_length
  have hC:w.count 3≤5:=by rw[←hw];exact List.count_le_length
  have hD:w.count 4≤5:=by rw[←hw];exact List.count_le_length
  have h0:w.count (0:Fin 5)=0:=List.count_eq_zero.mpr (fun h=>hNZ 0 h rfl)
'''
prev=[]
for i,x in enumerate(c):
 name=x['name'];n=code(x['c']);a,b,cc,d=counts(x['c'])
 s+=f'  by_cases h{i}:fiveCode w={n}\n  · have hh:=h{i}\n    unfold fiveCode at hh\n'
 for v,z in zip([a,b,cc,d],range(1,5)):s+=f'    have h{z}cnt:w.count ({z}:Fin 5)={v}:=by omega\n'
 s+=f'    have hp:w.Perm {arr(x["c"])}:=by\n      apply List.perm_iff_count.mpr\n      intro z\n      have hz:∀z:Fin 5,z=0∨z=1∨z=2∨z=3∨z=4:=by decide\n      rcases hz z with h|h|h|h|h <;> subst z <;> simp [h0,h1cnt,h2cnt,h3cnt,h4cnt]\n'
 hs=','.join(prev+[f'h{i}'])
 s+=f"    have hv:allFiveVal cert w=cert.{name}.val w:=by simp [allFiveVal,{hs}]\n"
 s+=f"    have hf (k:ℕ):allFiveVal cert (flipA k w)=cert.{name}.val (flipA k w):=by simp [allFiveVal,fiveCode_flip,{hs}]\n"
 s+=f"    rw[hv]\n    simp_rw[hf]\n    exact cert.{name}.correct w hw hp\n"
 prev.append(f'h{i}')
hs=','.join(prev)
s+=f'''  have hNS:nonspecial5 w:=by simp [nonspecial5,{hs}]
  have hv:allFiveVal cert w=1:=by simp [allFiveVal,{hs}]
  have hf (k:ℕ):allFiveVal cert (flipA k w)=1:=by simp [allFiveVal,fiveCode_flip,{hs}]
  rw[hv]
  simp_rw[hf,mul_one]
  exact ⟨by decide,potential_nonspecial w hw hNZ hNS⟩

theorem five_many_small_abs_from_bundle {{n:ℕ}}(cert:FiveCertBundle)(r:Fin n→ZMod 5)
    (hn:2≤n)(hN:n≤9)(hq:5≤nzCount5 r)(u:Perm n→ℝ):
    beta5 n*absPosNorm u≤absPosEnergy r u:=by
  have hh:=many_thin_bound r hq 93000000 (by decide) (allFiveVal cert) (allFive_rows cert) u
  have hb:=beta5_upper_table n hn (by omega)
  have hcast: (betaUpperN n:ℝ)≤(93000000:ℝ):=by exact_mod_cast betaUpperN_le_93 hn hN
  have hlt:beta5 n≤(93000000:ℝ)/100000000:=by linarith
  have hnorm:0≤absPosNorm u:=sum_nonneg (fun _ _=>sq_nonneg _)
  exact le_trans (mul_le_mul_of_nonneg_right hlt hnorm) hh

#print axioms five_many_small_abs_from_bundle
end
end Pancake
'''
s=s.replace('List(Fin','List (Fin')
open('FiveRows.lean','w').write(s)
