module
public import SourceModel
public import Mathlib.Algebra.BigOperators.Ring.Finset
@[expose] public section
namespace JiangPolyanskii
open Finset
open scoped BigOperators
variable {V:Type*} [Fintype V] [DecidableEq V]
variable (G:SimpleGraph V) [DecidableRel G.Adj]

def directedBoundary (S:Finset V) : ℝ :=
  ∑ u:V,∑ v:V, if G.Adj u v ∧ ((u∈S∧v∉S)∨(u∉S∧v∈S)) then 1 else 0

def Expands (h:ℝ) : Prop :=
  ∀ S:Finset V,2*S.card≤Fintype.card V → 2*h*(S.card:ℝ)≤directedBoundary G S

noncomputable def supportPos (f:V→ℝ) : Finset V := by
  classical
  exact univ.filter fun u=>0<f u

omit [DecidableEq V] in
lemma mem_supportPos {f:V→ℝ} {u:V} : u∈supportPos f ↔ 0<f u := by
  classical
  simp [supportPos]

noncomputable def variation (f:V→ℝ) : ℝ :=
  ∑u:V,∑v:V,if G.Adj u v then |f u-f v| else 0

noncomputable def dirEnergy (f:V→ℝ) : ℝ :=
  ∑u:V,∑v:V,if G.Adj u v then (f u-f v)^2 else 0

noncomputable def vecNorm (f:V→ℝ) : ℝ:=∑u:V,(f u)^2

lemma coarea_step (f:V→ℝ) (hf:∀ u,0≤f u) (S:Finset V)
    (hS:S=supportPos f) (m:ℝ) (_hm:0≤m) (hmS:∀u∈S,m≤f u) :
    let g:V→ℝ:=fun u=>if u∈S then f u-m else 0
    (∀u,0≤g u) ∧ (∑u:V,f u)=(∑u:V,g u)+m*(S.card:ℝ) ∧
    variation G f=variation G g+m*directedBoundary G S := by
  let g:V→ℝ:=fun u=>if u∈S then f u-m else 0
  have hzero : ∀ u∉S,f u=0:=by
    intro u hu
    rw [hS,mem_supportPos] at hu
    exact le_antisymm (le_of_not_gt hu) (hf u)
  have hg:∀u,0≤g u:=by
    intro u
    by_cases hu:u∈S
    · simp [g,hu,sub_nonneg.mpr (hmS u hu)]
    · simp [g,hu]
  refine ⟨hg,?_,?_⟩
  · have hpoint (u:V):f u=g u+(if u∈S then m else 0):=by
      by_cases hu:u∈S <;> simp [g,hu,hzero]
    have heq : (∑u:V,if u∈S then m else 0)=m*(S.card:ℝ) := by
      rw [←Finset.sum_filter]
      simp
      ring
    calc
      (∑u:V,f u) = ∑u:V,(g u+(if u∈S then m else 0)) := sum_congr rfl (fun u _=>hpoint u)
      _ = _ := by rw [Finset.sum_add_distrib,heq]
  · have hpoint (u v:V):
      |f u-f v|=|g u-g v|+(if (u∈S∧v∉S)∨(u∉S∧v∈S) then m else 0):=by
      by_cases hu:u∈S <;> by_cases hv:v∈S
      · simp only [g,hu,hv,ite_true,not_true_eq_false,and_false,false_or,false_and,ite_false,add_zero]
        congr 1
        ring
      · have hgu:0≤f u-m:=sub_nonneg.mpr (hmS u hu)
        simp [g,hu,hv,hzero v hv,abs_of_nonneg (hf u),abs_of_nonneg hgu]
      · have hgv:m-f v≤0:=sub_nonpos.mpr (hmS v hv)
        simp [g,hu,hv,hzero u hu,abs_of_nonneg (hf v),abs_of_nonpos hgv]
      · simp [g,hu,hv,hzero u hu,hzero v hv]
    unfold variation directedBoundary
    rw [mul_sum,←sum_add_distrib]
    apply sum_congr rfl
    intro u _
    rw [mul_sum,←sum_add_distrib]
    apply sum_congr rfl
    intro v _
    by_cases ha:G.Adj u v
    · by_cases hcross:(u∈S∧v∉S)∨(u∉S∧v∈S)
      · simpa [ha,hcross] using hpoint u v
      · simpa [ha,hcross] using hpoint u v
    · simp [ha]

/-- A finite coarea inequality with direct induction on the number of positive coordinates.
No integral or sorting library is used. -/
theorem coarea (h:ℝ) (_hh:0≤h) (he:Expands G h)
    (f:V→ℝ) (hf:∀u,0≤f u) (hs:2*(supportPos f).card≤Fintype.card V) :
    2*h*(∑u:V,f u)≤variation G f := by
  classical
  generalize hn:(supportPos f).card=n
  induction n using Nat.strong_induction_on generalizing f with
  | ind n ih =>
    let S:=supportPos f
    by_cases hS:S.Nonempty
    · let T:=S.image f
      have hT:T.Nonempty:=hS.image _
      let m:=T.min' hT
      have hm_mem:m∈T:=Finset.min'_mem _ _
      obtain ⟨u,hu,huEq⟩:=Finset.mem_image.mp hm_mem
      have hm:0<m:=huEq ▸ mem_supportPos.mp hu
      have hmS:∀v∈S,m≤f v:=by
        intro v hv
        exact Finset.min'_le _ _ (Finset.mem_image.mpr ⟨v,hv,rfl⟩)
      let g:V→ℝ:=fun u=>if u∈S then f u-m else 0
      obtain ⟨hg,hSum,hVar⟩:=coarea_step G f hf S rfl m hm.le hmS
      change (∀v,0≤g v) at hg
      change (∑v:V,f v)=(∑v:V,g v)+m*(S.card:ℝ) at hSum
      change variation G f=variation G g+m*directedBoundary G S at hVar
      have hsub:supportPos g⊆S:=by
        intro v hv
        by_contra hnot
        have hp:=mem_supportPos.mp hv
        simp [g,hnot] at hp
      have hlt:(supportPos g).card<S.card:=by
        apply Finset.card_lt_card
        apply Finset.ssubset_iff_subset_ne.mpr
        refine ⟨hsub,fun hEq=>?_⟩
        have hv:u∈supportPos g:=hEq.symm ▸ hu
        have hp:=mem_supportPos.mp hv
        simp [g,hu,huEq] at hp
      have hs':2*(supportPos g).card≤Fintype.card V:=by change 2*S.card≤Fintype.card V at hs;omega
      have hn':(supportPos g).card<n:=by change S.card=n at hn;omega
      have hI:=ih (supportPos g).card hn' g hg hs' rfl
      have hb:=he S hs
      rw [hSum,hVar]
      nlinarith only [hI,mul_le_mul_of_nonneg_left hb hm.le]
    · have hempty:S=∅:=Finset.not_nonempty_iff_eq_empty.mp hS
      have hf0:∀u,f u=0:=by
        intro u
        have hn:¬0<f u:=by
          intro hp
          have hm:u∈S:=mem_supportPos.mpr hp
          rw[hempty] at hm
          exact (Finset.notMem_empty u) hm
        exact le_antisymm (le_of_not_gt hn) (hf u)
      simp [variation,hf0]

#print axioms coarea
end JiangPolyanskii
