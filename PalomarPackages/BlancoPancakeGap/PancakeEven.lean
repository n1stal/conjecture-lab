module

public import PancakeGapSpec

@[expose] public section

-- These seven options govern style-only diagnostics, not kernel or axiom checking.
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unnecessarySimpa false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.unreachableTactic false
set_option linter.style.haveILetI false

namespace Pancake
open scoped BigOperators ComplexConjugate
open Finset Complex
noncomputable section
variable {n m l:ℕ}

theorem chargeSum_map (f:ZMod m→+ZMod l) (r:Fin n→ZMod m) (p:Perm n) (k:Fin n) :
    chargeSum (fun i=>f (r i)) p k=f (chargeSum r p k) := by
  unfold chargeSum
  rw [map_sum]
  apply sum_congr rfl
  intro i hi
  split_ifs <;> simp

theorem chargeSum_positions (r:Fin n→ZMod m) (p:Perm n) (k:Fin n) :
    chargeSum r p k=∑ j:Fin n,if j.val≤k.val then r (p.symm j) else 0 := by
  unfold chargeSum
  apply Fintype.sum_equiv p
  intro i
  simp

/-- If all prefix sums vanish, every label charge vanishes (finite
difference of adjacent prefix sums). -/
theorem chargeSum_all_zero (r:Fin n→ZMod m) (p:Perm n)
    (h:∀k:Fin n,chargeSum r p k=0) : r=0 := by
  funext i
  let k:=p i
  have hk:=h k
  rw [chargeSum_positions] at hk
  by_cases hz:k.val=0
  · have hs : (∑ j:Fin n,if j.val≤k.val then r (p.symm j) else 0)=r (p.symm k) := by
      have he (j:Fin n):j.val≤k.val↔j=k:=by
        constructor
        · intro hj;apply Fin.ext;omega
        · intro hj;subst j;exact le_rfl
      simp_rw [he,sum_ite_eq',mem_univ,ite_true]
    rw [hs] at hk
    simpa [k] using hk
  · let j:Fin n:=⟨k.val-1,by have:=k.isLt;omega⟩
    have hj:=h j
    rw [chargeSum_positions] at hj
    have hsplit : (∑ a:Fin n,if a.val≤k.val then r (p.symm a) else 0)=
        (∑ a:Fin n,if a.val≤j.val then r (p.symm a) else 0)+r (p.symm k) := by
      have ht (a:Fin n) :
          (if a.val≤k.val then r (p.symm a) else 0)=
            (if a.val≤j.val then r (p.symm a) else 0)+(if a=k then r (p.symm k) else 0) := by
        have hval:j.val=k.val-1:=rfl
        by_cases ha:a=k
        · subst a
          have hne:¬k.val≤j.val:=by omega
          simp [hne]
        · have hne:a.val≠k.val:=fun he=>ha (Fin.ext he)
          have he:a.val≤k.val↔a.val≤j.val:=by omega
          by_cases hc:a.val≤k.val
          · rw [ite_eq_left hc,ite_eq_left (he.mp hc),ite_eq_right ha,add_zero]
          · rw [ite_eq_right hc,ite_eq_right (fun hd=>hc (he.mpr hd)),ite_eq_right ha,zero_add]
      simp_rw [ht,sum_add_distrib,sum_ite_eq',mem_univ,ite_true]
    rw [hsplit,hj,zero_add] at hk
    simpa [k] using hk

def embedTwo4 : ZMod 2→+ZMod 4 where
  toFun x:=if x=0 then 0 else 2
  map_zero':=rfl
  map_add' x y:=by
    have h:∀x y:ZMod 2,(if x+y=0 then (0:ZMod 4) else 2)=
      (if x=0 then 0 else 2)+(if y=0 then 0 else 2):=by decide
    exact h x y

def parity4 : ZMod 4→+ZMod 2 := (ZMod.castHom (by decide:2∣4) (ZMod 2)).toAddMonoidHom

theorem parity4_zero (a:ZMod 4) : parity4 a=0↔a=0∨a=2 := by
  have h:∀a:ZMod 4,parity4 a=0↔a=0∨a=2:=by decide
  exact h a

theorem embedTwo4_inj : Function.Injective embedTwo4 := by
  have h:∀a b:ZMod 2,embedTwo4 a=embedTwo4 b→a=b:=by decide
  exact h

theorem root4_two : root (2:ZMod 4)=(-1:ℂ) := by
  have h22:(2:ZMod 4)+2=0:=by decide
  have hs:root (2:ZMod 4)*root (2:ZMod 4)=1:=by rw [←root_add,h22,root_zero]
  have hn:root (2:ZMod 4)≠1:=by
    intro h
    exact (by decide:(2:ZMod 4)≠0) ((root_eq_one_iff _).mp h)
  have hp:(root (2:ZMod 4)-1)*(root (2:ZMod 4)+1)=0:=by linear_combination hs
  exact eq_neg_of_add_eq_zero_left ((mul_eq_zero.mp hp).resolve_left (sub_ne_zero.mpr hn))

theorem root4_odd_re (a:ZMod 4) (h:parity4 a≠0) : (root a).re=0 := by
  have ha:a=1∨a=3:=by
    have h' : ∀ a:ZMod 4,parity4 a≠0→a=1∨a=3:=by decide
    exact h' a h
  have h11:(1:ZMod 4)+1=2:=by decide
  have hs:root (1:ZMod 4)*root (1:ZMod 4)=(-1:ℂ):=by rw [←root_add,h11,root4_two]
  have hre:=congrArg Complex.re hs
  have him:=congrArg Complex.im hs
  simp [Complex.mul_re] at hre
  simp [Complex.mul_im] at him
  have hzero:(root (1:ZMod 4)).re=0:=by
    by_contra hn
    have hi:(root (1:ZMod 4)).im=0:=by
      have hmul:(root (1:ZMod 4)).re*(root (1:ZMod 4)).im=0:=by linarith
      exact (mul_eq_zero.mp hmul).resolve_left hn
    rw [hi,mul_zero,sub_zero] at hre
    nlinarith [sq_nonneg (root (1:ZMod 4)).re]
  rcases ha with ha|ha
  · simpa [ha] using hzero
  · rw [ha,show (3:ZMod 4)=-(1:ZMod 4) by decide,root_neg]
    simp [hzero]

theorem root_embedTwo4 (a:ZMod 2) : root (embedTwo4 a)=root a := by
  rcases color_cases 0 a with h|h
  · subst a
    simp
  · have ha:a=1:=by simpa using h
    subst a
    change root (embedTwo4 1)=root (1:ZMod 2)
    rw [show embedTwo4 1=2 by decide,root4_two,root_one_two]

theorem quad_to_burnt (r:Fin n→ZMod 2) (u:Perm n→ℂ) :
    sectorLap (fun i=>embedTwo4 (r i)) u=sectorLap r u := by
  funext p
  unfold sectorLap
  apply sum_congr rfl
  intro k hk
  rw [chargeSum_map,root_embedTwo4]

theorem four_sector_bound (r:Fin n→ZMod 4) (hr:r≠0) (hn:2≤n) (u:Perm n→ℂ) :
    beta2 n*posNorm u≤posEnergy r u := by
  by_cases hOdd:(fun i=>parity4 (r i))=0
  · let r2:Fin n→ZMod 2:=fun i=>if r i=2 then 1 else 0
    have hrmap:r=fun i=>embedTwo4 (r2 i):=by
      funext i
      have hi:parity4 (r i)=0:=congrFun hOdd i
      rcases (parity4_zero _).mp hi with h0|h2
      · change r i = embedTwo4 (if r i=2 then 1 else 0)
        rw [h0]
        decide
      · change r i = embedTwo4 (if r i=2 then 1 else 0)
        rw [h2]
        decide
    have hr2:r2≠0:=by
      intro h
      apply hr
      rw [hrmap,h]
      funext i
      simp
    have h:=sector_burnt_nonzero r2 hr2 (by omega) u
    rw [hrmap]
    unfold posEnergy at h ⊢
    rw [quad_to_burnt]
    exact h
  · have hpot:∀p:Perm n,1≤∑ k:Fin n,((1:ℝ)-|weight r p k|):=by
      intro p
      have hk:∃k:Fin n,parity4 (chargeSum r p k)≠0:=by
        by_contra hh
        push Not at hh
        apply hOdd
        apply chargeSum_all_zero (fun i=>parity4 (r i)) p
        intro k
        rw [chargeSum_map,hh]
      obtain ⟨k,hk⟩:=hk
      have h0:1-|weight r p k|=1:=by unfold weight;rw [root4_odd_re _ hk,abs_zero,sub_zero]
      calc
        1 = 1-|weight r p k| := h0.symm
        _ ≤ _ := single_le_sum (fun j _=>sub_nonneg.mpr (abs_weight_le_one r p j)) (mem_univ k)
    have h:=sector_bound_of_potential r 1 hpot u
    have hn0:0≤posNorm u:=by rw [posNorm_eq_normSq];exact sum_nonneg (fun _ _=>Complex.normSq_nonneg _)
    have hbeta:=beta2_lt_one hn
    exact le_trans (by nlinarith) h

theorem four_full_lower (n:ℕ) (hn:2≤n) :
    ∀ f:Deck 4 n→ℂ,deckMean f=0→beta2 n*deckNorm f≤deckEnergy f := by
  intro f hf
  apply deck_bound_of_sector_bound _ _ f hf
  intro r u hu
  by_cases hr:r=0
  · subst r
    have hm:=hu.resolve_left (by simp)
    have h:=unsigned_gap_all n u hm
    rw [unsignedEnergy_eq (m:=4)] at h
    have hN:0≤posNorm u:=by rw [posNorm_eq_normSq];exact sum_nonneg (fun _ _=>Complex.normSq_nonneg _)
    exact le_trans (by nlinarith [beta2_lt_one hn]) h
  · exact four_sector_bound r hr hn u

end
end Pancake

namespace Pancake
open scoped BigOperators ComplexConjugate
open Finset Complex
noncomputable section
variable {m:ℕ} [NeZero m]

theorem orderTwo_schreier_witness (n:ℕ) (hn:0<n) (r:ZMod m) (hr:r≠0)
    (hroot:(root r).re=(-1:ℝ)) :
    ∃ f:SchreierState m n→ℂ,schreierMean f=0∧0<schreierNorm f∧schreierEnergy f=beta2 n*schreierNorm f := by
  obtain ⟨v,hv,he⟩:=beta2_eigen_attains hn
  let w:Fin n→ℂ:=fun p=>v p.rev
  have hw:w≠0:=by
    intro h
    apply hv
    funext i
    have hi:=congrFun h i.rev
    simpa [w] using hi
  let f:=schreierChar r w
  refine ⟨f,schreierChar_mean_nonzero r hr _,schreierChar_norm_pos _ _ hw,?_⟩
  apply schreierEnergy_eigen
  funext s
  unfold f
  rw [schreierChar_lap,hroot]
  have h:=revOnePos_natural (-1) v s.1.rev
  rw [he] at h
  simp only [Fin.rev_rev] at h
  unfold schreierChar
  change root (r*s.2)*onePosLap (-1) w s.1=_
  rw [h]
  unfold w
  ring

theorem full_schreier_eq_of_lower_witness (n:ℕ) (hn:0<n) (t:ℝ)
    (hL:∀ f:Deck m n→ℂ,deckMean f=0→t*deckNorm f≤deckEnergy f)
    (hW:∃f:SchreierState m n→ℂ,schreierMean f=0∧0<schreierNorm f∧schreierEnergy f=t*schreierNorm f):
    normalizedFullGap m n=t∧normalizedSchreierGap m n=t := by
  obtain ⟨k,rfl⟩:=Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn)
  obtain ⟨f,hm,hN,hE⟩:=hW
  constructor
  · apply fullGap_eq_of_bounds _ hL
    let x:Fin (k+1):=0
    refine ⟨fun g=>f (project x g),?_,?_,?_⟩
    · rw [mean_pull_project,hm,mul_zero]
    · rw [norm_pull_project]
      exact mul_pos (by exact_mod_cast deckCard_pos m k) hN
    · rw [energy_pull_project,norm_pull_project,hE]
      ring
  · apply schreierGap_eq_of_bounds
    · exact schreier_bound_from_full _ hL
    · exact ⟨f,hm,hN,hE⟩

theorem four_gap_equality (n:ℕ) (hn:2≤n) :
    normalizedFullGap 4 n=beta2 n∧normalizedSchreierGap 4 n=beta2 n := by
  apply full_schreier_eq_of_lower_witness n (by omega) _
    (four_full_lower n hn)
  apply orderTwo_schreier_witness n (by omega) (2:ZMod 4) (by decide)
  rw [root4_two]
  simp

end
end Pancake
