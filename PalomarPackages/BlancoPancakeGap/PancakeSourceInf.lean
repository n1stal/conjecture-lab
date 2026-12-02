module

public import PancakeSourceScale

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
variable {m n:ℕ} [modelNZ : NeZero m]

def sourceDeckEnergy (f:Deck m n→ℂ):ℝ:=(deckInner f (sourceFullLap f)).re

def sourceSchEnergy (f:SchreierState m n→ℂ):ℝ:=
  (∑s:Fin n×ZMod m,conj (f s)*sourceSchreierLap f s).re

theorem sourceDeckEnergy_scale (hm:2≤m) (f:Deck m n→ℂ):
    sourceDeckEnergy f=sourceFactor m*deckEnergy f:=by
  unfold sourceDeckEnergy deckEnergy deckInner
  simp_rw[source_full_lap_scale hm]
  rw[Complex.re_sum,Complex.re_sum,mul_sum]
  apply sum_congr rfl
  intro p hp
  rw[Complex.re_sum,Complex.re_sum,mul_sum]
  apply sum_congr rfl
  intro c hc
  simp[Complex.mul_re,Complex.mul_im]
  ring

theorem sourceSchEnergy_scale (hm:2≤m) (f:SchreierState m n→ℂ):
    sourceSchEnergy f=sourceFactor m*schreierEnergy f:=by
  unfold sourceSchEnergy schreierEnergy
  rw[Complex.re_sum,Complex.re_sum,mul_sum]
  apply sum_congr rfl
  intro p hp
  let z:SchreierState m n:=p
  change (conj (f z)*sourceSchreierLap f z).re=sourceFactor m*(conj (f z)*schreierLap f z).re
  rw[source_schreier_lap_scale hm]
  simp[Complex.mul_re,Complex.mul_im]
  ring

def sourceFullRayleigh (m n:ℕ) [modelNZ : NeZero m]:Set ℝ:=
  {t | ∃ f:Deck m n→ℂ,deckMean f=0∧0<deckNorm f∧sourceDeckEnergy f/deckNorm f=t}

def sourceSchRayleigh (m n:ℕ) [modelNZ : NeZero m]:Set ℝ:=
  {t | ∃ f:SchreierState m n→ℂ,schreierMean f=0∧0<schreierNorm f∧sourceSchEnergy f/schreierNorm f=t}

theorem sourceFullRayleigh_image (hm:2≤m):
    sourceFullRayleigh m n=(fun x:ℝ=>sourceFactor m*x) '' fullRayleighSet m n:=by
  ext t
  constructor
  · rintro ⟨f,hm',hN,hE⟩
    refine ⟨deckEnergy f/deckNorm f,⟨f,hm',hN,rfl⟩,?_⟩
    rw[←hE,sourceDeckEnergy_scale hm]
    ring
  · rintro ⟨x,⟨f,hm',hN,hE⟩,hx⟩
    refine ⟨f,hm',hN,?_⟩
    rw[sourceDeckEnergy_scale hm,mul_div_assoc,hE]
    exact hx

theorem sourceSchRayleigh_image (hm:2≤m):
    sourceSchRayleigh m n=(fun x:ℝ=>sourceFactor m*x) '' schreierRayleighSet m n:=by
  ext t
  constructor
  · rintro ⟨f,hm',hN,hE⟩
    refine ⟨schreierEnergy f/schreierNorm f,⟨f,hm',hN,rfl⟩,?_⟩
    rw[←hE,sourceSchEnergy_scale hm]
    ring
  · rintro ⟨x,⟨f,hm',hN,hE⟩,hx⟩
    refine ⟨f,hm',hN,?_⟩
    rw[sourceSchEnergy_scale hm,mul_div_assoc,hE]
    exact hx

theorem real_inf_scale (a:ℝ) (ha:0<a) (S:Set ℝ) (hS:S.Nonempty) (hb:BddBelow S):
    sInf ((fun x:ℝ=>a*x) '' S)=a*sInf S:=by
  have hI:((fun x:ℝ=>a*x) '' S).Nonempty:=hS.image _
  have hB:BddBelow ((fun x:ℝ=>a*x) '' S):=by
    obtain ⟨b,hb⟩:=hb
    refine ⟨a*b,?_⟩
    rintro _ ⟨x,hx,rfl⟩
    exact mul_le_mul_of_nonneg_left (hb hx) ha.le
  apply le_antisymm
  · have hdiv:sInf ((fun x:ℝ=>a*x) '' S)/a≤sInf S:=by
      apply le_csInf hS
      intro x hx
      apply (div_le_iff₀ ha).2
      rw[mul_comm x a]
      exact csInf_le hB ⟨x,hx,rfl⟩
    have hh:=(div_le_iff₀ ha).1 hdiv
    simpa [mul_comm] using hh
  · apply le_csInf hI
    rintro _ ⟨x,hx,rfl⟩
    exact mul_le_mul_of_nonneg_left (csInf_le hb hx) ha.le

theorem deckEnergy_nonneg_general (f:Deck m n→ℂ):0≤deckEnergy f:=by
  rw[deckEnergy_fourier]
  apply mul_nonneg (by positivity)
  apply sum_nonneg
  intro r hr
  apply le_trans _ (posEnergy_potential r (deckCoeff f r))
  apply sum_nonneg
  intro p hp
  apply sum_nonneg
  intro k hk
  exact mul_nonneg (sub_nonneg.mpr (abs_weight_le_one _ _ _)) (Complex.normSq_nonneg _)

theorem fullRayleigh_bdd:BddBelow (fullRayleighSet m n):=⟨0,by
  rintro _ ⟨f,hm,hN,rfl⟩
  exact div_nonneg (deckEnergy_nonneg_general f) hN.le⟩

theorem sourceRayleigh_scale_actual (hm:2≤m) (hn:0<n):
    sInf (sourceFullRayleigh m n)=sourceFullGap m n∧
    sInf (sourceSchRayleigh m n)=sourceSchreierGap m n:=by
  obtain ⟨k,rfl⟩:=Nat.exists_eq_succ_of_ne_zero hn.ne'
  have hr:(1:ZMod m)≠0:=by
    intro h
    have he:=congrArg ZMod.val h
    rw[ZMod.val_one'' (by omega),ZMod.val_zero] at he
    omega
  obtain ⟨f,hm',hN,hE⟩:=general_schreier_witness (m:=m) (k+1) (by omega) 1 hr
  let x:Fin (k+1):=0
  have hfN:0<deckNorm (fun g=>f (project x g)):=by
    rw[norm_pull_project]
    exact mul_pos (by exact_mod_cast deckCard_pos m k) hN
  have hfM:deckMean (fun g=>f (project x g))=0:=by rw[mean_pull_project,hm',mul_zero]
  have hFull:(fullRayleighSet m (k+1)).Nonempty:=⟨_,⟨fun g=>f (project x g),hfM,hfN,rfl⟩⟩
  have hSch:(schreierRayleighSet m (k+1)).Nonempty:=⟨_,⟨f,hm',hN,rfl⟩⟩
  have hSchB:BddBelow (schreierRayleighSet m (k+1)):=⟨0,by
    rintro _ ⟨f,hm,hN,rfl⟩
    apply div_nonneg _ hN.le
    have hh:=deckEnergy_nonneg_general (fun g:Deck m (k+1)=>f (project x g))
    rw[energy_pull_project] at hh
    have hp:0<(Fintype.card (Deck m k):ℝ):=by exact_mod_cast deckCard_pos m k
    by_contra he
    exact not_lt_of_ge hh (mul_neg_of_pos_of_neg hp (lt_of_not_ge he))⟩
  have hpos:0<sourceFactor m:=by unfold sourceFactor;split_ifs <;> norm_num
  constructor
  · simpa [sourceFullRayleigh_image hm,sourceFullGap,normalizedFullGap] using
      real_inf_scale (sourceFactor m) hpos (fullRayleighSet m (k+1)) hFull fullRayleigh_bdd
  · simpa [sourceSchRayleigh_image hm,sourceSchreierGap,normalizedSchreierGap] using
      real_inf_scale (sourceFactor m) hpos (schreierRayleighSet m (k+1)) hSch hSchB

#print axioms sourceRayleigh_scale_actual
end
end Pancake
