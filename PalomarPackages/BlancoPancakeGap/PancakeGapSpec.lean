module

public import PancakePotential
public import NaturalAttainment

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

instance : Fintype (SchreierState m n) := inferInstanceAs (Fintype (Fin n×ZMod m))

def schreierNorm (f:SchreierState m n→ℂ) : ℝ :=
  ∑ s:Fin n×ZMod m,Complex.normSq (f s)

def schreierMean (f:SchreierState m n→ℂ) : ℂ :=
  ∑ s:Fin n×ZMod m,f s

def schreierEnergy (f:SchreierState m n→ℂ) : ℝ :=
  (∑ s:Fin n×ZMod m,conj (f s)*schreierLap f s).re

def fullRayleighSet (m n:ℕ) [NeZero m] : Set ℝ :=
  {t | ∃ f:Deck m n→ℂ,deckMean f=0∧0<deckNorm f∧deckEnergy f/deckNorm f=t}

def schreierRayleighSet (m n:ℕ) [NeZero m] : Set ℝ :=
  {t | ∃ f:SchreierState m n→ℂ,schreierMean f=0∧0<schreierNorm f∧schreierEnergy f/schreierNorm f=t}

def normalizedFullGap (m n:ℕ) [NeZero m] : ℝ := sInf (fullRayleighSet m n)
def normalizedSchreierGap (m n:ℕ) [NeZero m] : ℝ := sInf (schreierRayleighSet m n)

theorem fullGap_eq_of_bounds (t:ℝ)
    (hL:∀f:Deck m n→ℂ,deckMean f=0→t*deckNorm f≤deckEnergy f)
    (hA:∃f:Deck m n→ℂ,deckMean f=0∧0<deckNorm f∧deckEnergy f=t*deckNorm f) :
    normalizedFullGap m n=t := by
  obtain ⟨f,hm,hn,he⟩:=hA
  have hmem:t∈fullRayleighSet m n:=⟨f,hm,hn,(div_eq_iff hn.ne').mpr he⟩
  have hb:BddBelow (fullRayleighSet m n):=⟨t,by
    intro l hl
    obtain ⟨g,gm,gn,ge⟩:=hl
    rw [←ge]
    exact (le_div_iff₀ gn).mpr (hL g gm)⟩
  unfold normalizedFullGap
  apply le_antisymm (csInf_le hb hmem)
  apply le_csInf ⟨t,hmem⟩
  intro l hl
  obtain ⟨g,gm,gn,ge⟩:=hl
  rw [←ge]
  exact (le_div_iff₀ gn).mpr (hL g gm)

theorem schreierGap_eq_of_bounds (t:ℝ)
    (hL:∀f:SchreierState m n→ℂ,schreierMean f=0→t*schreierNorm f≤schreierEnergy f)
    (hA:∃f:SchreierState m n→ℂ,schreierMean f=0∧0<schreierNorm f∧schreierEnergy f=t*schreierNorm f) :
    normalizedSchreierGap m n=t := by
  obtain ⟨f,hm,hn,he⟩:=hA
  have hmem:t∈schreierRayleighSet m n:=⟨f,hm,hn,(div_eq_iff hn.ne').mpr he⟩
  have hb:BddBelow (schreierRayleighSet m n):=⟨t,by
    intro l hl
    obtain ⟨g,gm,gn,ge⟩:=hl
    rw [←ge]
    exact (le_div_iff₀ gn).mpr (hL g gm)⟩
  unfold normalizedSchreierGap
  apply le_antisymm (csInf_le hb hmem)
  apply le_csInf ⟨t,hmem⟩
  intro l hl
  obtain ⟨g,gm,gn,ge⟩:=hl
  rw [←ge]
  exact (le_div_iff₀ gn).mpr (hL g gm)

/-- Every color-position fibre is exactly one smaller arbitrary colored deck. -/
def projectEquiv (x:Fin (n+1)) : Deck m (n+1)≃SchreierState m (n+1)×Deck m n where
  toFun g:=(project x g,deleteDeck g x)
  invFun p:=insertDeck p.2 x p.1.1 p.1.2
  left_inv g:=insert_deleteDeck g x
  right_inv p:=by
    rcases p with ⟨⟨i,c⟩,g⟩
    apply Prod.ext
    · simp [project]
      rfl
    · exact delete_insertDeck _ _ _ _

theorem sum_project {R:Type*} [AddCommMonoid R] (x:Fin (n+1)) (F:SchreierState m (n+1)→R) :
    (∑ g:Deck m (n+1),F (project x g))=Fintype.card (Deck m n) • ∑ s:Fin (n+1)×ZMod m,F s := by
  calc
    _=∑ p:SchreierState m (n+1)×Deck m n,F p.1 :=
      Fintype.sum_equiv (projectEquiv (m:=m) (n:=n) x) _ _ (by intro g; rfl)
    _=∑ s:Fin (n+1)×ZMod m,∑ g:Deck m n,F s:=Fintype.sum_prod_type _
    _=_:=by
      simp only [sum_const,card_univ]
      exact (map_sum (nsmulAddMonoidHom (Fintype.card (Deck m n))) F univ).symm

theorem deckNorm_sum (f:Deck m n→ℂ) : deckNorm f=∑ g:Deck m n,Complex.normSq (f g) := by
  unfold deckNorm deckInner
  rw [sum_deck_prod]
  simp only [Complex.re_sum]
  apply sum_congr rfl
  intro p hp
  apply sum_congr rfl
  intro c hc
  simp [Complex.normSq_apply,Complex.mul_re]

theorem deckEnergy_sum (f:Deck m n→ℂ) : deckEnergy f=(∑ g:Deck m n,conj (f g)*lap f g).re := by
  rw [sum_deck_prod]
  rfl

theorem deckMean_sum (f:Deck m n→ℂ):deckMean f=∑ g:Deck m n,f g := by rw [sum_deck_prod];rfl

theorem norm_pull_project (x:Fin (n+1)) (f:SchreierState m (n+1)→ℂ) :
    deckNorm (fun g=>f (project x g))=(Fintype.card (Deck m n):ℝ)*schreierNorm f := by
  rw [deckNorm_sum,sum_project x (fun s=>Complex.normSq (f s))]
  simp [schreierNorm,nsmul_eq_mul]

theorem mean_pull_project (x:Fin (n+1)) (f:SchreierState m (n+1)→ℂ) :
    deckMean (fun g=>f (project x g))=(Fintype.card (Deck m n):ℂ)*schreierMean f := by
  rw [deckMean_sum,sum_project x f]
  simp [schreierMean,nsmul_eq_mul]

theorem energy_pull_project (x:Fin (n+1)) (f:SchreierState m (n+1)→ℂ) :
    deckEnergy (fun g=>f (project x g))=(Fintype.card (Deck m n):ℝ)*schreierEnergy f := by
  rw [deckEnergy_sum]
  simp_rw [schreierPull_lap x f]
  rw [sum_project x (fun s=>conj (f s)*schreierLap f s)]
  simp [schreierEnergy,nsmul_eq_mul,Complex.mul_re]

theorem deckCard_pos (m n:ℕ) [NeZero m] : 0<Fintype.card (Deck m n) := by
  letI : Nonempty (Deck m n):=⟨⟨1,0⟩⟩
  exact Fintype.card_pos

theorem schreier_bound_from_full (t:ℝ)
    (hL:∀f:Deck m (n+1)→ℂ,deckMean f=0→t*deckNorm f≤deckEnergy f)
    (f:SchreierState m (n+1)→ℂ) (hm:schreierMean f=0) :
    t*schreierNorm f≤schreierEnergy f := by
  let x:Fin (n+1):=0
  have h:=hL (fun g=>f (project x g)) (by rw [mean_pull_project,hm,mul_zero])
  rw [norm_pull_project,energy_pull_project] at h
  have hp:0<(Fintype.card (Deck m n):ℝ):=by exact_mod_cast deckCard_pos m n
  by_contra hbad
  have he:=mul_lt_mul_of_pos_left (lt_of_not_ge hbad) hp
  nlinarith

theorem schreierChar_mean_nonzero (r:ZMod m) (hr:r≠0) (v:Fin n→ℂ) :
    schreierMean (schreierChar r v)=0 := by
  unfold schreierMean
  rw [Fintype.sum_prod_type (fun s:Fin n×ZMod m=>schreierChar r v s)]
  simp only [schreierChar]
  simp_rw [←sum_mul,sum_root_mul,ite_eq_right hr,zero_mul,sum_const_zero]

theorem schreierChar_norm_pos (r:ZMod m) (v:Fin n→ℂ) (hv:v≠0) :
    0<schreierNorm (schreierChar r v) := by
  unfold schreierNorm
  obtain ⟨i,hi⟩:∃i,v i≠0:=by
    by_contra h
    push Not at h
    exact hv (funext h)
  have hp:schreierChar r v (i,0)≠0:=by simpa [schreierChar] using hi
  exact sum_pos' (fun _ _=>Complex.normSq_nonneg _) ⟨(i,0),mem_univ _,Complex.normSq_pos.mpr hp⟩

theorem schreierEnergy_eigen (f:SchreierState m n→ℂ) (lam:ℝ)
    (he:schreierLap f=fun s=>(lam:ℂ)*f s) :
    schreierEnergy f=lam*schreierNorm f := by
  unfold schreierEnergy schreierNorm
  rw [he,Complex.re_sum,mul_sum]
  apply sum_congr rfl
  intro s hs
  simp [Complex.mul_re,Complex.normSq_apply]
  ring

theorem burnt_schreier_witness (n:ℕ) (hn:0<n) :
    ∃ f:SchreierState 2 n→ℂ,schreierMean f=0∧0<schreierNorm f∧schreierEnergy f=beta2 n*schreierNorm f := by
  obtain ⟨v,hv,he⟩:=beta2_eigen_attains hn
  let w:Fin n→ℂ:=fun p=>v p.rev
  have hw:w≠0:=by
    intro h
    apply hv
    funext i
    have hi:=congrFun h i.rev
    simpa [w] using hi
  let f:=schreierChar (1:ZMod 2) w
  refine ⟨f,schreierChar_mean_nonzero _ (by decide) _,schreierChar_norm_pos _ _ hw,?_⟩
  apply schreierEnergy_eigen
  funext s
  unfold f
  rw [schreierChar_lap,root_one_two_re]
  have h:=revOnePos_natural (-1) v s.1.rev
  rw [he] at h
  simp only [Fin.rev_rev] at h
  unfold schreierChar
  change root ((1:ZMod 2)*s.2)*onePosLap (-1) w s.1=_
  rw [h]
  unfold w
  ring

/-- Exact full and Schreier gap equality for every burnt pancake dimension. -/
theorem burnt_gap_equality (n:ℕ) (hn:0<n) :
    normalizedFullGap 2 n=beta2 n ∧ normalizedSchreierGap 2 n=beta2 n := by
  obtain ⟨k,rfl⟩:=Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn)
  have hL:=burnt_gap_lower (k+1) (by omega)
  obtain ⟨f,hm,hN,hE⟩:=burnt_schreier_witness (k+1) (by omega)
  constructor
  · apply fullGap_eq_of_bounds _ hL
    let x:Fin (k+1):=0
    refine ⟨fun g=>f (project x g),?_,?_,?_⟩
    · rw [mean_pull_project,hm,mul_zero]
    · rw [norm_pull_project]
      exact mul_pos (by exact_mod_cast deckCard_pos 2 k) hN
    · rw [energy_pull_project,norm_pull_project,hE]
      ring
  · apply schreierGap_eq_of_bounds
    · exact schreier_bound_from_full _ hL
    · exact ⟨f,hm,hN,hE⟩

end
end Pancake
