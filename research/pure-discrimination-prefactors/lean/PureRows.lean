module
public import PurePlan
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Tactic.NormNum

@[expose] public section
noncomputable section
namespace PurePrefactor
open scoped BigOperators InnerProductSpace Matrix
open Finset
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option maxHeartbeats 5000000
set_option maxRecDepth 4096
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySimpa false
set_option linter.unnecessarySeqFocus false

def realOne (a:ℝ):Hilbert 1:=WithLp.toLp 2 (fun _=>(a:ℂ))

lemma realOne_inner (a b:ℝ):⟪realOne a,realOne b⟫_ℂ=((a*b:ℝ):ℂ) := by
  rw [realOne,realOne,EuclideanSpace.inner_toLp_toLp]
  simp [dotProduct,Fin.sum_univ_one,Complex.star_def,Complex.ofReal_mul,mul_comm]

lemma realOne_norm_sq (a:ℝ):‖realOne a‖^2=a^2 := by
  apply Complex.ofReal_injective
  calc
    _=⟪realOne a,realOne a⟫_ℂ:=by rw [inner_self_eq_norm_sq_to_K,Complex.ofReal_pow];rfl
    _=((a*a:ℝ):ℂ):=realOne_inner a a
    _=_:=by rw [pow_two]

variable {m:ℕ}{Γ:Gram m}{p:Prior m}

/-- Construct the actual one-dimensional residual outcome vectors
from a real amplitude Gram factorization. The physical isometry
bridge applies to this construction, including a proper active span. -/
def realRows {I:Type*}[Fintype I](z:I→Fin m→ℝ)
    (h:∀ i j,((∑y,z y i*z y j:ℝ):ℂ)=weightedGram Γ p i j):
    WeightedStep Γ p where
  outcomes:=Fintype.card I
  dimension:=1
  vec y i:=realOne (z ((Fintype.equivFin I).symm y) i)
  gram i j:=by
    simp_rw [realOne_inner]
    rw [←Complex.ofReal_sum]
    have he:(∑y:Fin (Fintype.card I),
        z ((Fintype.equivFin I).symm y) i*z ((Fintype.equivFin I).symm y) j)=
        ∑y:I,z y i*z y j := by
      apply Fintype.sum_equiv (Fintype.equivFin I).symm
      intro y
      rfl
    rw [he,h i j]

lemma realRows_posterior {I:Type*}[Fintype I](z:I→Fin m→ℝ)
    (h:∀ i j,((∑y,z y i*z y j:ℝ):ℂ)=weightedGram Γ p i j)
    (y:I)(i:Fin m):
    posterior (realRows z h) (Fintype.equivFin I y) i=(z y i)^2 := by
  unfold posterior
  change ‖realOne (z ((Fintype.equivFin I).symm (Fintype.equivFin I y)) i)‖^2=_
  rw [Equiv.symm_apply_apply,realOne_norm_sq]

lemma realRows_sum {I:Type*}[Fintype I](z:I→Fin m→ℝ)
    (h:∀ i j,((∑y,z y i*z y j:ℝ):ℂ)=weightedGram Γ p i j)
    (φ:Prior m→ℝ):
    (∑y:Fin (realRows z h).outcomes,φ (posterior (realRows z h) y))=
        ∑y:I,φ (fun i=>(z y i)^2) := by
  change (∑y:Fin (Fintype.card I),φ (posterior (realRows z h) y))=_
  apply Fintype.sum_equiv (Fintype.equivFin I).symm
  intro y
  congr 1
  funext i
  have hh:=realRows_posterior z h ((Fintype.equivFin I).symm y) i
  simpa using hh

def TwoSupported (p:Prior m)(i j:Fin m):Prop := ∀k,k≠i→k≠j→p k=0

lemma zero_prior_mass_of_two (p:Prior m)(i j:Fin m)(hij:i≠j)
    (hs:TwoSupported p i j):
    mass p=p i+p j := by
  unfold mass
  rw [←sum_erase_add _ _ (mem_univ i)]
  have hmem:j∈(univ:Finset (Fin m)).erase i:=mem_erase.mpr ⟨hij.symm,mem_univ j⟩
  rw [sum_eq_single j]
  · ring
  · intro k hk hkj
    exact hs k (ne_of_mem_erase hk) hkj
  · intro h;exact False.elim (h hmem)

lemma pairTotal_two {p:Prior m}{i j:Fin m}(hij:i≠j)(hs:TwoSupported p i j)
    (f:ℝ→ℝ→ℝ)(hf:∀a b,f a b=f b a)(hz:∀a,f a 0=0):
    pairTotal (fun a b=>f (p a) (p b))=f (p i) (p j) := by
  rw [pairTotal_split (fun a b=>f (p a) (p b)) i (fun a b=>hf _ _)]
  have hmem:j∈(univ:Finset (Fin m)).erase i:=mem_erase.mpr ⟨hij.symm,mem_univ j⟩
  have h1:(∑k∈(univ:Finset (Fin m)).erase i,f (p i) (p k))=f (p i) (p j) := by
    rw [sum_eq_single j]
    · intro k hk hkj;rw [hs k (ne_of_mem_erase hk) hkj,hz]
    · intro h;exact False.elim (h hmem)
  have h2:(∑a∈(univ:Finset (Fin m)).erase i,
      ∑b∈(univ:Finset (Fin m)).erase i,if a≠b then f (p a) (p b) else 0)=0 := by
    apply sum_eq_zero
    intro a ha
    apply sum_eq_zero
    intro b hb
    by_cases hab:a≠b
    · rw [ite_eq_left hab]
      by_cases haj:a=j
      · have hbj:b≠j:=by omega
        rw [hs b (ne_of_mem_erase hb) hbj,hz]
      · rw [hs a (ne_of_mem_erase ha) haj,hf,hz]
    · simp [hab]
  rw [h1,h2,zero_div,add_zero]

lemma C_two {p:Prior m}{i j:Fin m}(hij:i≠j)(hs:TwoSupported p i j):
    C p=harm (p i) (p j) :=
  pairTotal_two hij hs harm harm_sym (fun a=>by simp [harm])
lemma G_two {p:Prior m}{i j:Fin m}(hij:i≠j)(hs:TwoSupported p i j):
    G p=fourth (p i) (p j) :=
  pairTotal_two hij hs fourth fourth_sym (fun a=>by simp [fourth])

-- An oriented pair first measurement: the reverse pair is the other
-- row, so each pair receives two rows without further indexing.
def pairAmp {m:ℕ}(x y:ℝ)(a b i:Fin m):ℝ :=
  if a=b then 0 else if i=a then x else if i=b then -y else 0

lemma pairAmp_diag {m:ℕ}(x y:ℝ)(a b i:Fin m):
    pairAmp x y a b i*pairAmp x y a b i=
      (if a=i ∧ b≠i then x^2 else 0)+(if b=i ∧ a≠i then y^2 else 0) := by
  by_cases hab:a=b
  · subst b
    by_cases h:a=i <;> simp [pairAmp,h]
  · by_cases hi:i=a
    · subst a
      simp [pairAmp,hab,Ne.symm hab,pow_two]
    · by_cases hj:i=b
      · subst b
        simp [pairAmp,hab,hi,Ne.symm hi,pow_two]
      · simp [pairAmp,hab,hi,hj,Ne.symm hi,Ne.symm hj]

lemma pairAmp_offdiag {m:ℕ}(x y:ℝ)(a b i j:Fin m)(hij:i≠j):
    pairAmp x y a b i*pairAmp x y a b j=
      (if a=i ∧ b=j then -x*y else 0)+(if a=j ∧ b=i then -x*y else 0) := by
  by_cases hab:a=b
  · subst b
    by_cases h:a=i
    · subst a;simp [pairAmp,hij,Ne.symm hij]
    · simp [pairAmp,h]
  · by_cases hi:i=a
    · subst a
      by_cases hj:j=b
      · subst b;simp [pairAmp,hij,Ne.symm hij] <;> ring
      · simp [pairAmp,hab,hij,Ne.symm hij,hj,Ne.symm hj]
    · by_cases hib:i=b
      · subst b
        by_cases hj:j=a
        · subst a;simp [pairAmp,hij,Ne.symm hij] <;> ring
        · simp [pairAmp,hab,hi,Ne.symm hi,hij,Ne.symm hij,hj,Ne.symm hj]
      · simp [pairAmp,hab,hi,hib,Ne.symm hi,Ne.symm hib]

lemma sum_ne_const (i:Fin m)(c:ℝ):
    (∑j:Fin m,if j≠i then c else 0)=((m-1:ℕ):ℝ)*c := by
  rw [←sum_erase_add _ _ (mem_univ i)]
  simp only [ne_eq,eq_self,not_true_eq_false,ite_false,add_zero]
  have h:(∑j∈(univ:Finset (Fin m)).erase i,if j≠i then c else 0)=
      ∑j∈(univ:Finset (Fin m)).erase i,c:=by
    apply sum_congr rfl
    intro j hj
    rw [ite_eq_left (ne_of_mem_erase hj)]
  rw [h,sum_const,card_erase_of_mem (mem_univ i),card_univ,Fintype.card_fin,nsmul_eq_mul]

lemma sum_two_index_single {m:ℕ}(i j:Fin m)(c:ℝ):
    (∑a:Fin m,∑b:Fin m,if a=i∧b=j then c else 0)=c := by
  rw [sum_eq_single i]
  · simp
  · intro a ha h;simp [h]
  · simp

lemma sum_pairAmp_diag {m:ℕ}(x y:ℝ)(i:Fin m):
    (∑a:Fin m,∑b:Fin m,pairAmp x y a b i*pairAmp x y a b i)=
      ((m-1:ℕ):ℝ)*(x^2+y^2) := by
  simp_rw [pairAmp_diag,sum_add_distrib]
  have h1:(∑a:Fin m,∑b:Fin m,if a=i∧b≠i then x^2 else 0)=
      ((m-1:ℕ):ℝ)*x^2 := by
    rw [sum_eq_single i]
    · simp only [true_and]
      exact sum_ne_const i _
    · intro a ha hai;simp [hai]
    · simp
  have h2:(∑a:Fin m,∑b:Fin m,if b=i∧a≠i then y^2 else 0)=
      ((m-1:ℕ):ℝ)*y^2 := by
    rw [sum_comm,sum_eq_single i]
    · simp only [true_and]
      exact sum_ne_const i _
    · intro b hb hbi;simp [hbi]
    · simp
  rw [h1,h2]
  ring

lemma sum_pairAmp_offdiag {m:ℕ}(x y:ℝ)(i j:Fin m)(hij:i≠j):
    (∑a:Fin m,∑b:Fin m,pairAmp x y a b i*pairAmp x y a b j)= -2*x*y := by
  simp_rw [pairAmp_offdiag x y _ _ i j hij,sum_add_distrib,sum_two_index_single]
  ring

lemma exists_pair_xy {r k:ℝ}(hr:0<r)(hk:0<k)(hle:r≤k):
    ∃x y:ℝ,0<x ∧ 0<y ∧ x^2+y^2=k ∧ 2*x*y=r := by
  have h0:0≤k^2-r^2:=by nlinarith [mul_nonneg (sub_nonneg.mpr hle) (show 0≤k+r by positivity)]
  let s:=Real.sqrt (k^2-r^2)
  have hs:0≤s:=Real.sqrt_nonneg _
  have hs2:s^2=k^2-r^2:=Real.sq_sqrt h0
  have hsk:s<k:=by
    apply (sq_lt_sq₀ hs hk.le).mp
    nlinarith [sq_pos_of_pos hr]
  let x:=Real.sqrt ((k+s)/2)
  let y:=Real.sqrt ((k-s)/2)
  have hx:0<x:=Real.sqrt_pos.mpr (by linarith)
  have hy:0<y:=Real.sqrt_pos.mpr (by linarith)
  have hx2:x^2=(k+s)/2:=Real.sq_sqrt (by linarith)
  have hy2:y^2=(k-s)/2:=Real.sq_sqrt (by linarith)
  have hxy:(2*x*y)^2=r^2:=by
    calc
      _=4*x^2*y^2:=by ring
      _=r^2:=by rw [hx2,hy2];nlinarith only [hs2]
  exact ⟨x,y,hx,hy,by linarith,(sq_eq_sq₀ (by positivity) hr.le).mp hxy⟩

#print axioms realRows
#print axioms pairTotal_two
#print axioms exists_pair_xy
end PurePrefactor
end

