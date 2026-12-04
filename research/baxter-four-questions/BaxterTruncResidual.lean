module
public import BaxterSignedHom
public import Mathlib.Algebra.BigOperators.NatAntidiagonal

@[expose] public section
noncomputable section
namespace BaxterNLFT
open scoped BigOperators
set_option maxHeartbeats 4000000
set_option maxRecDepth 4096
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySimpa false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedSectionVars false

/-- All spectral orders in fact use the same anti-band. Products
with reflections do not double a one-sided bandwidth. -/
lemma homPos_band_fixed {X:Laurent}{D:ℕ}(hX:Band D X)(n:ℕ):AntiBand D (homPos X n) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    cases n with
    | zero => rw [homPos_zero];exact halfNeg_band hX
    | succ n =>
      rw [homPos_next]
      apply halfNeg_band
      apply support_sum_hom
      intro i hi
      exact antiBand_reflect_mul (ih i.val (by omega)) (ih (n-i.val) (by omega))

lemma homogeneous_band_fixed {X:Laurent}{D:ℕ}(hX:Band D X)(n:ℕ):AntiBand D (homogeneous X n) := by
  cases n with
  | zero => exact antiBand_one D
  | succ n => exact homPos_band_fixed hX n

lemma signedHom_band_fixed (s:Mode){X:Laurent}{D:ℕ}(hX:Band D X)(n:ℕ):
    AntiBand D (signedHom s X n) := by
  intro j hj
  apply homogeneous_band_fixed hX n j
  apply (mem_supp_iff _ _).mpr
  intro he
  have hn:=signedHom_coef_norm s X n j
  rw [he,norm_zero] at hn
  exact (mem_supp_iff _ _).mp hj (norm_eq_zero.mp hn)

lemma halfNeg_sum_hom {ι:Type*}(S:Finset ι)(p:ι→Laurent):
    halfNeg (∑ i∈S,p i)=∑ i∈S,halfNeg (p i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S hi ih => rw [Finset.sum_insert hi,halfNeg_add,ih,Finset.sum_insert hi]

def homTrunc (s:Mode)(X:Laurent)(k:ℕ):Laurent :=
  ∑ i∈Finset.range k,signedHom s X (i+1)

lemma homTrunc_band (s:Mode){X:Laurent}{D:ℕ}(hX:Band D X)(k:ℕ):AntiBand D (homTrunc s X k) := by
  unfold homTrunc
  apply support_sum_hom
  intro i hi
  exact signedHom_band_fixed s hX _

/-- Exact low triangle in a finite product, with the original
homogeneous order indices (i+1,j+1). -/
lemma rectangle_low_triangle (f g:ℕ→Laurent)(k:ℕ):
    (∑ i∈Finset.range k,∑ j∈Finset.range k,
      if i+j+1<k then f i*g j else 0) =
      ∑ n∈Finset.range (k-1),∑ i:Fin (n+1),f i.val*g (n-i.val) := by
  classical
  let P:Finset (ℕ×ℕ):=(Finset.range k).product (Finset.range k)
  let T:=P.filter (fun p=>p.1+p.2+1<k)
  let Q:=(Finset.range (k-1)).biUnion Finset.antidiagonal
  have he:T=Q:=by
    ext p
    constructor
    · intro hp
      have h:= (Finset.mem_filter.mp hp).2
      exact Finset.mem_biUnion.mpr ⟨p.1+p.2,Finset.mem_range.mpr (by omega),
        Finset.mem_antidiagonal.mpr rfl⟩
    · intro hp
      obtain ⟨n,hn,he'⟩:=Finset.mem_biUnion.mp hp
      have h:=Finset.mem_antidiagonal.mp he'
      have hk:=Finset.mem_range.mp hn
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by omega),
        Finset.mem_range.mpr (by omega)⟩,by omega⟩
  have hdis:(↑(Finset.range (k-1)):Set ℕ).PairwiseDisjoint Finset.antidiagonal := by
    intro i hi j hj hij
    apply Finset.disjoint_left.mpr
    intro p hp hq
    exact hij ((Finset.mem_antidiagonal.mp hp).symm.trans (Finset.mem_antidiagonal.mp hq))
  calc
    _ = ∑ p∈P,if p.1+p.2+1<k then f p.1*g p.2 else 0 := by
      unfold P
      exact (Finset.sum_product (Finset.range k) (Finset.range k)
        (fun p:ℕ×ℕ=>if p.1+p.2+1<k then f p.1*g p.2 else 0)).symm
    _ = ∑ p∈T,f p.1*g p.2 := by unfold T;rw [Finset.sum_filter]
    _ = ∑ p∈Q,f p.1*g p.2 := by rw [he]
    _ = _ := by
      unfold Q
      rw [Finset.sum_biUnion hdis]
      apply Finset.sum_congr rfl
      intro n hn
      rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
      exact (Fin.sum_univ_eq_sum_range (fun i:ℕ=>f i*g (n-i)) (n+1)).symm

def truncLow (s:Mode)(X:Laurent)(k:ℕ):Laurent :=
  ∑ n∈Finset.range (k-1),∑ i:Fin (n+1),
    signedHom s X (i.val+1)*reflect (signedHom s X (n-i.val+1))
def truncHigh (s:Mode)(X:Laurent)(k:ℕ):Laurent :=
  ∑ i∈Finset.range k,∑ j∈Finset.range k,
    if k ≤ i + j + 1 then signedHom s X (i+1)*reflect (signedHom s X (j+1)) else 0

lemma homTrunc_product_split (s:Mode)(X:Laurent)(k:ℕ):
    homTrunc s X k*reflect (homTrunc s X k)=truncLow s X k+truncHigh s X k := by
  unfold homTrunc truncLow truncHigh
  rw [reflect_sum,Finset.sum_mul]
  simp_rw [Finset.mul_sum]
  rw [←rectangle_low_triangle (fun i=>signedHom s X (i+1))
    (fun j=>reflect (signedHom s X (j+1))) k,←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  rw [←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j hj
  by_cases he:i+j+1<k
  · simp [he,show ¬ (k ≤ i + j + 1) by omega]
  · simp [he,show k ≤ i + j + 1 by omega]

lemma homTrunc_low (s:Mode)(X:Laurent)(k:ℕ)(hk:0<k):
    homTrunc s X k=halfNeg (signL s*X)-halfNeg (truncLow s X k) := by
  have hsplit:homTrunc s X k=signedHom s X 1+
      ∑ n∈Finset.range (k-1),signedHom s X (n+2) := by
    unfold homTrunc
    have he:k-1+1=k:=by omega
    rw [←he,Finset.sum_range_succ',Nat.add_sub_cancel_right]
    simp only [Nat.add_assoc,show 1+1=2 by decide]
    ring
  rw [hsplit,signedHom_one]
  simp_rw [signedHom_next,Finset.sum_neg_distrib]
  unfold truncLow
  rw [halfNeg_sum_hom]
  rw [show halfNeg (signL s*X)=signL s*halfNeg X by
    unfold signL;exact halfNeg_scalar _ _]
  ring

/-- Literal residual of the order-k homogeneous truncation in the
true half-projected quadratic spectral identity. No approximate
coefficient or assumed analytic convergence occurs here. -/
theorem homTrunc_residual (s:Mode)(X:Laurent)(k:ℕ)(hk:0<k):
    halfNeg (signL s*X-homTrunc s X k*reflect (homTrunc s X k))-
      homTrunc s X k= -halfNeg (truncHigh s X k) := by
  rw [homTrunc_product_split,halfNeg_sub,halfNeg_add,homTrunc_low s X k hk]
  ring

lemma homTrunc_top_coeff (s:Mode)(X:Laurent)(k:ℕ)(hk:0<k)(j:ℤ)
    (hz:∀ n<k,coef (signedHom s X n) j=0):
    coef (homTrunc s X k) j=coef (signedHom s X k) j := by
  unfold homTrunc
  rw [coef_sum,Finset.sum_eq_single (k-1)]
  · rw [show k-1+1=k by omega]
  · intro n hn hne
    exact hz (n+1) (by have h:=Finset.mem_range.mp hn;omega)
  · intro hn
    exact False.elim (hn (Finset.mem_range.mpr (by omega)))

#print axioms homogeneous_band_fixed
#print axioms homTrunc_residual
#print axioms homTrunc_top_coeff
end BaxterNLFT
end
