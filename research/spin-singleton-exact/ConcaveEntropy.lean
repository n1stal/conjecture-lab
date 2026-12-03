import TwirlEntropy
open Matrix Finset Filter Set
open scoped BigOperators ComplexConjugate ComplexOrder Topology
namespace SpinEntropy
noncomputable section
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
variable {n : Type*} [Fintype n] [DecidableEq n]

theorem relQ_trace_lower {A B : Sq n} (a : QSpec A) (b : QSpec B)
    (ha : ∀ i,0<a.val i) (hb : ∀ j,0<b.val j) :
    rt A - rt B ≤ relQ a b := by
  have hbSum : (∑ j,∑ i,b.val j*Complex.normSq (overlap a b j i)) = rt B := by
    rw [b.rt_eq]
    simp only [← Finset.mul_sum,normSq_row _ (overlap_right a b),mul_one]
  rw [← overlap_mass a b,← hbSum,← Finset.sum_sub_distrib,relQ]
  apply Finset.sum_le_sum
  intro j _
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_le_sum
  intro i _
  have h := Real.log_le_sub_one_of_pos (div_pos (hb j) (ha i))
  rw [Real.log_div (hb j).ne' (ha i).ne'] at h
  have h' := mul_le_mul_of_nonneg_left h (ha i).le
  simp only [mul_sub,mul_one] at h'
  rw [mul_div_cancel₀ _ (ha i).ne'] at h'
  have h'' : a.val i-b.val j ≤ a.val i*(Real.log (a.val i)-Real.log (b.val j)) := by linarith
  have hh := mul_le_mul_of_nonneg_right h'' (Complex.normSq_nonneg (overlap a b j i))
  convert hh using 1 <;> ring

theorem entropyQ_concave {k : Type*} [Fintype k] (p : k→ℝ) (hp : ∀ i,0≤p i)
    (hp1 : ∑ i,p i=1) (A : k→Sq n)
    (a : ∀ i,QSpec (A i)) (aa : QSpec (∑ i,p i•A i))
    (ha : ∀ i j,0≤(a i).val j) (haa : ∀ j,0≤aa.val j) :
    ∑ i,p i*entropyQ (a i) ≤ entropyQ aa := by
  let Abar := ∑ i,p i•A i
  have shifted (r : ℝ) (hr : 0<r) :
      ∑ i,p i*entropyQ ((a i).shift r) ≤ entropyQ (aa.shift r) := by
    have hi (i : k) := relQ_trace_lower ((a i).shift r) (aa.shift r)
      (fun j => add_pos_of_nonneg_of_pos (ha i j) hr)
      (fun j => add_pos_of_nonneg_of_pos (haa j) hr)
    have h := Finset.sum_le_sum (fun i (_ : i∈Finset.univ) =>
      mul_le_mul_of_nonneg_left (hi i) (hp i))
    change (∑ i,p i*(rt (A i+r•(1:Sq n))-rt (Abar+r•1))) ≤
      ∑ i,p i*relQ ((a i).shift r) (aa.shift r) at h
    have hm : (∑i,p i•(A i+r•(1:Sq n)))=Abar+r•1 := sum_shift p hp1 A r
    have hleft : (∑ i,p i*(rt (A i+r•(1:Sq n))-rt (Abar+r•1)))=0 := by
      simp only [mul_sub,Finset.sum_sub_distrib,← rt_smul,← rt_sum,hm,
        ← Finset.sum_mul,hp1,one_mul,sub_self]
      rw [← Finset.sum_smul,hp1,one_smul,sub_self]
    have hright : (∑ i,p i*relQ ((a i).shift r) (aa.shift r)) =
        entropyQ (aa.shift r) - ∑ i,p i*entropyQ ((a i).shift r) := by
      simp only [relQ_trace,mul_sub,Finset.sum_sub_distrib,mul_neg,Finset.sum_neg_distrib]
      rw [← rt_sum_mul,hm,(aa.shift r).self_log]
      ring
    rw [hleft,hright] at h
    linarith
  let g (r : ℝ) := entropyQ (aa.shift r) - ∑ i,p i*entropyQ ((a i).shift r)
  have hc : Continuous g := by
    apply Continuous.sub (shifted_continuous aa)
    apply continuous_finsetSum
    intro i _
    exact continuous_const.mul (shifted_continuous (a i))
  have hclosed : IsClosed {r | 0≤g r} := isClosed_le continuous_const hc
  have hsub : Set.Ioi (0:ℝ) ⊆ {r | 0≤g r} := fun r hr => sub_nonneg.mpr (shifted r hr)
  have hz : (0:ℝ) ∈ closure (Set.Ioi (0:ℝ)) := by rw [closure_Ioi]; simp
  have hh := closure_minimal hsub hclosed hz
  simpa only [g,entropy_shift_zero,sub_nonneg,Set.mem_ofPred_eq] using hh

#print axioms entropyQ_concave
end
end SpinEntropy
