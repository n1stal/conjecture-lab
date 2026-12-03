import StabilizerOverlap
import WitnessEval
import Mathlib.Analysis.Convex.Hull
import Mathlib.Analysis.Complex.Basic

/-! All-stabilizer witness positivity for the actual physical pure
states and their ordinary convex combinations. -/
namespace EBMagic
open scoped BigOperators Matrix
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
set_option linter.unusedSimpArgs false

/-- The explicit first-difference Pauli entry model agrees with the
raw tensor Pauli matrix used in the physical channel definition. -/
lemma stab_raw_physical (x z:G) : stabRaw x z = raw x z := rfl
lemma stab_pure_physical (s:Ket) : stabPure s = pure s := rfl

/-- Crucially, the dyadic and Gaussian-lattice hypotheses are derived
from the actual common-eigenspace stabilizer definition, not assumed
in the witness statement. -/
theorem stabilizer_witness (s:Ket) (hs:IsStabilizerKet s) :
    0≤wEval (pure s) := by
  obtain ⟨hn,H,hfix⟩:=hs
  rw [eval_pure]
  apply witness_arithmetic
  · exact stab_a_quantized H s hn hfix
  · have hb:=stab_b_unscaled H s hn hfix
    unfold β
    rw [Complex.normSq_mul,Complex.normSq_ofReal,t_sq]
    rcases hb with hb|⟨r,hr⟩
    · left; rw [hb,mul_zero]
    · right; refine ⟨r,?_⟩; rw [hr]; ring
  · exact gamma_sq s
  · obtain ⟨m,n,hm,hi⟩:=stab_cross_quantized H s hn hfix
    have hg : γ s=(t:ℂ)*(s 0 * star (∑ j:G,s j)) := by
      unfold γ α β
      rw [star_mul,show star (t:ℂ)=(t:ℂ) from Complex.conj_ofReal t]
      ring
    refine ⟨m,n,?_,?_⟩
    · rw [hg,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,hm]
      ring
    · rw [hg,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,add_zero,hi]
      ring

/-- Explicit finite convex-hull convention, with nonnegative normalized
weights on actual pure stabilizer vectors. -/
def IsStabilizerMixture (A:Op) : Prop :=
  ∃ n:ℕ, ∃ p:Fin n→ℝ, ∃ v:Fin n→Ket,
    (∀ i,0≤p i) ∧ (∑ i,p i)=1 ∧
    (∀ i,IsStabilizerKet (v i)) ∧
    A=∑ i,(p i:ℂ) • pure (v i)

theorem stabilizer_mixture_witness (A:Op) (hs:IsStabilizerMixture A) :
    0≤wEval A := by
  obtain ⟨n,p,v,hp,_,hv,rfl⟩:=hs
  rw [eval_sum]
  simp_rw [eval_smul_real]
  exact Finset.sum_nonneg fun i _=>mul_nonneg (hp i) (stabilizer_witness (v i) (hv i))

/-- Literal convex hull of all normalized pure stabilizer projectors.
The witness holds on this actual real convex hull by positivity and
linearity, not only on an enumerated list. -/
noncomputable def STAB7 : Set Op :=
  convexHull ℝ {A | ∃ s:Ket,IsStabilizerKet s ∧ A=pure s}

theorem stabilizer_hull_witness (A:Op) (hs:A∈STAB7) : 0≤wEval A := by
  let C : Set Op := {B | 0≤wEval B}
  have hsub : {B:Op | ∃s:Ket,IsStabilizerKet s ∧ B=pure s}⊆C := by
    intro B hB
    obtain ⟨s,hS,rfl⟩:=hB
    exact stabilizer_witness s hS
  have hconv : Convex ℝ C := by
    intro B hB D hD a b ha hb _
    change 0≤wEval ((a:ℂ) • B+(b:ℂ) • D)
    have hadd (F K:Op) : wEval (F+K)=wEval F+wEval K := by
      simp only [wEval,tracePair_add_right,Complex.add_re]
    rw [hadd,eval_smul_real,eval_smul_real]
    exact add_nonneg (mul_nonneg ha hB) (mul_nonneg hb hD)
  exact convexHull_min hsub hconv hs

#print axioms stabilizer_witness
#print axioms stabilizer_mixture_witness
#print axioms stabilizer_hull_witness
end EBMagic
