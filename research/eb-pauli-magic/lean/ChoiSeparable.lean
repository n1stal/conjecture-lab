import ChannelBase

/-! Direct normalized Choi separability of the orbit channel. This uses the
literal computational basis Choi matrix and a finite convex combination of normalized
pure product projectors, not an assumed implication from a channel proxy. -/
namespace EBMagic
open scoped BigOperators Matrix
set_option maxRecDepth 10000
set_option maxHeartbeats 300000
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedTactic false

abbrev BipOp := Matrix (G×G) (G×G) ℂ

noncomputable def choiUnit (i j:G) : Op :=
  fun a b=>if a=i then if b=j then 1 else 0 else 0

lemma tracePair_unit (A:Op) (i j:G) :
    tracePair A (choiUnit i j)=A j i := by
  classical
  unfold tracePair choiUnit
  simp_rw [mul_ite,mul_one,mul_zero]
  have h (a:G) : (∑ b:G,if b=i then if a=j then A a b else 0 else 0)=
      if a=j then A a i else 0 := by
    rw [Finset.sum_eq_single i]
    · simp
    · intro k _ hk; simp [hk]
    · simp
  simp_rw [h]
  rw [Finset.sum_eq_single j]
  · simp
  · intro k _ hk; simp [hk]
  · simp

/-- Normalized Choi state J_N=(id⊗N)(|Φ_128><Φ_128|), with the actual
matrix-unit convention J_N[(i,a),(j,b)]=N(|i><j|)[a,b]/128. -/
noncomputable def normalizedChoi (N:Op→Op) : BipOp :=
  fun ia jb=>(1/128:ℂ)*N (choiUnit ia.1 jb.1) ia.2 jb.2

/-- Pure product state projector on the two actual seven-qubit subsystems. -/
noncomputable def productPure (v w:Ket) : BipOp :=
  fun ia jb=>v ia.1*w ia.2*star (v jb.1*w jb.2)

/-- The standard finite convex-combination definition of a separable
bipartite density matrix. Pure product projectors suffice, by decomposing
each local mixed density matrix into pure states. The number of terms is
unrestricted. -/
def IsChoiSeparable (N:Op→Op) : Prop :=
  ∃ n:ℕ,∃ p:Fin n→ℝ,∃ v w:Fin n→Ket,
    (∀ i,0≤p i) ∧ (∑ i,p i)=1 ∧
    (∀ i,ketNorm (v i)=1 ∧ ketNorm (w i)=1) ∧
    normalizedChoi N = ∑ i,(p i:ℂ) • productPure (v i) (w i)

lemma ketNorm_star (v:Ket) : ketNorm (fun i=>star (v i))=ketNorm v := by
  unfold ketNorm
  apply Finset.sum_congr rfl
  intro i _
  exact Complex.normSq_conj (v i)

/-- The orbit's exact Choi state is a uniform ensemble of 128² pure product
states |conj(v_xz)>⊗|v_xz>, where v_xz is the actual Pauli orbit ket. -/
theorem orbit_choi_product (ψ:G→ℝ) :
    normalizedChoi (channel ψ) =
      (1/16384:ℂ) • ∑ x:G,∑ z:G,
        productPure (fun i=>star (prepVec ψ x z i)) (prepVec ψ x z) := by
  classical
  ext ia jb
  simp only [normalizedChoi,channel,Matrix.smul_apply,Matrix.sum_apply,smul_eq_mul]
  simp_rw [tracePair_unit]
  have hc:(1/128:ℂ)*(1/128)=1/16384:=by norm_num
  rw [←mul_assoc,hc]
  refine congrArg (fun r:ℂ=>(1/16384:ℂ)*r) ?_
  apply Finset.sum_congr rfl; intro x _
  apply Finset.sum_congr rfl; intro z _
  simp only [prep,pure,outer,productPure,star_mul,star_star]
  ring

#print axioms orbit_choi_product

/-- Direct entanglement-breaking criterion from the separable Choi state.
This proves the physical Choi property for any normalized real seed. -/
theorem channel_choi_separable (ψ:G→ℝ) (hn:∑ i:G,ψ i*ψ i=1) :
    IsChoiSeparable (channel ψ) := by
  classical
  let e : G×G ≃ Fin (Fintype.card (G×G)) := Fintype.equivFin _
  have hc : Fintype.card (G×G)=16384 := by
    rw [Fintype.card_prod,card_G,d]
  refine ⟨Fintype.card (G×G),fun _=>1/16384,
    fun a i=>star (prepVec ψ (e.symm a).1 (e.symm a).2 i),
    fun a=>prepVec ψ (e.symm a).1 (e.symm a).2,?_,?_,?_,?_⟩
  · intro a; norm_num
  · rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,hc,nsmul_eq_mul] <;> norm_num
  · intro a
    refine ⟨?_,prep_norm ψ hn (e.symm a).1 (e.symm a).2⟩
    rw [ketNorm_star,prep_norm ψ hn]
  · rw [orbit_choi_product]
    let f : G×G→BipOp := fun a=>
      ((1/16384:ℝ):ℂ) • productPure (fun i=>star (prepVec ψ a.1 a.2 i)) (prepVec ψ a.1 a.2)
    change (1/16384:ℂ) • _ = ∑ a:Fin (Fintype.card (G×G)),f (e.symm a)
    rw [Equiv.sum_comp e.symm f,Fintype.sum_prod_type]
    unfold f
    simp_rw [←Finset.smul_sum]
    have h : (1/16384:ℂ)=((1/16384:ℝ):ℂ):=by norm_num
    rw [h]

#print axioms orbit_choi_product
#print axioms channel_choi_separable
end EBMagic
