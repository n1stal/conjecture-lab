module
public import FYPrescribedEndpoint
public import FYOdd

@[expose] public section
noncomputable section
namespace FYGeneric.Prescribed
open Finset
open scoped BigOperators Classical

variable {K : Type*} [Field K] [Fintype K] {n : ℕ}

theorem repeated_nonzero {I : Type*} [Fintype I] (b : I → K)
    (hb : ∀i,b i≠0) (hc : Fintype.card K ≤ Fintype.card I) :
    ∃ i j, i≠j ∧ b i=b j := by
  classical
  let f : I → {x : K // x≠0} := fun i => ⟨b i,hb i⟩
  have hlt : Fintype.card {x : K // x≠0} < Fintype.card K :=
    Fintype.card_subtype_lt (x := (0:K)) (by simp)
  obtain ⟨i,j,hij,h⟩ := Fintype.exists_ne_map_eq_of_card_lt f (hlt.trans_le hc)
  exact ⟨i,j,hij,congrArg Subtype.val h⟩

/-- Every full-support affine word of length greater than q−1 over a
characteristic-two field has the same explicit universal square-root upper. -/
theorem even_prescribed_square_root [CharP K 2] (A : Finset (V K n)) (m : ℕ)
    (b : Fin (m+3) → K) (hb : ∀i,b i≠0) (hs : ∑ i,b i=0)
    (hm : Fintype.card K ≤ m+3)
    (hlarge : threshold K m * Fintype.card (V K n) < A.card^2) :
    ∃ w : Fin (m+3) → A, Generic b (fun i => (w i).val) := by
  obtain ⟨i,j,hij,he⟩ := repeated_nonzero b hb (by simpa using hm)
  apply prescribed_opposite_pair A m b hs hij (hb i) _ hlarge
  simpa [CharTwo.neg_eq] using he.symm

/-- The genuine represented configuration (1,u,σu), not a rank proxy. -/
def involutionEmbed (σ : K →+* K) (m : ℕ) : (Fin m → K) ↪ V K ((m+1)+m) where
  toFun u := Fin.append (Fin.cons 1 u) (fun i => σ (u i))
  inj' := by
    intro u v h
    funext j
    have hh := congrFun h (Fin.castAdd m j.succ)
    simpa [Fin.append_left,Fin.cons_succ] using hh

def involutionConfig (σ : K →+* K) (m : ℕ) : Finset (V K ((m+1)+m)) :=
  Finset.univ.map (involutionEmbed σ m)

theorem involution_card (σ : K →+* K) (m : ℕ) :
    (involutionConfig σ m).card = (Fintype.card K)^m := by
  simp [involutionConfig,Fintype.card_pi_const]

theorem involution_first (σ : K →+* K) (m : ℕ)
    {x : V K ((m+1)+m)} (hx : x∈involutionConfig σ m) :
    x (Fin.castAdd m 0) = 1 := by
  obtain ⟨u,_,rfl⟩ := Finset.mem_map.mp hx
  simp [involutionEmbed,Fin.append_left]

theorem involution_simple (σ : K →+* K) (m : ℕ) :
    SimpleConfig (involutionConfig σ m) := by
  constructor
  · intro x hx hzero
    have h := involution_first σ m hx
    rw [hzero] at h
    exact zero_ne_one h
  · intro x hx y hy t ht
    have h := congrFun ht (Fin.castAdd m (0:Fin (m+1)))
    have ht1 : t=1 := by
      simpa [Pi.smul_apply,smul_eq_mul,involution_first σ m hx,
        involution_first σ m hy] using h
    simpa [ht1] using ht

/-- A prescribed word not fixed projectively by an involution cannot be the
unique relation on any tuple of (1,u,σu). This obstruction works for every
number of columns and every ambient dimension of the construction. -/
theorem involution_obstruction {I : Type*} [Fintype I]
    (σ : K →+* K) (hσ : ∀x,σ (σ x)=x) (m : ℕ) (b : I → K)
    (hb : ¬∃t : K,∀i,σ (b i)=t*b i)
    (x : I → involutionConfig σ m) :
    ¬ Generic b (fun i => (x i).val) := by
  classical
  rintro ⟨h0,hgen⟩
  have hx (i : I) : ∃ u : Fin m → K, involutionEmbed σ m u = (x i).val := by
    obtain ⟨u,_,hu⟩ := Finset.mem_map.mp (x i).property
    exact ⟨u,hu⟩
  let u : I → Fin m → K := fun i => Classical.choose (hx i)
  have hu (i : I) : involutionEmbed σ m (u i) = (x i).val := Classical.choose_spec (hx i)
  have hfirstCoord (i : I) : (x i).val (Fin.castAdd m (0:Fin (m+1)))=1 :=
    involution_first σ m (x i).property
  have hlin (j : Fin ((m+1)+m)) :
      ∑ i, b i * (x i).val j = 0 := by
    simpa [lin,Finset.sum_apply,Pi.smul_apply,smul_eq_mul] using congrFun h0 j
  have hfirst : ∑ i,b i=0 := by
    simpa [hfirstCoord] using
      hlin (Fin.castAdd m (0:Fin (m+1)))
  have hleft (j : Fin m) : ∑ i,b i * u i j=0 := by
    have h := hlin (Fin.castAdd m j.succ)
    simpa only [← hu,involutionEmbed,Function.Embedding.coeFn_mk,
      Fin.append_left,Fin.cons_succ] using h
  have hright (j : Fin m) : ∑ i,b i * σ (u i j)=0 := by
    have h := hlin (Fin.natAdd (m+1) j)
    simpa only [← hu,involutionEmbed,Function.Embedding.coeFn_mk,
      Fin.append_right] using h
  have hrel : lin (fun i => σ (b i)) (fun i => (x i).val)=0 := by
    funext j
    refine Fin.addCases ?_ ?_ j
    · intro l
      refine Fin.cases ?_ (fun r => ?_) l
      · simpa [lin,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,
          hfirstCoord,map_sum] using congrArg σ hfirst
      · simpa only [lin,Finset.sum_apply,Pi.smul_apply,Pi.zero_apply,smul_eq_mul,← hu,
          involutionEmbed,Function.Embedding.coeFn_mk,Fin.append_left,Fin.cons_succ,
          map_sum,map_mul,map_zero,hσ] using congrArg σ (hright r)
    · intro r
      simpa only [lin,Finset.sum_apply,Pi.smul_apply,Pi.zero_apply,smul_eq_mul,← hu,
        involutionEmbed,Function.Embedding.coeFn_mk,Fin.append_right,
        map_sum,map_mul,map_zero] using congrArg σ (hleft r)
  exact hb (hgen _ hrel)

/-- The obstruction has *sharp* square-root cardinal order in fourth-field
ambient volume, for every fixed nonconstant word, no finite case inference. -/
theorem fourth_nonconstant_lower [CharP K 2] (hK : Fintype.card K=4)
    {I : Type*} [Fintype I] (b : I → K) (hb : ∀i,b i≠0)
    (hnot : ∃i j,b i≠b j) (m : ℕ) :
    ∃ A : Finset (V K ((m+1)+m)), SimpleConfig A ∧
      A.card=4^m ∧ (∀ x : I → A, ¬Generic b (fun i => (x i).val)) := by
  let σ := frobenius K 2
  have hσ (x : K) : σ (σ x)=x := by
    have h := FiniteField.pow_card x
    rw [hK] at h
    simpa [σ,frobenius_def,← pow_mul] using h
  refine ⟨involutionConfig σ m,involution_simple σ m,?_,?_⟩
  · rw [involution_card,hK]
  · intro x
    apply involution_obstruction σ hσ m b _ x
    rintro ⟨t,ht⟩
    have hsame (i : I) : b i=t := by
      apply mul_right_cancel₀ (hb i)
      simpa [σ,frobenius_def,sq] using ht i
    obtain ⟨i,j,hij⟩ := hnot
    exact hij ((hsame i).trans (hsame j).symm)

theorem fourth_nonconstant_upper [CharP K 2] (hK : Fintype.card K=4)
    (A : Finset (V K n)) (m : ℕ) (hm : 1≤m)
    (b : Fin (m+3) → K) (hb : ∀i,b i≠0) (hs : ∑ i,b i=0)
    (hlarge : threshold K m * Fintype.card (V K n) < A.card^2) :
    ∃ w : Fin (m+3) → A, Generic b (fun i => (w i).val) :=
  even_prescribed_square_root A m b hb hs (by omega) hlarge

end FYGeneric.Prescribed
