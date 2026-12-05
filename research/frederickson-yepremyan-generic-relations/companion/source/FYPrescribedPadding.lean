module
public import FYPrescribedFourth

@[expose] public section
noncomputable section
namespace FYGeneric.Prescribed
open Finset
open scoped BigOperators Classical

variable {K : Type*} [Field K] [Fintype K] {n m : ℕ}

def padValue (h : n≤m) (x : V K n) : V K m :=
  fun i => if hi : i.val<n then x ⟨i.val,hi⟩ else 0

theorem padValue_old (h : n≤m) (x : V K n) (i : Fin n) :
    padValue h x (Fin.castLE h i)=x i := by
  simp [padValue,i.isLt]

def padEmbedding (h : n≤m) : V K n ↪ V K m where
  toFun := padValue h
  inj' := by
    intro x y hxy
    funext i
    simpa only [padValue_old] using congrFun hxy (Fin.castLE h i)

theorem padEmbedding_old (h : n≤m) (x : V K n) (i : Fin n) :
    padEmbedding h x (Fin.castLE h i)=x i := padValue_old h x i

theorem lin_pad_iff {I : Type*} [Fintype I] (h : n≤m)
    (b : I → K) (x : I → V K n) :
    lin b (fun i => padEmbedding h (x i))=0 ↔ lin b x=0 := by
  constructor
  · intro he
    funext j
    simpa [lin,Finset.sum_apply,Pi.smul_apply,padEmbedding_old] using
      congrFun he (Fin.castLE h j)
  · intro he
    funext j
    by_cases hj : j.val<n
    · have hh := congrFun he (⟨j.val,hj⟩ : Fin n)
      simpa [lin,Finset.sum_apply,Pi.smul_apply,padEmbedding,padValue,hj] using hh
    · simp [lin,Finset.sum_apply,Pi.smul_apply,padEmbedding,padValue,hj]

theorem pad_simple (h : n≤m) (A : Finset (V K n)) (hs : SimpleConfig A) :
    SimpleConfig (A.map (padEmbedding h)) := by
  constructor
  · intro x hx hx0
    obtain ⟨u,hu,rfl⟩ := Finset.mem_map.mp hx
    apply hs.1 u hu
    funext i
    simpa [padEmbedding_old] using congrFun hx0 (Fin.castLE h i)
  · intro x hx y hy c he
    obtain ⟨u,hu,rfl⟩ := Finset.mem_map.mp hx
    obtain ⟨v,hv,rfl⟩ := Finset.mem_map.mp hy
    congr 1
    refine hs.2 u hu v hv c ?_
    funext i
    simpa [Pi.smul_apply,padEmbedding_old] using congrFun he (Fin.castLE h i)

theorem pad_avoids {I : Type*} [Fintype I] (h : n≤m) (A : Finset (V K n))
    (b : I → K) (ha : ∀ x : I → A, ¬Generic b (fun i => (x i).val)) :
    ∀ x : I → A.map (padEmbedding h), ¬Generic b (fun i => (x i).val) := by
  classical
  intro x hx
  have hpre (i : I) : ∃ y : A, padEmbedding h y.val=(x i).val := by
    obtain ⟨u,hu,he⟩ := Finset.mem_map.mp (x i).property
    exact ⟨⟨u,hu⟩,he⟩
  let y : I → A := fun i => Classical.choose (hpre i)
  have hxy (i : I) : padEmbedding h (y i).val=(x i).val :=
    Classical.choose_spec (hpre i)
  apply ha y
  constructor
  · apply (lin_pad_iff h b (fun i => (y i).val)).mp
    simpa only [hxy] using hx.1
  · intro c hc
    apply hx.2 c
    simpa only [hxy] using (lin_pad_iff h c (fun i => (y i).val)).mpr hc

/-- Every positive ambient dimension, with exact cardinality and all linear
relations of the prescribed nonconstant fourth-field word. -/
theorem fourth_nonconstant_lower_all [CharP K 2] (hK : Fintype.card K=4)
    {I : Type*} [Fintype I] (b : I → K) (hb : ∀i,b i≠0)
    (hnot : ∃i j,b i≠b j) (n : ℕ) (hn : 1≤n) :
    ∃ A : Finset (V K n), SimpleConfig A ∧
      A.card=4^((n-1)/2) ∧ (∀ x : I → A, ¬Generic b (fun i => (x i).val)) := by
  let d := (n-1)/2
  have hdn : (d+1)+d ≤ n := by dsimp [d]; omega
  obtain ⟨A,hA,hcard,havoid⟩ := fourth_nonconstant_lower hK b hb hnot d
  refine ⟨A.map (padEmbedding hdn),pad_simple hdn A hA,?_,pad_avoids hdn A b havoid⟩
  simpa [d] using hcard

end FYGeneric.Prescribed
