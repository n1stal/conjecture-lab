module
public import BE1974OrdinaryDraws
public import Mathlib.Data.Fintype.CardEmbedding

@[expose] public section
namespace BenkoskiErdos1974
open Finset
open scoped Classical BigOperators
set_option maxHeartbeats 500000

lemma drawProb_nonneg {P:Finset ℕ} {k:ℕ} (hP:0<harmMass P) (E:(Fin k→ℕ)→Prop) :
    0≤drawProb P k E := by
  unfold drawProb drawAvg
  exact Finset.sum_nonneg (fun a _=>mul_nonneg (drawMass_nonneg hP a) (drawIndicator_nonneg (E a)))

lemma pairProb_false (P Q:Finset ℕ) (k l:ℕ) : pairProb P Q k l (fun _ _=>False)=0 := by
  unfold pairProb
  simp only [drawProb_empty,drawAvg,mul_zero,Finset.sum_const_zero]

/-- Product formula for a rectangular event in the actual labeled draw space. -/
lemma drawProb_rect (P:Finset ℕ) (k:ℕ) (S:Fin k→Finset ℕ) (hS:∀i,S i⊆P) :
    drawProb P k (fun f=>∀i,f i∈S i)=∏i,∑p∈S i,drawWeight P p := by
  classical
  have ht : (drawSupport P k).filter (fun f=>∀i,f i∈S i)=Fintype.piFinset S := by
    ext f
    simp only [Finset.mem_filter,mem_drawSupport,Fintype.mem_piFinset]
    exact ⟨fun h=>h.2,fun h=>⟨fun i=>hS i (h i),h⟩⟩
  unfold drawProb drawAvg
  have he : (∑f∈drawSupport P k,drawMass P f*eventIndicator (∀i,f i∈S i))=
      ∑f∈(drawSupport P k).filter (fun f=>∀i,f i∈S i),drawMass P f := by
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro f hf
    by_cases hh:∀i,f i∈S i <;> simp [hh]
  rw [he,ht]
  unfold drawMass
  exact (Finset.prod_univ_sum S (fun _ p=>drawWeight P p)).symm

lemma drawProb_fixed_slots (P:Finset ℕ) (k:ℕ) (hP:0<harmMass P)
    (K:Finset (Fin k)) (c:Fin k→ℕ) (hc:∀i∈K,c i∈P) :
    drawProb P k (fun f=>∀i∈K,f i=c i)=∏i∈K,drawWeight P (c i) := by
  classical
  let S : Fin k→Finset ℕ := fun i=>if i∈K then {c i} else P
  have hS : ∀i,S i⊆P := by
    intro i
    by_cases hi:i∈K
    · simp [S,hi,hc i hi]
    · simp [S,hi]
  have he : ∀f∈drawSupport P k,(∀i∈K,f i=c i)↔∀i,f i∈S i := by
    intro f hf
    constructor
    · intro h i
      by_cases hi:i∈K
      · simp [S,hi,h i hi]
      · simpa [S,hi] using mem_drawSupport.mp hf i
    · intro h i hi
      simpa [S,hi] using h i
  rw [drawProb_congr he,drawProb_rect P k S hS]
  have hterm : ∀i:Fin k, (∑p∈S i,drawWeight P p)=
      if i∈K then drawWeight P (c i) else 1 := by
    intro i
    by_cases hi:i∈K
    · simp [S,hi]
    · simp [S,hi,drawWeight_sum_one hP]
  calc
    _ = ∏i:Fin k, if i∈K then drawWeight P (c i) else 1 :=
      Finset.prod_congr rfl (fun i _=>hterm i)
    _ = ∏i∈K,drawWeight P (c i) := by
      rw [←Finset.prod_filter]
      have hK : (Finset.univ.filter (fun i:Fin k=>i∈K))=K := by ext i; simp
      rw [hK]

/-- A distinct prime assigned to its prescribed distinct draw slot contributes exactly its weight. -/
lemma drawProb_embedding_assignment (P:Finset ℕ) (k:ℕ) (hP:0<harmMass P)
    (S:Finset ℕ) (hS:S⊆P) (e:({p:ℕ // p∈S})↪Fin k) :
    drawProb P k (fun f=>∀p:{p:ℕ // p∈S},f (e p)=p.val)=∏p∈S,drawWeight P p := by
  classical
  let K : Finset (Fin k) := Finset.univ.image e
  let c : Fin k→ℕ := fun i=>if hi:∃p:{p:ℕ // p∈S},e p=i then (Classical.choose hi).val else 0
  have hc : ∀p:{p:ℕ // p∈S},c (e p)=p.val := by
    intro p
    have hi : ∃q:{p:ℕ // p∈S},e q=e p := ⟨p,rfl⟩
    have he : Classical.choose hi=p := e.injective (Classical.choose_spec hi)
    simp [c,hi,he]
  have hcP : ∀i∈K,c i∈P := by
    intro i hi
    obtain ⟨p,_,rfl⟩ := Finset.mem_image.mp hi
    rw [hc]
    exact hS p.property
  have he : ∀f∈drawSupport P k,(∀p:{p:ℕ // p∈S},f (e p)=p.val)↔∀i∈K,f i=c i := by
    intro f hf
    constructor
    · intro h i hi
      obtain ⟨p,_,rfl⟩ := Finset.mem_image.mp hi
      rw [hc]
      exact h p
    · intro h p
      have hm : e p∈K := Finset.mem_image.mpr ⟨p,Finset.mem_univ _,rfl⟩
      simpa only [hc] using h (e p) hm
  rw [drawProb_congr he,drawProb_fixed_slots P k hP K c hcP]
  change (∏i∈Finset.univ.image e,drawWeight P (c i))=∏p∈S,drawWeight P p
  rw [Finset.prod_image e.injective.injOn]
  simp only [hc]
  exact Finset.prod_coe_sort S (drawWeight P)

/-- The exact falling-factorial union bound, with replacement throughout. -/
lemma drawProb_include_le (P:Finset ℕ) (k:ℕ) (hP:0<harmMass P)
    (S:Finset ℕ) (hS:S⊆P) :
    drawProb P k (fun f=>S⊆Finset.univ.image f)≤
      (∏p∈S,(p:ℝ)⁻¹)*(k.descFactorial S.card:ℝ)/(harmMass P)^S.card := by
  classical
  let E := ({p:ℕ // p∈S})↪Fin k
  let R : E→(Fin k→ℕ)→Prop := fun e f=>∀p:{p:ℕ // p∈S},f (e p)=p.val
  have hcover : ∀f∈drawSupport P k,S⊆Finset.univ.image f→
      ∃e∈(Finset.univ:Finset E),R e f := by
    intro f hf hi
    have hchoose : ∀p:{p:ℕ // p∈S},∃i:Fin k,f i=p.val := by
      intro p
      obtain ⟨i,_,he⟩ := Finset.mem_image.mp (hi p.property)
      exact ⟨i,he⟩
    let e : E := ⟨fun p=>Classical.choose (hchoose p),by
      intro p q hpq
      apply Subtype.ext
      calc
        p.val = f (Classical.choose (hchoose p)) := (Classical.choose_spec (hchoose p)).symm
        _ = f (Classical.choose (hchoose q)) := congrArg f hpq
        _ = q.val := Classical.choose_spec (hchoose q)⟩
    exact ⟨e,Finset.mem_univ _,fun p=>Classical.choose_spec (hchoose p)⟩
  have hconst : ∀e:E,drawProb P k (R e)=∏p∈S,drawWeight P p :=
    fun e=>drawProb_embedding_assignment P k hP S hS e
  calc
    _ ≤ drawProb P k (fun f=>∃e∈(Finset.univ:Finset E),R e f) := drawProb_mono hP hcover
    _ ≤ ∑e∈(Finset.univ:Finset E),drawProb P k (R e) := drawProb_union_le P k hP _ R
    _ = (k.descFactorial S.card:ℝ)*(∏p∈S,drawWeight P p) := by
      simp only [hconst,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
      simp [E,Fintype.card_embedding_eq]
    _ = _ := by
      simp only [drawWeight,Finset.prod_div_distrib,Finset.prod_const]
      ring

lemma pairProb_include_le (P Q:Finset ℕ) (k l:ℕ) (hP:0<harmMass P) (hQ:0<harmMass Q)
    (S1 S2:Finset ℕ) (h1:S1⊆P) (h2:S2⊆Q) :
    pairProb P Q k l (fun f g=>S1⊆Finset.univ.image f ∧ S2⊆Finset.univ.image g)≤
      ((∏p∈S1,(p:ℝ)⁻¹)*(k.descFactorial S1.card:ℝ)/(harmMass P)^S1.card)*
      ((∏p∈S2,(p:ℝ)⁻¹)*(l.descFactorial S2.card:ℝ)/(harmMass Q)^S2.card) := by
  rw [pairProb_and_prod]
  apply mul_le_mul (drawProb_include_le P k hP S1 h1) (drawProb_include_le Q l hQ S2 h2)
  · exact drawProb_nonneg hQ _
  · positivity

end BenkoskiErdos1974
