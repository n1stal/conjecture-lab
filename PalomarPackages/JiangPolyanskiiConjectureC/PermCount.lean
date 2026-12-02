module
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Fintype.CardEmbedding
public import Mathlib.Algebra.Group.End
public import Mathlib.Data.Nat.Factorial.BigOperators
public import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
@[expose] public section
open scoped BigOperators Nat
namespace JiangPolyanskii
noncomputable section
variable {α : Type*} [Fintype α] [DecidableEq α]

def Fixers (A:Finset α) := {σ : Equiv.Perm α // ∀ x∈A, σ x=x}
instance (A:Finset α) : Fintype (Fixers A) := by unfold Fixers; infer_instance

omit [Fintype α] [DecidableEq α] in
lemma fixes_compl_invariant {A:Finset α} (σ:Fixers A) :
    ∀ x, σ.val x∉A ↔ x∉A := by
  intro x
  constructor
  · intro h hx; exact h ((σ.property x hx).symm ▸ hx)
  · intro h hx
    have he:=σ.property (σ.val x) hx
    have hEq:=σ.val.injective he
    exact h (hEq.symm ▸ hx)

def fixersEquiv (A:Finset α) :
    Fixers A ≃ Equiv.Perm {x:α // x∉A} where
  toFun σ := σ.val.subtypePerm (fixes_compl_invariant σ)
  invFun f := ⟨Equiv.Perm.ofSubtype f,fun x hx=> Equiv.Perm.ofSubtype_apply_of_not_mem f (not_not_intro hx)⟩
  left_inv σ := by
    apply Subtype.ext
    exact Equiv.Perm.ofSubtype_subtypePerm _ (fun x hneq hn=>hneq (σ.property x hn))
  right_inv f := Equiv.Perm.subtypePerm_ofSubtype f

lemma complement_card (A:Finset α) :
    Fintype.card {x:α // x∉A}=Fintype.card α-A.card := by
  rw [Fintype.card_subtype]
  have h:=Finset.card_filter_add_card_filter_not (s:=Finset.univ) (p:=fun x:α=>x∈A)
  have he : (Finset.univ.filter (fun x:α=>x∈A))=A := by ext x;simp
  rw [he] at h
  simp only [Finset.card_univ] at h
  omega

theorem fixers_card (A:Finset α) :
    Fintype.card (Fixers A)=(Fintype.card α-A.card)! := by
  rw [Fintype.card_congr (fixersEquiv A), Fintype.card_perm,complement_card]

def Prescribed (A:Finset α) (f:A→α) := {σ:Equiv.Perm α // ∀ x:A, σ x=f x}
instance (A:Finset α)(f:A→α) : Fintype (Prescribed A f) := by unfold Prescribed; infer_instance

def prescribedEquiv (A:Finset α) (f:A→α) (σ₀:Prescribed A f) :
    Prescribed A f ≃ Fixers A where
  toFun σ := ⟨σ.val.trans σ₀.val.symm,by
    intro x hx
    change σ₀.val.symm (σ.val x)=x
    rw [←show σ₀.val x=σ.val x from (σ₀.property ⟨x,hx⟩).trans (σ.property ⟨x,hx⟩).symm]
    exact σ₀.val.symm_apply_apply x⟩
  invFun σ := ⟨σ.val.trans σ₀.val,by
    intro x
    change σ₀.val (σ.val x)=f x
    rw [σ.property x x.property]
    exact σ₀.property x⟩
  left_inv σ := by apply Subtype.ext; ext x; simp
  right_inv σ := by apply Subtype.ext; ext x; simp

theorem prescribed_card_le (A:Finset α)(f:A→α) :
    Fintype.card (Prescribed A f)≤(Fintype.card α-A.card)! := by
  by_cases h:Nonempty (Prescribed A f)
  · rw [Fintype.card_congr (prescribedEquiv A f (Classical.choice h)),fixers_card]
  · let := not_nonempty_iff.mp h
    simp

def Hits (A B:Finset α) := {σ:Equiv.Perm α // ∀ x∈A, σ x∈B}
instance (A B:Finset α) : Fintype (Hits A B) := by unfold Hits;infer_instance

def hitEmbedding (A B:Finset α) (σ:Hits A B) : A ↪ B where
  toFun x := ⟨σ.val x,σ.property x x.property⟩
  inj' := fun _x _y h=>Subtype.ext (σ.val.injective (congrArg Subtype.val h))

def hitsInject (A B:Finset α) :
    Hits A B → Σ f:A↪B, Prescribed A (fun x=>(f x).val) :=
  fun σ=>⟨hitEmbedding A B σ,⟨σ.val,fun _=>rfl⟩⟩

omit [Fintype α] [DecidableEq α] in
lemma hitsInject_inj (A B:Finset α) : Function.Injective (hitsInject A B) := by
  intro σ τ h
  apply Subtype.ext
  exact congrArg (fun a:Σ f:A↪B,Prescribed A (fun x=>(f x).val)=>a.2.val) h

theorem hits_card_le (A B:Finset α) :
    Fintype.card (Hits A B)≤B.card.descFactorial A.card * (Fintype.card α-A.card)! := by
  calc
    _ ≤ Fintype.card (Σ f:A↪B,Prescribed A (fun x=>(f x).val)) := Fintype.card_le_of_injective _ (hitsInject_inj A B)
    _ = ∑ f:A↪B,Fintype.card (Prescribed A (fun x=>(f x).val)) := Fintype.card_sigma
    _ ≤ ∑ _f:A↪B,(Fintype.card α-A.card)! := Finset.sum_le_sum (fun _ _=>prescribed_card_le _ _)
    _ = _ := by simp [Fintype.card_embedding_eq]

def uniformProb (Ω:Type*) [Fintype Ω] (P:Ω→Prop) : ℝ := by
  classical
  exact (Fintype.card {x:Ω // P x}:ℝ)/(Fintype.card Ω:ℝ)

lemma uniformProb_eq_card (Ω:Type*) [Fintype Ω] (P:Ω→Prop) [DecidablePred P] :
    uniformProb Ω P=(Fintype.card {x:Ω // P x}:ℝ)/(Fintype.card Ω:ℝ) := by
  unfold uniformProb
  congr 2
  exact congrArg (fun I:Fintype {x:Ω // P x}=>@Fintype.card _ I) (Subsingleton.elim _ _)

lemma desc_ratio_hits (N a r:ℕ) (hN:0<N)(ha:a≤N)(hr:r≤N) :
    (a.descFactorial r:ℝ)/(N.descFactorial r:ℝ) ≤ ((a:ℝ)/N)^r := by
  have hNp: (0:ℝ)<N := by exact_mod_cast hN
  have hdp : (0:ℝ)<N.descFactorial r := by
    exact_mod_cast (Nat.descFactorial_pos.mpr (by omega : r≤N))
  rw [div_pow]
  apply (div_le_div_iff₀ hdp (pow_pos hNp _)).2
  simp only [Nat.descFactorial_eq_prod_range,Nat.cast_prod]
  have hp (x:ℝ) : (∏ _i∈Finset.range r,x)=x^r := by simp
  rw [←hp (N:ℝ),←hp (a:ℝ),←Finset.prod_mul_distrib,←Finset.prod_mul_distrib]
  apply Finset.prod_le_prod₀
  · intro i hi; positivity
  · intro i hi
    have hiN:i≤N:=by simp at hi;omega
    by_cases hia:i≤a
    · rw [Nat.cast_sub hia,Nat.cast_sub hiN]
      have haR:(a:ℝ)≤N:=by exact_mod_cast ha
      nlinarith [mul_nonneg (sub_nonneg.mpr haR) (show (0:ℝ)≤i by positivity)]
    · have hz:a-i=0:=by omega
      rw [hz,Nat.cast_zero,zero_mul]
      positivity

lemma desc_ratio_prescribed (N r:ℕ) (hr:r≤N) :
    (1:ℝ)/(N.descFactorial r:ℝ) ≤ (1/((N-r+1:ℕ):ℝ))^r := by
  have hdp : (0:ℝ)<N.descFactorial r := by
    exact_mod_cast (Nat.descFactorial_pos.mpr hr)
  have hbase:(0:ℝ)<(N-r+1:ℕ):=by positivity
  rw [div_pow,one_pow]
  apply (div_le_div_iff₀ hdp (pow_pos hbase _)).2
  simp only [one_mul,Nat.descFactorial_eq_prod_range,Nat.cast_prod]
  have hp : (∏ _i∈Finset.range r,((N-r+1:ℕ):ℝ))=((N-r+1:ℕ):ℝ)^r := by simp
  rw [←hp]
  apply Finset.prod_le_prod₀
  · intro i hi; positivity
  · intro i hi
    simp at hi
    exact_mod_cast (by omega : N-r+1≤N-i)

theorem perm_hits_prob (A B:Finset α) (hN:0<Fintype.card α) :
    uniformProb (Equiv.Perm α) (fun σ=>∀x∈A,σ x∈B) ≤
      ((B.card:ℝ)/Fintype.card α)^A.card := by
  rw [uniformProb_eq_card,Fintype.card_perm]
  have hA:=Finset.card_le_univ A
  have hB:=Finset.card_le_univ B
  have hfact: (0:ℝ)<(Fintype.card α)!:=by exact_mod_cast Nat.factorial_pos _
  calc
    _ ≤ ((B.card.descFactorial A.card * (Fintype.card α-A.card)!:ℕ):ℝ)/((Fintype.card α)!:ℝ) :=
      div_le_div_of_nonneg_right (by exact_mod_cast hits_card_le A B) hfact.le
    _ = (B.card.descFactorial A.card:ℝ)/((Fintype.card α).descFactorial A.card:ℝ) := by
      rw [←Nat.factorial_mul_descFactorial hA]
      push_cast
      have h1 : ((Fintype.card α - A.card)!:ℝ)≠0 := by exact_mod_cast Nat.factorial_ne_zero _
      have h2 : ((Fintype.card α).descFactorial A.card:ℝ)≠0 := by exact_mod_cast (Nat.descFactorial_pos.mpr hA).ne'
      field_simp
    _ ≤ _ := desc_ratio_hits _ _ _ hN hB hA

theorem perm_prescribed_prob (A:Finset α)(f:A→α) :
    uniformProb (Equiv.Perm α) (fun σ=>∀x:A,σ x=f x) ≤
      (1/((Fintype.card α-A.card+1:ℕ):ℝ))^A.card := by
  rw [uniformProb_eq_card,Fintype.card_perm]
  have hA:=Finset.card_le_univ A
  calc
    _ ≤ ((Fintype.card α-A.card)!:ℝ)/((Fintype.card α)!:ℝ) :=
      div_le_div_of_nonneg_right (by exact_mod_cast prescribed_card_le A f) (by positivity)
    _ = (1:ℝ)/((Fintype.card α).descFactorial A.card:ℝ) := by
      rw [←Nat.factorial_mul_descFactorial hA]
      push_cast
      have h1 : ((Fintype.card α - A.card)!:ℝ)≠0 := by exact_mod_cast Nat.factorial_ne_zero _
      have h2 : ((Fintype.card α).descFactorial A.card:ℝ)≠0 := by exact_mod_cast (Nat.descFactorial_pos.mpr hA).ne'
      field_simp
    _ ≤ _ := desc_ratio_prescribed _ _ hA

theorem prob_pi_restrictions {ι Ω:Type*} [Fintype ι] [DecidableEq ι] [Fintype Ω] (P:ι→Ω→Prop) :
    uniformProb (ι→Ω) (fun σ=>∀i,P i (σ i))=∏ i,uniformProb Ω (P i) := by
  classical
  let e : {σ:ι→Ω // ∀i,P i (σ i)} ≃ (∀i,{x:Ω // P i x}) :=
    ⟨fun σ i=>⟨σ.val i,σ.property i⟩,fun σ=>⟨fun i=>(σ i).val,fun i=>(σ i).property⟩,
      fun _=>rfl,fun _=>rfl⟩
  simp only [uniformProb_eq_card,Fintype.card_congr e,Fintype.card_pi,Nat.cast_prod,Finset.prod_div_distrib]

#print axioms perm_hits_prob
#print axioms perm_prescribed_prob
#print axioms prob_pi_restrictions

end
end JiangPolyanskii
