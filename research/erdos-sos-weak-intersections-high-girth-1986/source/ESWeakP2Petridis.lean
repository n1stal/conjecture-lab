module
public import ESWeakP2Base
public import Mathlib.Tactic.Abel

@[expose] public section
namespace ErdosSos1986.P2
open Finset
open scoped Pointwise Classical BigOperators

section Sumsets
variable {Γ:Type*} [DecidableEq Γ] [AddCommGroup Γ]

def sumPower (B:Finset Γ) : ℕ→Finset Γ
  | 0 => {0}
  | d+1 => sumPower B d+B

theorem sumPower_succ (B:Finset Γ) (d:ℕ) : sumPower B (d+1)=sumPower B d+B := rfl
theorem sumPower_zero (B:Finset Γ) : sumPower B 0={0}:=rfl

theorem translated_inter {A T:Finset Γ} (z:Γ) :
    (A+{z})∩(A+T) = (A.filter (fun x=>x+z∈A+T))+{z} := by
  ext x
  constructor
  · intro hx
    obtain ⟨hx,hx'⟩:=mem_inter.mp hx
    obtain ⟨a,ha,b,hb,rfl⟩:=mem_add.mp hx
    simp only [mem_singleton] at hb
    subst b
    exact mem_add.mpr ⟨a,mem_filter.mpr ⟨ha,hx'⟩,z,by simp,rfl⟩
  · intro hx
    obtain ⟨a,ha,b,hb,rfl⟩:=mem_add.mp hx
    simp only [mem_singleton] at hb
    subst b
    obtain ⟨ha,ha'⟩:=mem_filter.mp ha
    exact mem_inter.mpr ⟨mem_add.mpr ⟨a,ha,z,by simp,rfl⟩,ha'⟩

theorem add_insert_eq (A T:Finset Γ) (z:Γ) :
    A+insert z T=(A+T)∪(A+{z}) := by
  rw [insert_eq,Finset.add_union,union_comm]

/-- Petridis's elementary translate induction, with the minimizing ratio
stated as its actual finite-cardinality inequality. -/
theorem petridis_translate (A B:Finset Γ) (r:ℚ)
    (_hr:0≤r) (hmin:∀Y⊆A,r*(Y.card:ℚ)≤((Y+B).card:ℚ))
    (heq:((A+B).card:ℚ)=r*(A.card:ℚ)) :
    ∀T:Finset Γ,((A+B+T).card:ℚ)≤r*((A+T).card:ℚ) := by
  intro T
  induction T using Finset.induction_on with
  | empty => simp
  | @insert z T hz ih =>
    let Y:=A.filter (fun x=>x+z∈A+T)
    have hYA:Y⊆A:=filter_subset _ _
    have hI:(A+{z})∩(A+T)=Y+{z}:=translated_inter z
    have hcard :
        ((A+insert z T).card:ℚ)+(Y.card:ℚ)
        =((A+T).card:ℚ)+(A.card:ℚ) := by
      have h:=card_union_add_card_inter (A+T) (A+{z})
      rw [inter_comm,hI,Finset.card_add_singleton,Finset.card_add_singleton,←add_insert_eq] at h
      exact_mod_cast h
    have hYB : (Y+B)+{z} ⊆ ((A+B)+T)∩((A+B)+{z}) := by
      intro x hx
      obtain ⟨w,hw,b,hb,rfl⟩:=mem_add.mp hx
      simp only [mem_singleton] at hb
      subst b
      obtain ⟨y,hy,v,hv,rfl⟩:=mem_add.mp hw
      obtain ⟨hyA,hyT⟩:=mem_filter.mp hy
      obtain ⟨a,ha,t,ht,he⟩:=mem_add.mp hyT
      refine mem_inter.mpr ⟨?_,?_⟩
      · refine mem_add.mpr ⟨a+v,mem_add.mpr ⟨a,ha,v,hv,rfl⟩,t,ht,?_⟩
        calc
          a+v+t=(a+t)+v:=by abel
          _=(y+z)+v:=by rw [he]
          _=y+v+z:=by abel
      · exact mem_add.mpr ⟨y+v,mem_add.mpr ⟨y,hyA,v,hv,rfl⟩,z,by simp,rfl⟩
    have hb :
        ((A+B+insert z T).card:ℚ)+((Y+B).card:ℚ)
        ≤ ((A+B+T).card:ℚ)+((A+B).card:ℚ) := by
      have hh:=card_union_add_card_inter ((A+B)+T) ((A+B)+{z})
      rw [←add_insert_eq,Finset.card_add_singleton] at hh
      have hm:=card_le_card hYB
      rw [Finset.card_add_singleton] at hm
      exact_mod_cast (show (A+B+insert z T).card+(Y+B).card≤
          (A+B+T).card+(A+B).card by omega)
    nlinarith [hmin Y hYA,ih,heq,congrArg (fun x:ℚ=>r*x) hcard]

theorem minimum_expansion_subset (A B:Finset Γ) (hA:A.Nonempty) :
    ∃X:Finset Γ, X.Nonempty ∧ X⊆A ∧
      (((X+B).card:ℚ)/(X.card:ℚ)≤((A+B).card:ℚ)/(A.card:ℚ)) ∧
      ∀Y⊆X, (((X+B).card:ℚ)/(X.card:ℚ))*(Y.card:ℚ)≤((Y+B).card:ℚ) := by
  classical
  let choices:=A.powerset.erase ∅
  have hA':A∈choices:=mem_erase.mpr ⟨hA.ne_empty,mem_powerset_self _⟩
  obtain ⟨X,hX,hmin⟩:=exists_min_image choices
    (fun T=>((T+B).card:ℚ)/(T.card:ℚ)) ⟨A,hA'⟩
  obtain ⟨hXne,hXs⟩:=mem_erase.mp hX
  have hXn:X.Nonempty:=nonempty_iff_ne_empty.mpr hXne
  have hXsubset:X⊆A:=mem_powerset.mp hXs
  refine ⟨X,hXn,hXsubset,hmin A hA',?_⟩
  intro Y hY
  by_cases hy:Y=∅
  · subst Y
    simp
  · have hy':Y∈choices:=mem_erase.mpr ⟨hy,mem_powerset.mpr (hY.trans hXsubset)⟩
    have hh:=hmin Y hy'
    exact (le_div_iff₀ (by exact_mod_cast (nonempty_iff_ne_empty.mpr hy).card_pos)).mp hh

/-- The iterated sumset bound for a nonempty minimizing subset. -/
theorem pluennecke_finite (A B:Finset Γ) (hA:A.Nonempty) (d:ℕ) :
    ∃X:Finset Γ, X.Nonempty ∧ X⊆A ∧
      ((X+sumPower B d).card:ℚ) ≤
        (((A+B).card:ℚ)/(A.card:ℚ))^d*(X.card:ℚ) := by
  obtain ⟨X,hX,hXA,hmin,hsub⟩:=minimum_expansion_subset A B hA
  let r:=((X+B).card:ℚ)/(X.card:ℚ)
  let R:=((A+B).card:ℚ)/(A.card:ℚ)
  have hr:0≤r:=by unfold r; positivity
  have hrR:r≤R:=hmin
  have hEq:((X+B).card:ℚ)=r*(X.card:ℚ):=by
    unfold r
    rw [div_mul_cancel₀ _ (by exact_mod_cast hX.card_ne_zero)]
  have hp:=petridis_translate X B r hr hsub hEq
  have hpow : ∀j:ℕ, ((X+sumPower B j).card:ℚ)≤r^j*(X.card:ℚ) := by
    intro j
    induction j with
    | zero => simp [sumPower,Finset.card_add_singleton]
    | succ j ih =>
      rw [sumPower_succ]
      have he:X+(sumPower B j+B)=(X+B)+sumPower B j:=by abel
      rw [he,pow_succ]
      exact (hp _).trans (by
        have h:=mul_le_mul_of_nonneg_left ih hr
        calc
          r*((X+sumPower B j).card:ℚ)≤r*(r^j*(X.card:ℚ)):=h
          _=r^j*r*(X.card:ℚ):=by ring)
  refine ⟨X,hX,hXA,(hpow d).trans ?_⟩
  have hc : (0:ℚ)≤(X.card:ℚ) := Nat.cast_nonneg _
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hr hrR d) hc

end Sumsets

end ErdosSos1986.P2
