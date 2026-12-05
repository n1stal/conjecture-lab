module
public import FSSSelectors
public import FSSIntervals
@[expose] public section
namespace FSS1986
open Finset
open scoped Classical BigOperators

/-- Every complement-free family in a nonempty binary cube extends to
a complement selector, by taking a preferred head bit for unused pairs. -/
theorem extend_selector {α : Type*} [Fintype α] [DecidableEq α]
    (head:α) (P:Finset (α→Bool))
    (hP:∀w∈P,compWord w∉P) :
    ∃H:Finset (α→Bool),ComplementSelector H ∧ P⊆H := by
  classical
  let H:Finset (α→Bool):=univ.filter (fun w=>w∈P ∨ (compWord w∉P ∧ w head=true))
  refine ⟨H,?_,?_⟩
  · intro w
    have hnot : w∈P→compWord w∉P:=hP w
    have hnot' : compWord w∈P→w∉P:=by
      intro hh
      simpa using hP (compWord w) hh
    simp only [H,mem_filter,mem_univ,true_and,compWord_involutive]
    have hc : compWord w head = !w head := rfl
    rw [hc]
    by_cases hw : w∈P <;> by_cases hcw : compWord w∈P <;>
      cases hbit : w head <;> simp_all
  · intro w hw
    exact mem_filter.mpr ⟨mem_univ _,Or.inl hw⟩

theorem full_product_card_twice {q : ℕ} {V:Fin q→Type*}
    [∀i,Fintype (V i)] [∀i,DecidableEq (V i)]
    (H:∀i,Finset (V i→Bool)) (hH:∀i,ComplementSelector (H i)) :
    (Fintype.piFinset H).card*2^q=Fintype.card (Word V) := by
  classical
  rw [Fintype.card_piFinset,Fintype.card_pi]
  calc
    (∏i:Fin q,(H i).card)*2^q =
        (∏i:Fin q,(H i).card)*(∏_i:Fin q,(2:ℕ)) := by simp
    _ = ∏i:Fin q,((H i).card*2) := by rw [Finset.prod_mul_distrib]
    _ = ∏i:Fin q,Fintype.card (V i→Bool) := by
      apply Finset.prod_congr rfl
      intro i _
      rw [Fintype.card_fun,Fintype.card_bool,Nat.mul_comm]
      exact selector_card_twice (hH i)

/-- At equality under actual agreement on every block, the family is a
full Cartesian product of local complement selectors. -/
theorem full_product_of_all_agree {q : ℕ} {V:Fin q→Type*}
    [∀i,Fintype (V i)] [∀i,DecidableEq (V i)] (head:∀i,V i)
    {F:Finset (Word V)} (hA:∀w∈F,∀u∈F,∀i,blockAgree w u i)
    (hC:F.card*2^q=Fintype.card (Word V)) :
    FullProductShape F := by
  classical
  let P : ∀i,Finset (V i→Bool) := fun i=>F.image (fun w=>w i)
  have hP : ∀i,∀w∈P i,compWord w∉P i := by
    intro i w hw hcw
    obtain ⟨u,hu,he⟩:=mem_image.mp hw
    obtain ⟨v,hv,he'⟩:=mem_image.mp hcw
    obtain ⟨j,hj⟩:=hA u hu v hv i
    have huj:=congrFun he j
    have hvj:=congrFun he' j
    rw [huj,hvj] at hj
    cases w j <;> simp_all [compWord]
  choose H hH hsub using fun i=>extend_selector (head i) (P i) (hP i)
  have hFsub : F⊆Fintype.piFinset H := by
    intro w hw
    apply Fintype.mem_piFinset.mpr
    intro i
    exact hsub i (mem_image.mpr ⟨w,hw,rfl⟩)
  have hEqCard : F.card=(Fintype.piFinset H).card := by
    apply Nat.eq_of_mul_eq_mul_right (by positivity : 0<2^q)
    rw [hC,full_product_card_twice H hH]
  have hEq : F=Fintype.piFinset H := eq_of_subset_of_card_le hFsub hEqCard.ge
  exact ⟨H,hH,fun w=>by rw [hEq,Fintype.mem_piFinset]⟩

theorem full_product_iff_all_max {q : ℕ} {V:Fin q→Type*}
    [∀i,Fintype (V i)] [∀i,DecidableEq (V i)] (head:∀i,V i)
    (hq:0<q) {F:Finset (Word V)} :
    CyclicMax q F ↔ FullProductShape F := by
  classical
  constructor
  · intro hF
    apply full_product_of_all_agree head (fun w hw u hu i=>?_) hF.2
    obtain ⟨s,hs⟩:=hF.1 w hw u hu
    exact hs i (by rw [run_all]; simp)
  · rintro ⟨H,hH,hMem⟩
    have heq : F=Fintype.piFinset H := by
      ext w
      rw [hMem,Fintype.mem_piFinset]
    refine ⟨?_,?_⟩
    · intro w hw u hu
      let s:Fin q:=⟨0,hq⟩
      refine ⟨s,?_⟩
      intro i _
      have hwi: w i∈H i:=(hMem w).mp hw i
      have hui: u i∈H i:=(hMem u).mp hu i
      by_contra h
      have he : u i=compWord (w i) := by
        funext j
        have hne : w i j ≠ u i j := fun he => h ⟨j,he⟩
        cases hwj : w i j <;> cases huj : u i j <;> simp_all [compWord]
      exact ((hH i (w i)).mp hwi) (by simpa [he] using hui)
    · rw [heq,full_product_card_twice H hH]

end FSS1986
