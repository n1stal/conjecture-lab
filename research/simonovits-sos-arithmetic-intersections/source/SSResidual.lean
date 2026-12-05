module
public import SSCounting
public import SSNearOverlap
public import SSNumerics
@[expose] public section
namespace SimonovitsSos
open Finset Erdos272Prior
open scoped Classical

private theorem slot_nonempty {A : Finset ℕ} (h : 2≤A.card) : 1≤A.offDiag.card := by
  obtain ⟨x,hx,y,hy,hxy⟩:=Finset.one_lt_card.mp (show 1<A.card by omega)
  exact Finset.card_pos.mpr ⟨(x,y),mem_offDiag.mpr ⟨hx,hy,hxy⟩⟩

private theorem slot_all {n : ℕ} {S : Finset ℕ} (h : S⊆Icc 1 n) (hs : n.sqrt≤S.card) :
    n.sqrt*(n.sqrt-1) ≤ (((Icc 1 n)∩S).offDiag).card := by
  rw [inter_eq_right.mpr h,offDiag_card]
  have he : S.card*(S.card-1)=S.card*S.card-S.card := by rw [Nat.mul_sub_left_distrib,Nat.mul_one]
  rw [←he]
  exact Nat.mul_le_mul hs (by omega)

theorem small_ref_total : ∃ K : ℕ, ∀ {n F}, Admissible n F →
    ∀ R∈F, R.card≤128 → F.card≤K*(n+1)*(n.sqrt+1) := by
  obtain ⟨C,hC⟩:=costly_pencil
  refine ⟨128^2*(C+1)+1,?_⟩
  intro n F hF R hRF hr
  classical
  let X:=F.erase R
  have hX : X⊆F := erase_subset _ _
  have hRU:=mem_powerset.mp (hF.1.1 hRF)
  have hc : X.card*1≤R.card*R.card*(C*(n.sqrt+1)+n/1) := by
    apply count_anchor_slots hX hRU
    · intro a ha b hb hab
      exact hC hF ha hb hab (by decide)
    · intro S hS
      have hSR : R≠S := (mem_erase.mp hS).1.symm
      exact slot_nonempty (hF.2.2 R hRF S (hX hS) hSR)
    · intro S hS a _ b _ _
      by_contra hn
      let K:=core (pencil F a b) a b S
      have hP : IsProg K := by
        change ¬(¬ IsProg K ∨ 1≤(S\K).card) at hn
        tauto
      have hsd : (S\K).card=0 := by
        change ¬(¬ IsProg K ∨ 1≤(S\K).card) at hn
        omega
      have he : S=K := by
        apply le_antisymm ?_ core_sub
        exact Finset.sdiff_eq_empty_iff_subset.mp (card_eq_zero.mp hsd)
      exact hF.2.1 S (hX hS) (he ▸ hP)
  simp only [Nat.mul_one,Nat.div_one] at hc
  have hu : X.card ≤ 128^2*((C+1)*(n+1)*(n.sqrt+1)) :=
    hc.trans (Nat.mul_le_mul (by nlinarith only [Nat.mul_le_mul hr hr]) (by
      nlinarith only [Nat.zero_le (C*n*(n.sqrt+1)),Nat.zero_le (n*n.sqrt)]))
  have he : X.card+1=F.card := card_erase_add_one hRF
  nlinarith only [hu,he,Nat.zero_le n,Nat.zero_le n.sqrt,Nat.zero_le (n*n.sqrt)]

theorem residual_total : ∃ C : ℕ, ∀ {n F}, Admissible n F →
    128≤n.sqrt → ∀ R∈F, (∀ S∈F,R.card≤S.card) → 128≤R.card →
    (F.filter (fun S=> ¬NearCount n R S)).card ≤ C*(n+1)*(n.sqrt+1) := by
  obtain ⟨C,hC⟩:=costly_pencil
  refine ⟨(C+100)+(20*C+1000),?_⟩
  intro n F hF hq R hRF hmin hr
  classical
  let X:=F.filter (fun S=> ¬NearCount n R S)
  let A:=X.filter (fun S=> S.card<n.sqrt)
  let B:=X.filter (fun S=> ¬(S.card<n.sqrt))
  have hX : X⊆F := filter_subset _ _
  have hA : A⊆X := filter_subset _ _
  have hB : B⊆X := filter_subset _ _
  have hRU : R⊆Icc 1 n:= mem_powerset.mp (hF.1.1 hRF)
  have haBound : A.card ≤ (C+100)*(n+1)*(n.sqrt+1) := by
    by_cases hR : R.card≤n.sqrt
    · have hp := count_anchor_slots (F:=F) (X:=A) (t:=R.card/20)
          (k:=1) (C:=C*(n.sqrt+1)+n/(R.card/20)) (hA.trans hX) hRU
          (fun _ ha _ hb hab=>hC hF ha hb hab (by omega))
      have hdeg : ∀ S∈A,1≤(R∩S).offDiag.card := by
        intro S hS
        by_cases he : R=S
        · subst S; rw [inter_self]; exact slot_nonempty (by omega)
        · exact slot_nonempty (hF.2.2 R hRF S (hX (hA hS)) he)
      have hraw := hp hdeg (by
        intro S hS a ha b hb hab
        by_contra hn
        have hminS:=hmin S (hX (hA hS))
        obtain ⟨hK,hsize⟩:=long_of_cheap hn (by omega)
        obtain ⟨P,hP⟩:=exists_longest_of_prog hK core_sub
        have hsub:=longest_contains_big_prog hP hK core_sub (by omega) hsize
        have hcard:=card_le_card hsub
        have haP:=hsub (mem_core_self_left (G:=pencil F a b) (b:=b) (mem_inter.mp ha).2)
        exact (mem_filter.mp (hA hS)).2 ⟨P,hP,by omega,Or.inr ⟨a,mem_inter.mpr ⟨haP,(mem_inter.mp ha).1⟩⟩⟩)
      simpa only [Nat.mul_one] using hraw.trans (small_numeric hr hR)
    · have he : A=∅:= Finset.eq_empty_iff_forall_notMem.mpr (by
        intro S hS
        have := hmin S (hX (hA hS))
        have := (mem_filter.mp hS).2
        omega)
      simp [he]
  have hbBound : B.card≤(20*C+1000)*(n+1)*(n.sqrt+1) := by
    have hu : Icc 1 n⊆Icc 1 n := fun _ h=>h
    have hp := count_anchor_slots (F:=F) (X:=B) (t:=n.sqrt/20)
      (k:=n.sqrt*(n.sqrt-1)) (C:=C*(n.sqrt+1)+n/(n.sqrt/20))
      (hB.trans hX) hu (fun _ ha _ hb hab=>hC hF ha hb hab (by omega))
    have hdeg : ∀ S∈B, n.sqrt*(n.sqrt-1) ≤ ((Icc 1 n ∩ S).offDiag).card :=
      fun S hS=>slot_all (mem_powerset.mp (hF.1.1 (hX (hB hS)))) (by
        have := (mem_filter.mp hS).2; omega)
    have hraw := hp hdeg (by
      intro S hS a ha b hb hab
      by_contra hn
      have hs : n.sqrt≤S.card := by have := (mem_filter.mp hS).2; omega
      obtain ⟨hK,hsize⟩:=long_of_cheap hn (by omega)
      obtain ⟨P,hP⟩:=exists_longest_of_prog hK core_sub
      have hpK:=hP.2.2 _ core_sub hK
      exact (mem_filter.mp (hB hS)).2 ⟨P,hP,by omega,Or.inl hs⟩)
    exact large_numeric hq (by simpa using hraw)
  have he : A.card+B.card=X.card := Finset.card_filter_add_card_filter_not (s:=X) (fun S=>S.card<n.sqrt)
  change X.card≤_
  calc X.card = A.card+B.card := he.symm
       _ ≤ _ := (Nat.add_le_add haBound hbBound).trans_eq (by ring)
end SimonovitsSos
