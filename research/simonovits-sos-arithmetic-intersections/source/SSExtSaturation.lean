module
public import SSExtSaturationFamily
@[expose] public section
namespace SimonovitsSos
open Finset Erdos272Prior
open scoped Classical

theorem extremal_card_two {k n : ℕ} {F : Finset (Finset ℕ)} (hk : 2≤k)
    (hn : k+1≤n) (hF : IsExtremalK k n F) : 2≤F.card := by
  classical
  let A := Icc 1 k
  let B := Icc 1 (k+1)
  let G : Finset (Finset ℕ) := {A,B}
  have hAB : A⊆B := by
    intro x hx; exact mem_Icc.mpr ⟨(mem_Icc.mp hx).1,by have := (mem_Icc.mp hx).2; omega⟩
  have hBn : B⊆Icc 1 n := by
    intro x hx; exact mem_Icc.mpr ⟨(mem_Icc.mp hx).1,(mem_Icc.mp hx).2.trans hn⟩
  have hne : A≠B := by
    intro he
    have xB : k+1 ∈ B := mem_Icc.mpr ⟨by omega,le_rfl⟩
    have xA := he.symm ▸ xB
    have h : k+1≤k := (mem_Icc.mp xA).2
    omega
  have hA : A.card=k := by simp [A,Nat.card_Icc]
  have hs (S : Finset ℕ) (hm : S∈G) : A⊆S ∧ S⊆B ∧ IsProg S := by
    change S∈({A,B}:Finset (Finset ℕ)) at hm
    simp only [mem_insert,mem_singleton] at hm
    rcases hm with rfl|rfl
    · exact ⟨Finset.Subset.rfl,hAB,hasStep_prog (interval_hasStep (by omega : 1<k))⟩
    · exact ⟨hAB,Finset.Subset.rfl,hasStep_prog (interval_hasStep (by omega : 1<k+1))⟩
  have hmin {S T : Finset ℕ} (hS : S∈G) (hT : T∈G) : k≤(S∩T).card := by
    rw [← hA]
    apply card_le_card
    intro x hx
    exact mem_inter.mpr ⟨(hs S hS).1 hx,(hs T hT).1 hx⟩
  have hG : AdmissibleK k n G := by
    refine ⟨⟨?_,?_⟩,fun _ hS _ hT _ => hmin hS hT⟩
    · intro S hS; exact mem_powerset.mpr ((hs S hS).2.1.trans hBn)
    · intro S hS T hT _
      exact ap_inter_positive (hs S hS).2.2 (hs T hT).2.2 (hk.trans (hmin hS hT))
  have hu := hF.2 G hG
  simpa [G,hne] using hu

theorem sat_upper_sum {k n : ℕ} (hk : 2≤k) (hn : 1≤n) :
    (∑ d∈Icc 1 n, upperCell n d)
      ≤ (satFamily k n).card + (k^2+2*k+17)*n*(n.sqrt+1) := by
  classical
  let H := n.sqrt
  have hHn : H≤n := Nat.sqrt_le_self n
  have hsplit : Icc 1 n = Icc 1 H ∪ Icc (H+1) n := by
    ext x; simp only [mem_union,mem_Icc];omega
  have hdj : Disjoint (Icc 1 H) (Icc (H+1) n) := by
    apply disjoint_left.mpr
    intro x hx hy
    obtain ⟨_,hx⟩:=mem_Icc.mp hx
    obtain ⟨hy,_⟩:=mem_Icc.mp hy
    omega
  have hs : (∑ d∈Icc 1 H, upperCell n d) ≤
      (∑ d∈Icc 1 H, ((satParams k n d).card+(k^2+2*k+10)*n)) := by
    apply sum_le_sum
    intro d hd
    exact sat_small_loss hn (mem_Icc.mp hd).1 (mem_Icc.mp hd).2
  have hc : (Icc 1 H).card=H := by simp [Nat.card_Icc]
  have he : (∑ d∈Icc 1 H, ((satParams k n d).card+(k^2+2*k+10)*n)) =
      (satFamily k n).card + H*((k^2+2*k+10)*n) := by
    rw [sum_add_distrib,sat_family_card hk]
    simp [hc,H]
  rw [he] at hs
  rw [hsplit,sum_union hdj]
  have ht := sat_large_sum n hn
  change (∑ d∈Icc (H+1) n, upperCell n d)≤7*n*(H+1) at ht
  change _ ≤ (satFamily k n).card+(k^2+2*k+17)*n*(H+1)
  nlinarith

/-- Global saturation error for every *actual* fixed-k maximizer, against
the integer directional upper envelope.  Crooked rows are controlled by
the independently proved three-halves theorem, not an input assumption. -/
theorem extremal_deficit_small : ∀ k : ℕ, 2≤k → ∃ B N : ℕ, ∀ n, N≤n →
    ∀ F : Finset (Finset ℕ), IsExtremalK k n F →
      2≤F.card ∧ deficit n F ≤ B*n*(n.sqrt+1) := by
  classical
  obtain ⟨C,hC⟩:=croat_bound
  intro k hk
  refine ⟨k^2+2*k+17+2*C,k+1,?_⟩
  intro n hn F hF
  have hbig := extremal_card_two hk hn hF
  refine ⟨hbig,?_⟩
  have hir : deficit n F + (apPart F).card = (∑ d∈Icc 1 n,upperCell n d) := by
    rw [apPart_card_sum hF.1 hbig hk]
    unfold deficit
    rw [←sum_add_distrib]
    apply sum_congr rfl
    intro d hd
    exact Nat.sub_add_cancel (apDir_upper hF.1 (mem_Icc.mp hd).1)
  have hu:=sat_upper_sum hk (by omega : 1≤n)
  have hc := hC k n F hk hF.1
  have hm:=hF.2 (satFamily k n) (sat_family_ok hk)
  have hpart:=apPart_add_croatPart F
  have hcn : C*(n+1)*(n.sqrt+1) ≤ (2*C)*n*(n.sqrt+1) := by
    apply Nat.mul_le_mul_right
    have hdouble : n+1≤2*n := by omega
    nlinarith [Nat.mul_le_mul_left C hdouble]
  have hct := hc.trans hcn
  have he : (k^2+2*k+17+2*C)*n*(n.sqrt+1)
      = (k^2+2*k+17)*n*(n.sqrt+1)+(2*C)*n*(n.sqrt+1) := by ring
  rw [he]
  omega

end SimonovitsSos
