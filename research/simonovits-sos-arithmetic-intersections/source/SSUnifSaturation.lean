module
public import SSUnifSaturationFamily
@[expose] public section
namespace SimonovitsSos
open Finset Erdos272Prior
open scoped Classical

theorem us_upper_sum {k n : ℕ} (hk : 2≤k) (hkn : k≤n) :
    (∑ d∈Icc 1 n, upperCell n d)
      ≤ (uSatFamily k n).card + 27*(k-1)*n*(uSatCut k n+1) := by
  classical
  let H := uSatCut k n
  let r := k-1
  have hHn : H≤n := (Nat.sqrt_le_self _).trans (Nat.div_le_self _ _)
  have hsplit : Icc 1 n = Icc 1 H ∪ Icc (H+1) n := by
    ext x; simp only [mem_union,mem_Icc];omega
  have hdj : Disjoint (Icc 1 H) (Icc (H+1) n) := by
    apply disjoint_left.mpr
    intro x hx hy
    obtain ⟨_,hx⟩:=mem_Icc.mp hx
    obtain ⟨hy,_⟩:=mem_Icc.mp hy
    omega
  have hs : (∑ d∈Icc 1 H, upperCell n d) ≤
      (∑ d∈Icc 1 H, ((uSatParams k n d).card+20*r*n)) := by
    apply sum_le_sum
    intro d hd
    exact us_small_loss (by omega) (mem_Icc.mp hd).1 hk
  have hc : (Icc 1 H).card=H := by simp [Nat.card_Icc]
  have he : (∑ d∈Icc 1 H, ((uSatParams k n d).card+20*r*n)) =
      (uSatFamily k n).card + H*(20*r*n) := by
    rw [sum_add_distrib,us_family_card hk]
    simp [hc,H]
  rw [he] at hs
  rw [hsplit,sum_union hdj]
  have ht := us_large_sum hk hkn
  change (∑ d∈Icc (H+1) n, upperCell n d)≤7*r*n*(H+1) at ht
  change _ ≤ (uSatFamily k n).card+27*r*n*(H+1)
  nlinarith

/-- A single absolute constant for the sum of the actual directional deficits
of every simultaneous k,n extremizer with 2≤k<n. No fixed-k constant is reused. -/
theorem uniform_deficit_all : ∃ B : ℕ, 1≤B ∧ ∀ k n : ℕ, ∀ F : Finset (Finset ℕ),
    2≤k → k<n → IsExtremalK k n F →
      2≤F.card ∧ deficit n F ≤ B*n*(k-1)*((n/(k-1)).sqrt+1) := by
  classical
  obtain ⟨C,hC⟩:=croat_bound
  refine ⟨27+4*C,by omega,?_⟩
  intro k n F hk hkn hF
  have hbig := extremal_card_two hk (by omega) hF
  refine ⟨hbig,?_⟩
  have hir : deficit n F + (apPart F).card = (∑ d∈Icc 1 n,upperCell n d) := by
    rw [apPart_card_sum hF.1 hbig hk]
    unfold deficit
    rw [←sum_add_distrib]
    apply sum_congr rfl
    intro d hd
    exact Nat.sub_add_cancel (apDir_upper hF.1 (mem_Icc.mp hd).1)
  let H := uSatCut k n
  let r := k-1
  have hr : 1≤r := by dsimp [r];omega
  have hu:=us_upper_sum hk (Nat.le_of_lt hkn)
  have hc := hC k n F hk hF.1
  have hm:=hF.2 (uSatFamily k n) (us_family_ok hk)
  have hpart:=apPart_add_croatPart F
  have hs := us_cut_sqrt_bound (n:=n) hk
  change n.sqrt ≤ r*(H+1) at hs
  have hfactor : n.sqrt+1≤2*(r*(H+1)) := by nlinarith [Nat.zero_le (r*H)]
  have hdouble : n+1≤2*n := by omega
  have hcn : C*(n+1)*(n.sqrt+1) ≤ (4*C)*n*r*(H+1) := by
    have hh:=Nat.mul_le_mul (Nat.mul_le_mul_left C hdouble) hfactor
    nlinarith
  have hct := hc.trans hcn
  change (∑ d∈Icc 1 n,upperCell n d)≤(uSatFamily k n).card+27*r*n*(H+1) at hu
  change deficit n F ≤ (27+4*C)*n*r*(H+1)
  have he : (27+4*C)*n*r*(H+1) = 27*r*n*(H+1)+(4*C)*n*r*(H+1) := by ring
  rw [he]
  omega

theorem uniform_deficit_small : ∃ B N : ℕ, 1≤B ∧ ∀ k n : ℕ, ∀ F : Finset (Finset ℕ),
    2≤k → k≤n → N≤n → 4096≤n/(k-1) → IsExtremalK k n F →
      2≤F.card ∧ deficit n F ≤ B*n*(k-1)*((n/(k-1)).sqrt+1) := by
  obtain ⟨B,hB,h⟩:=uniform_deficit_all
  refine ⟨B,0,hB,?_⟩
  intro k n F hk hkn _ hg hF
  have hz : 0<k-1 := by omega
  have hd := (Nat.le_div_iff_mul_le hz).mp hg
  exact h k n F hk (by omega) hF

end SimonovitsSos

