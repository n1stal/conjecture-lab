module
public import SSExtSaturationDir
@[expose] public section
namespace SimonovitsSos
open Finset Erdos272Prior
open scoped Classical

def satQ (n d : ℕ) : ℕ := n/d/2
def satParams (k n d : ℕ) : Finset (ℕ×ℕ) :=
  ((range (satQ n d)).product (range (satQ n d))).filter fun z =>
    k*d ≤ z.1 ∧ k*d ≤ z.2 ∧ k*n.sqrt ≤ max z.1 z.2

theorem sat_small_loss {k n d : ℕ} (hn : 1≤n) (hd : 0<d) (hD : d≤n.sqrt) :
    upperCell n d ≤ (satParams k n d).card + (k^2+2*k+10)*n := by
  classical
  let q := satQ n d
  let a := k*d
  let b := k*n.sqrt
  let A := (range q).product (range q)
  let X := (range a).product (range q)
  let Y := (range q).product (range a)
  let Z := (range b).product (range b)
  have hcover : A⊆ ((satParams k n d ∪ X) ∪ Y) ∪ Z := by
    intro z hz
    obtain ⟨h1,h2⟩ := Finset.mem_product.mp hz
    have h1' := Finset.mem_range.mp h1
    have h2' := Finset.mem_range.mp h2
    by_cases hL : a≤z.1
    · by_cases hR : a≤z.2
      · by_cases hM : b≤max z.1 z.2
        · exact mem_union_left _ (mem_union_left _ (mem_union_left _
              (mem_filter.mpr ⟨hz,hL,hR,hM⟩)))
        · apply mem_union_right; apply mem_product.mpr
          have h := Nat.lt_of_not_ge hM
          constructor <;> apply mem_range.mpr <;> omega
      · apply mem_union_left; apply mem_union_right
        exact mem_product.mpr ⟨h1,mem_range.mpr (by omega)⟩
    · apply mem_union_left; apply mem_union_left; apply mem_union_right
      exact mem_product.mpr ⟨mem_range.mpr (by omega),h2⟩
  have hh := card_le_card hcover
  have h1 := card_union_le (satParams k n d) X
  have h2 := card_union_le (satParams k n d∪X) Y
  have h3 := card_union_le ((satParams k n d∪X)∪Y) Z
  have hcard : q*q ≤ (satParams k n d).card + a*q+q*a+b*b := by
    have pcard (s t : ℕ) : ((range s).product (range t)).card=s*t := by
      calc _ = (range s).card*(range t).card := Finset.card_product _ _
           _ = _ := by simp
    simp only [A,X,Y,Z,pcard] at *
    omega
  have hu : upperCell n d ≤ (q+2)^2 := by
    have hhq : n/d+3 ≤ 2*(q+2) := by dsimp [q,satQ]; omega
    have hs : (n/d+3)^2 ≤ (2*(q+2))^2 := Nat.pow_le_pow_left hhq 2
    unfold upperCell
    have heq : (2*(q+2))^2=4*(q+2)^2 := by ring
    rw [heq] at hs
    have hdiv : (n/d+3)^2/4 ≤ (4*(q+2)^2)/4 := Nat.div_le_div_right hs
    simpa using hdiv
  have hq : q*d≤n := by
    apply (Nat.mul_le_mul_right _ (show q≤n/d from Nat.div_le_self _ _)).trans
    exact Nat.div_mul_le_self _ _
  have haq : a*q ≤ k*n := by dsimp [a];nlinarith [Nat.mul_le_mul_left k hq]
  have hb : b*b≤k^2*n := by dsimp [b]; nlinarith [Nat.mul_le_mul_left (k*k) (Nat.sqrt_le n)]
  have hqn : q≤n := by have := Nat.mul_le_mul_left q hd; nlinarith
  nlinarith [Nat.mul_comm q a]

private theorem sat_tail_telescope (n m : ℕ) (hm : 0<m) :
    (n/(m+1))^2 + n^2/(m+1) ≤ n^2/m := by
  let q := n/(m+1)
  let v := n^2/(m+1)
  have hq : q*(m+1)≤n := Nat.div_mul_le_self _ _
  have hv : v*(m+1)≤n^2 := Nat.div_mul_le_self _ _
  have hqq : q^2*m≤v := by
    apply (Nat.le_div_iff_mul_le (Nat.succ_pos m)).2
    have hs := Nat.pow_le_pow_left hq 2
    nlinarith [Nat.zero_le (q^2*(m+1))]
  change q^2+v≤_
  apply (Nat.le_div_iff_mul_le hm).2
  nlinarith

theorem sat_tail_squares (n H m : ℕ) (hH : 0<H) :
    (∑ d ∈ Icc (H+1) (H+m), (n/d)^2) + n^2/(H+m) ≤ n^2/H := by
  induction m with
  | zero =>
    have he : Icc (H+1) (H+0) = ∅ := by ext d; simp [mem_Icc] <;> omega
    simp [he]
  | succ m ih =>
    have hr : Icc (H+1) (H+(m+1)) = insert (H+m+1) (Icc (H+1) (H+m)) := by
      ext d; simp only [mem_Icc,mem_insert];omega
    have hn : H+m+1 ∉ Icc (H+1) (H+m) := by simp
    rw [hr, sum_insert hn]
    have ht:=sat_tail_telescope n (H+m) (by omega)
    have heq : H+(m+1)=H+m+1 := by omega
    rw [heq]
    omega

theorem sat_large_sum (n : ℕ) (hn : 1≤n) :
    (∑ d∈Icc (n.sqrt+1) n, upperCell n d) ≤ 7*n*(n.sqrt+1) := by
  let H := n.sqrt
  have hH : 1≤H := Nat.le_sqrt.mpr (by simpa using hn)
  have hHn : H≤n := Nat.sqrt_le_self n
  have ht := sat_tail_squares n H (n-H) hH
  have hsumn : H+(n-H)=n := by omega
  rw [hsumn] at ht
  have hb : n^2/H ≤ 4*n*H := by
    apply (Nat.div_le_iff_le_mul_add_pred hH).2
    have hs := Nat.sqrt_le_add n
    change n≤ H*H + H + H at hs
    have hs' : n≤4*(H*H) := by nlinarith [Nat.mul_le_mul_left H hH]
    have hprod := Nat.mul_le_mul_left n hs'
    have htarget : n^2≤4*n*H*H := by nlinarith
    rw [Nat.mul_comm H (4*n*H)]
    omega
  have hsingle : ∀ d : ℕ, upperCell n d≤(n/d)^2+3 := by
    intro d
    unfold upperCell
    have hq : (n/d+3)^2 ≤ 4*((n/d)^2+3) := by
      generalize n/d=t
      cases t with
      | zero => decide
      | succ t =>
        change ((t+1)+3)^2 ≤ 4*((t+1)^2+3)
        nlinarith [Nat.zero_le (t*t)]
    have z : (n/d+3)^2/4 ≤ (4*((n/d)^2+3))/4 := Nat.div_le_div_right hq
    simpa using z
  calc (∑ d∈Icc (n.sqrt+1) n, upperCell n d)
      ≤ ∑ d∈Icc (H+1) n, ((n/d)^2+3) := sum_le_sum (fun d _=> hsingle d)
    _ = (∑ d∈Icc (H+1) n,(n/d)^2) + (Icc (H+1) n).card*3 := by simp [sum_add_distrib]
    _ ≤ 7*n*(n.sqrt+1) := by
      have hc : (Icc (H+1) n).card≤n := by simp <;> omega
      have ht' : (∑ d∈Icc (H+1) n, (n/d)^2) ≤ 4*n*H := (Nat.le_add_right _ _).trans (ht.trans hb)
      change _≤7*n*(H+1)
      calc _ ≤ 4*n*H+n*3 := Nat.add_le_add ht' (Nat.mul_le_mul_right 3 hc)
           _ ≤ _ := by nlinarith [Nat.zero_le (n*H)]

end SimonovitsSos
