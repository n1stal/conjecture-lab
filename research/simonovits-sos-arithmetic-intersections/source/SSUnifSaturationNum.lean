module
public import SSExtSaturation
@[expose] public section
namespace SimonovitsSos
open Finset Erdos272Prior
open scoped Classical

/-- Effective directional cutoff in the simultaneous k,n theorem. -/
def uSatCut (k n : ℕ) : ℕ := (n/(k-1)).sqrt

theorem us_cut_pos {k n : ℕ} (hk : 2≤k) (hkn : k≤n) : 1≤uSatCut k n := by
  apply Nat.le_sqrt.mpr
  apply (Nat.le_div_iff_mul_le (by omega : 0<k-1)).mpr
  simpa using (show k-1≤n by omega)

theorem us_cut_sq {k n : ℕ} : (uSatCut k n)*(uSatCut k n)*(k-1)≤n := by
  exact (Nat.mul_le_mul_right _ (Nat.sqrt_le _)).trans (Nat.div_mul_le_self _ _)

theorem us_cut_upper {k n : ℕ} (hk : 2≤k) :
    n≤(k-1)*(uSatCut k n+1)^2 := by
  let r:=k-1
  let H:=uSatCut k n
  have hr : 0<r := by dsimp [r];omega
  have ht := Nat.lt_mul_div_succ n hr
  have hs := Nat.sqrt_le_add (n/r)
  change n/r ≤ H*H+H+H at hs
  have hu : n/r+1 ≤ (H+1)^2 := by nlinarith
  have hm := Nat.mul_le_mul_left r hu
  change n≤r*(H+1)^2
  nlinarith

theorem us_cut_sqrt_bound {k n : ℕ} (hk : 2≤k) :
    n.sqrt ≤ (k-1)*(uSatCut k n+1) := by
  let r:=k-1
  let H:=uSatCut k n
  have hr : 1≤r := by dsimp [r];omega
  have ht:=us_cut_upper (n:=n) hk
  change n≤r*(H+1)^2 at ht
  have h1 : r≤r*r := by nlinarith [Nat.mul_le_mul_left r hr]
  have hn : n≤(r*(H+1))^2 := by nlinarith [Nat.mul_le_mul_right ((H+1)^2) h1]
  simpa using Nat.sqrt_le_sqrt hn

def uSatParams (k n d : ℕ) : Finset (ℕ×ℕ) :=
  ((range (satQ n d)).product (range (satQ n d))).filter fun z =>
    k*d ≤ z.1 ∧ k*d ≤ z.2 ∧ k*(uSatCut k n) ≤ max z.1 z.2

theorem us_small_loss {k n d : ℕ} (hn : 1≤n) (hd : 0<d) (hk : 2≤k) :
    upperCell n d ≤ (uSatParams k n d).card + 20*(k-1)*n := by
  classical
  let q := satQ n d
  let a := k*d
  let b := k*(uSatCut k n)
  let A := (range q).product (range q)
  let X := (range a).product (range q)
  let Y := (range q).product (range a)
  let Z := (range b).product (range b)
  have hcover : A⊆ ((uSatParams k n d ∪ X) ∪ Y) ∪ Z := by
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
  have h1 := card_union_le (uSatParams k n d) X
  have h2 := card_union_le (uSatParams k n d∪X) Y
  have h3 := card_union_le ((uSatParams k n d∪X)∪Y) Z
  have hcard : q*q ≤ (uSatParams k n d).card + a*q+q*a+b*b := by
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
  have hs := us_cut_sq (k:=k) (n:=n)
  let H:=uSatCut k n
  let r:=k-1
  have hr : 1≤r := by dsimp [r];omega
  have hkr : k≤2*r := by dsimp [r];omega
  change H*H*r≤n at hs
  have hm : (k*H)*(k*H) ≤ 4*r*n := by
    have h1 := Nat.pow_le_pow_left (Nat.mul_le_mul_right H hkr) 2
    have h2 := Nat.mul_le_mul_left (4*r) hs
    nlinarith
  have hb : b*b≤4*r*n := hm
  have hqn : q≤n := by have := Nat.mul_le_mul_left q hd; nlinarith
  have hN : n≤r*n := by nlinarith [Nat.mul_le_mul_right n hr]
  have hkN := Nat.mul_le_mul_right n hkr
  change upperCell n d ≤ (uSatParams k n d).card +20*r*n
  nlinarith [Nat.mul_comm q a]

theorem us_large_sum {k n : ℕ} (hk : 2≤k) (hkn : k≤n) :
    (∑ d∈Icc (uSatCut k n+1) n, upperCell n d) ≤ 7*(k-1)*n*(uSatCut k n+1) := by
  let H:=uSatCut k n
  let r:=k-1
  have hH : 1≤H := us_cut_pos hk hkn
  have hr : 1≤r := by dsimp [r];omega
  have hHn : H≤n := (Nat.sqrt_le_self _).trans (Nat.div_le_self _ _)
  have ht := sat_tail_squares n H (n-H) hH
  have hsumn : H+(n-H)=n := by omega
  rw [hsumn] at ht
  have hb : n^2/H ≤ 4*r*n*H := by
    apply (Nat.div_le_iff_le_mul_add_pred hH).2
    have hs:=us_cut_upper (n:=n) hk
    change n≤r*(H+1)^2 at hs
    have h1 : (H+1)^2≤4*(H*H) := by nlinarith [Nat.mul_le_mul_left H hH]
    have h2:=Nat.mul_le_mul_left r h1
    have h3:=Nat.mul_le_mul_left n (hs.trans h2)
    have htarget : n^2≤4*r*n*H*H := by nlinarith
    rw [Nat.mul_comm H (4*r*n*H)]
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
  calc (∑ d∈Icc (uSatCut k n+1) n, upperCell n d)
      ≤ ∑ d∈Icc (H+1) n, ((n/d)^2+3) := sum_le_sum (fun d _=> hsingle d)
    _ = (∑ d∈Icc (H+1) n,(n/d)^2) + (Icc (H+1) n).card*3 := by simp [sum_add_distrib]
    _ ≤ 7*(k-1)*n*(uSatCut k n+1) := by
      have hc : (Icc (H+1) n).card≤n := by simp <;> omega
      have ht' : (∑ d∈Icc (H+1) n, (n/d)^2) ≤ 4*r*n*H := (Nat.le_add_right _ _).trans (ht.trans hb)
      have hN : n≤r*n := by nlinarith [Nat.mul_le_mul_right n hr]
      change _≤7*r*n*(H+1)
      calc _ ≤ 4*r*n*H+n*3 := Nat.add_le_add ht' (Nat.mul_le_mul_right 3 hc)
           _ ≤ _ := by nlinarith [Nat.zero_le (r*n*H)]

end SimonovitsSos

