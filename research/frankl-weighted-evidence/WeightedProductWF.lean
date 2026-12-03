import LayersWF
import ProductWF
open scoped BigOperators
noncomputable section
namespace FranklWeighted
variable {α I : Type*} [Fintype α] [Fintype I]

def level (w : α → ℝ) (m : ℕ) (t : ℝ) : Finset (Fin m → α) :=
  Finset.univ.filter (fun a => t ≤ mass w a)

theorem level_perm_sum (w f : α → ℝ) {m : ℕ} (t : ℝ) (j k : Fin m) :
    ∑ a ∈ level w m t, f (a j) = ∑ a ∈ level w m t, f (a k) := by
  classical
  unfold level; rw [Finset.sum_filter, Finset.sum_filter]
  let e := Equiv.swap j k
  let E := Equiv.arrowCongr e (Equiv.refl α)
  apply Fintype.sum_equiv E
  intro a
  change (if t ≤ mass w a then f (a j) else 0) =
    (if t ≤ mass w (fun l => a (e.symm l)) then f (a (e.symm k)) else 0)
  have he : mass w (fun l => a (e.symm l)) = mass w a :=
    e.symm.prod_comp (fun l => w (a l))
  rw [he]; simp [e]

theorem level_sum_total (w f : α → ℝ) {m : ℕ} (t : ℝ) (j : Fin m) :
    ∑ a ∈ level w m t, total f a = m * ∑ a ∈ level w m t, f (a j) := by
  classical
  unfold total
  rw [Finset.sum_comm]
  calc
    _ = ∑ _k : Fin m, ∑ a ∈ level w m t, f (a j) := by
        apply Finset.sum_congr rfl
        intro k _; exact level_perm_sum w f t k j
    _ = _ := by simp

theorem level_upward {m : ℕ} (F : Type*) [Fintype F] [Preorder F]
    (w : F → ℝ) (h0 : ∀ a, 0 ≤ w a) (hmono : Monotone w)
    (a b : Fin m → F) (hab : a ≤ b) (t : ℝ) (ha : a ∈ level w m t) :
    b ∈ level w m t := by
  simp only [level,Finset.mem_filter,Finset.mem_univ,true_and] at ha ⊢
  exact ha.trans (Finset.prod_le_prod₀ (fun j _ => h0 (a j)) (fun j _ => hmono (hab j)))

theorem level_join_closed {m : ℕ} (F : Type*) [Fintype F] [SemilatticeSup F]
    (w : F → ℝ) (h0 : ∀ a, 0 ≤ w a) (hmono : Monotone w)
    (a b : Fin m → F) (t : ℝ) (ha : a ∈ level w m t) :
    a ⊔ b ∈ level w m t :=
  level_upward F w h0 hmono a (a ⊔ b) le_sup_left t ha

theorem product_variance (w : α → ℝ) (f : I → α → ℝ) (p : I → ℝ)
    (hn : ∑ x, w x = 1) (hp : ∀ i, ∑ x, w x * f i x = p i)
    (hbit : ∀ i x, (f i x)^2 = f i x) (m : ℕ) :
    EV w (fun a : Fin m → α => ∑ i, (total (fun x => f i x-p i) a)^2)
      ≤ (m : ℝ)*Fintype.card I/4 := by
  classical
  have one (i : I) := centred_moments w (fun x => f i x - p i) hn (by
    simp only [mul_sub,Finset.sum_sub_distrib,← Finset.sum_mul,hn,one_mul,hp,sub_self]) m
  have hb (i : I) : (∑ x, w x * (f i x-p i)^2) = p i - (p i)^2 := by
    calc
      _ = ∑ x, (w x * f i x - 2 * p i * (w x * f i x) + (p i)^2 * w x) := by
        apply Finset.sum_congr rfl
        intro x _
        have hh := hbit i x
        linear_combination w x * hh
      _ = _ := by
        simp only [Finset.sum_add_distrib,Finset.sum_sub_distrib,←Finset.mul_sum,hp,hn]
        ring
  calc
    _ = ∑ i, EV w (fun a : Fin m → α => (total (fun x => f i x-p i) a)^2) := by
      simp only [EV,Finset.mul_sum]
      rw [Finset.sum_comm]
    _ ≤ ∑ _i : I, (m:ℝ)/4 := by
      apply Finset.sum_le_sum
      intro i _
      rw [(one i).2,hb]
      have h := sq_nonneg (p i - 1/2)
      have hm : 0 ≤ (m:ℝ) := Nat.cast_nonneg _
      nlinarith [mul_nonneg hm h]
    _ = _ := by simp; ring

#print axioms level_join_closed
#print axioms product_variance

theorem finite_reduction (w : α → ℝ) (hw : ∀ a, 0 ≤ w a) (hn : ∑ a, w a = 1)
    (f : I → α → ℝ) (p : I → ℝ) (hp : ∀ i, ∑ x, w x * f i x = p i)
    (hbit : ∀ i x, (f i x)^2 = f i x) (m : ℕ) (hm : 0 < m)
    (ε : ℝ) (hε : 0 < ε) (hsize : (Fintype.card I:ℝ) ≤ 4*m*ε^2) :
    ∃ t : ℝ, 0 < t ∧ (level w m t).Nonempty ∧
      ∀ (i : I) (j : Fin m), (∑ a ∈ level w m t, f i (a j)) ≤
        (level w m t).card * (p i + ε) := by
  classical
  let d (i : I) (a : Fin m → α) := total (fun x => f i x - p i) a
  let q (a : Fin m → α) := ∑ i, (d i a)^2
  let L := (m:ℝ)*ε
  have hm' : (0:ℝ) < m := Nat.cast_pos.mpr hm
  have hL : 0 < L := mul_pos hm' hε
  have mass1 : ∑ a : Fin m → α, mass w a = 1 := by
    simpa [EV] using expect_const_one w hn m
  have massPos : ∃ a : Fin m → α, 0 < mass w a := by
    by_contra fail
    push Not at fail
    have H := Finset.sum_nonpos (s := (Finset.univ : Finset (Fin m → α)))
      (fun a _ => fail a)
    linarith
  have hq : EV w q ≤ L^2 := by
    have h := product_variance w f p hn hp hbit m
    change EV w q ≤ (m : ℝ)*Fintype.card I/4 at h
    apply h.trans
    dsimp [L]; nlinarith [mul_nonneg hm'.le (sub_nonneg.mpr hsize)]
  have hall : ∑ a : Fin m → α, mass w a * (q a - L^2) ≤ 0 := by
    simp only [mul_sub,Finset.sum_sub_distrib,← Finset.sum_mul,mass1,one_mul]
    exact sub_nonpos.mpr hq
  obtain ⟨t,ht,htn,hqsum⟩ := exists_good_positive_level (fun a : Fin m → α => mass w a)
    (fun a => q a-L^2) (fun a => Finset.prod_nonneg (fun j _ => hw (a j))) massPos hall
  let U := level w m t
  change (∑ a ∈ U, (q a-L^2)) ≤ 0 at hqsum
  rw [Finset.sum_sub_distrib] at hqsum
  have hQu : ∑ a ∈ U, q a ≤ (U.card:ℝ)*L^2 := by simpa using sub_nonpos.mp hqsum
  refine ⟨t,ht,htn,?_⟩
  intro i j
  have hsum : ∑ a ∈ U, 2*L*(d i a) ≤ (∑ a ∈ U, q a) + (U.card:ℝ)*L^2 := by
    calc
      _ ≤ ∑ a ∈ U, (q a+L^2) := Finset.sum_le_sum (by
        intro a _
        have hdi : (d i a)^2 ≤ q a := Finset.single_le_sum (fun k _ => sq_nonneg (d k a)) (Finset.mem_univ i)
        nlinarith [sq_nonneg (d i a - L)])
      _ = _ := by simp [Finset.sum_add_distrib]
  rw [← Finset.mul_sum] at hsum
  have hv : ∑ a ∈ U, d i a ≤ U.card*L := by
    by_contra hh
    push Not at hh
    nlinarith [mul_pos hL (sub_pos.mpr hh)]
  have hstat := level_sum_total w (fun x => f i x - p i) t j
  change (∑ a ∈ U, d i a) = (m:ℝ) * (∑ a ∈ U, (f i (a j)-p i)) at hstat
  rw [hstat, Finset.sum_sub_distrib] at hv
  simp only [Finset.sum_const,nsmul_eq_mul] at hv
  change (∑ a ∈ U, f i (a j)) ≤ U.card*(p i+ε)
  dsimp [L] at hv
  by_contra hh
  push Not at hh
  have hpos := mul_pos hm' (sub_pos.mpr hh)
  linarith only [hv, hpos]

#print axioms finite_reduction

end FranklWeighted
