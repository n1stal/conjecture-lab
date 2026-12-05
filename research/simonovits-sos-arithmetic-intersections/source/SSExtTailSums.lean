module

public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Rat.Cast.Order
public import Mathlib.Data.Nat.GCD.Basic
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

@[expose] public section

namespace SimonovitsSos
open Finset

private def invN (a : ℕ) : ℚ := 1/(a:ℚ)
private def invSq (a : ℕ) : ℚ := 1/(a:ℚ)^2

private theorem invN_nonneg (a : ℕ) : 0 ≤ invN a := by unfold invN; positivity
private theorem invSq_nonneg (a : ℕ) : 0 ≤ invSq a := by unfold invSq; positivity

/-- Finite reciprocal-square tail, proved by elementary telescoping. -/
private theorem invSq_range (a m : ℕ) (ha : 0<a) :
    (∑ j ∈ range m, invSq (a+j)) ≤ 2*invN a-2*invN (a+m) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [sum_range_succ]
    have hx : (1:ℚ) ≤ ((a+m:ℕ):ℚ) := by exact_mod_cast (show 1≤a+m by omega)
    have hx0 : (0:ℚ) < ((a+m:ℕ):ℚ) := by linarith
    have hstep : invSq (a+m) ≤ 2*invN (a+m)-2*invN (a+m+1) := by
      unfold invSq invN
      push_cast
      have hpos : (0:ℚ)<(a:ℚ)+m := by exact_mod_cast (show 0<a+m by omega)
      have h1 : (1:ℚ) ≤ (a:ℚ)+m := by exact_mod_cast (show 1≤a+m by omega)
      have he : 2*(1/((a:ℚ)+m))-2*(1/((a:ℚ)+m+1)) =
          2/(((a:ℚ)+m)*((a:ℚ)+m+1)) := by
        field_simp [hpos.ne', (show (a:ℚ)+m+1≠0 by positivity)]; ring
      rw [he]
      apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
      nlinarith [mul_nonneg (sub_nonneg.mpr h1) hpos.le]
    simpa only [Nat.succ_eq_add_one, Nat.add_assoc] using
      (show (∑ j ∈ range m, invSq (a+j))+invSq (a+m) ≤
        2*invN a-2*invN (a+m+1) by linarith)

private theorem invSq_Icc (a L : ℕ) (ha : 0<a) :
    (∑ j ∈ Icc a L, invSq j) ≤ 2*invN a := by
  have he : (∑ j ∈ range (L+1-a), invSq (a+j)) =
      ∑ j ∈ Icc a L, invSq j := by
    classical
    refine sum_bij (fun j _ => a+j) ?_ ?_ ?_ ?_
    · intro j hj
      have h := mem_range.mp hj
      exact mem_Icc.mpr (by omega)
    · intro j _ k _ hk
      omega
    · intro j hj
      obtain ⟨hlo,hhi⟩:=mem_Icc.mp hj
      exact ⟨j-a,mem_range.mpr (by omega),by omega⟩
    · intro j _
      rfl
  rw [← he]
  exact (invSq_range a (L+1-a) ha).trans
    (by linarith [invN_nonneg (a+(L+1-a))])

private theorem sum_map_le {α β : Type*} [DecidableEq β]
    (S : Finset α) (T : Finset β) (i : α→β)
    (f : α→ℚ) (g : β→ℚ)
    (hi : ∀ a∈S,i a∈T)
    (hinj : Set.InjOn i S)
    (hs : ∀ a∈S,f a≤g (i a))
    (hg : ∀ b∈T,0≤g b) :
    (∑ a∈S,f a) ≤ ∑ b∈T,g b := by
  classical
  calc
    _ ≤ ∑ a∈S,g (i a) := sum_le_sum hs
    _ = ∑ b∈S.image i,g b := (sum_image hinj).symm
    _ ≤ ∑ b∈T,g b := sum_le_sum_of_subset_of_nonneg
        (by
          intro b hb
          obtain ⟨a,ha,rfl⟩:=mem_image.mp hb
          exact hi a ha)
        (fun b hb _ => hg b hb)

private theorem filter_Icc_lower {a L : ℕ} (ha : 1≤a) :
    (Icc 1 L).filter (fun x=>a≤x)=Icc a L := by
  ext x
  simp only [mem_filter,mem_Icc]
  omega

private def tripleW (z : ℕ×ℕ×ℕ) : ℚ := invSq z.1 * invN z.2.1 * invSq z.2.2

/-- The two triangle tail slices uniformly cost at most a reciprocal
cutoff: no infinite series, logarithm or numerical approximation. -/
private theorem triangleBox (R L : ℕ) (hR : 0<R) :
    (∑ t∈Icc 1 L,∑ a∈Icc 1 L,∑ b∈Icc 1 L,
      if a≤b ∧ (R≤t ∨ R≤a) then tripleW (t,a,b) else 0)
      ≤ 16*invN R := by
  classical
  let B := Icc 1 L
  change (∑ t∈B,∑ a∈B,∑ b∈B,
      if a≤b ∧ (R≤t ∨ R≤a) then tripleW (t,a,b) else 0)
        ≤ 16*invN R
  have hinner (t a : ℕ) (ha : a∈B) :
      (∑ b∈B,if a≤b ∧ (R≤t ∨ R≤a) then tripleW (t,a,b) else 0) ≤
      if R≤t ∨ R≤a then 2*invSq t*invSq a else 0 := by
    have ha1 : 1≤a := (mem_Icc.mp ha).1
    by_cases hp : R≤t ∨ R≤a
    · simp only [hp, and_true, ite_true]
      rw [← sum_filter, show B.filter (fun b=>a≤b)=Icc a L from filter_Icc_lower ha1]
      simp only [tripleW]
      rw [← mul_sum]
      calc
        _ ≤ invSq t*invN a*(2*invN a) :=
          mul_le_mul_of_nonneg_left (invSq_Icc a L (by omega))
            (mul_nonneg (invSq_nonneg t) (invN_nonneg a))
        _ = _ := by unfold invSq invN; ring
    · simp [hp]
  have hA : (∑ t∈B,∑ a∈B,
      if R≤t ∨ R≤a then 2*invSq t*invSq a else 0) ≤
      (∑ t∈B,∑ a∈B,if R≤t then 2*invSq t*invSq a else 0)+
      (∑ t∈B,∑ a∈B,if R≤a then 2*invSq t*invSq a else 0) := by
    rw [← sum_add_distrib]
    apply sum_le_sum
    intro t ht
    rw [← sum_add_distrib]
    apply sum_le_sum
    intro a ha
    have hp : 0≤2*invSq t*invSq a :=
      mul_nonneg (mul_nonneg (by norm_num) (invSq_nonneg t)) (invSq_nonneg a)
    by_cases ht' : R≤t <;> by_cases ha' : R≤a <;> simp [ht',ha',hp]
  have hFirst : (∑ t∈B,∑ a∈B,if R≤t then 2*invSq t*invSq a else 0)
      ≤ 8*invN R := by
    calc
      _ = ∑ t∈Icc R L,∑ a∈B,2*invSq t*invSq a := by
        rw [← show B.filter (fun t=>R≤t)=Icc R L from filter_Icc_lower (by omega),
          sum_filter]
        apply sum_congr rfl
        intro t _
        by_cases hh : R≤t <;> simp [hh]
      _ = (2*(∑ t∈Icc R L,invSq t))*(∑ a∈B,invSq a) := by
        simp_rw [← mul_sum]
        rw [← sum_mul,← mul_sum]
      _ ≤ (2*(2*invN R))*(2*invN 1) := by
        apply mul_le_mul
        · exact mul_le_mul_of_nonneg_left (invSq_Icc R L hR) (by norm_num)
        · exact invSq_Icc 1 L (by omega)
        · exact sum_nonneg (fun a _=>invSq_nonneg a)
        · exact mul_nonneg (by norm_num) (mul_nonneg (by norm_num) (invN_nonneg R))
      _ = 8*invN R := by norm_num [invN]; ring
  have hSecond : (∑ t∈B,∑ a∈B,if R≤a then 2*invSq t*invSq a else 0)
      ≤ 8*invN R := by
    rw [sum_comm]
    calc
      _ = ∑ a∈B,∑ t∈B,if R≤a then 2*invSq a*invSq t else 0 := by
        apply sum_congr rfl
        intro a _
        apply sum_congr rfl
        intro t _
        split <;> ring
      _ ≤ 8*invN R := hFirst
  have hI : (∑ t∈B,∑ a∈B,∑ b∈B,
      if a≤b ∧ (R≤t ∨ R≤a) then tripleW (t,a,b) else 0) ≤
      ∑ t∈B,∑ a∈B,if R≤t ∨ R≤a then 2*invSq t*invSq a else 0 := by
    apply sum_le_sum
    intro t ht
    exact sum_le_sum (fun a ha => hinner t a ha)
  linarith [hI,hA,hFirst,hSecond]

/-- Elementary finite estimate for the gcd kernel in the strong-step
tail.  The natural cutoff is R², the rational output is O(1/R). -/
theorem reciprocal_gcd_tail (R L : ℕ) (hR : 0<R) :
    (∑ g∈Icc (R*R) L,∑ h∈Icc (R*R) L,
      (Nat.gcd g h:ℚ)/((g:ℚ)*(h:ℚ)*(max g h:ℕ))) ≤ 32/(R:ℚ) := by
  classical
  let G := Icc (R*R) L
  let P := G.product G
  let Plo := P.filter (fun z : ℕ×ℕ=>z.1≤z.2)
  let Phi := P.filter (fun z : ℕ×ℕ=>z.2≤z.1)
  let f : ℕ×ℕ→ℚ := fun z=>(Nat.gcd z.1 z.2:ℚ)/((z.1:ℚ)*(z.2:ℚ)*(max z.1 z.2:ℕ))
  have fpos (z : ℕ×ℕ) : 0≤f z := by dsimp [f]; positivity
  have hfull : (∑ z∈P,f z) ≤ (∑ z∈Plo,f z)+(∑ z∈Phi,f z) := by
    dsimp [Plo,Phi]
    rw [sum_filter,sum_filter,← sum_add_distrib]
    apply sum_le_sum
    intro z _
    by_cases h1 : z.1≤z.2 <;> by_cases h2 : z.2≤z.1 <;>
      simp [h1,h2,fpos]
    exact False.elim (h1 (le_of_lt (lt_of_not_ge h2)))
  have hsym : (∑ z∈Phi,f z) = ∑ z∈Plo,f z := by
    refine sum_nbij Prod.swap ?_ ?_ ?_ ?_
    · intro z hz
      obtain ⟨hp,hle⟩:=mem_filter.mp hz
      obtain ⟨h1,h2⟩:=mem_product.mp hp
      exact mem_filter.mpr ⟨mem_product.mpr ⟨h2,h1⟩,hle⟩
    · intro a ha b hb he
      exact Prod.swap_injective he
    · intro z hz
      refine ⟨z.swap,?_,by simp⟩
      obtain ⟨hp,hle⟩:=mem_filter.mp hz
      obtain ⟨h1,h2⟩:=mem_product.mp hp
      exact mem_filter.mpr ⟨mem_product.mpr ⟨h2,h1⟩,hle⟩
    · intro z hz
      dsimp [f]
      rw [Nat.gcd_comm, max_comm]
      ring
  let B := Icc 1 L
  let T := B.product (B.product B)
  let i : ℕ×ℕ→ℕ×ℕ×ℕ := fun z =>
    (Nat.gcd z.1 z.2,z.1/Nat.gcd z.1 z.2,z.2/Nat.gcd z.1 z.2)
  let W : ℕ×ℕ×ℕ→ℚ := fun z =>
    if z.2.1≤z.2.2 ∧ (R≤z.1 ∨ R≤z.2.1) then tripleW z else 0
  have hdata (z : ℕ×ℕ) (hz : z∈Plo) :
      let t:=Nat.gcd z.1 z.2
      let a:=z.1/t
      let b:=z.2/t
      0<t ∧ t≤L ∧ 0<a ∧ a≤L ∧ 0<b ∧ b≤L ∧ a≤b ∧
      (R≤t ∨ R≤a) ∧ a*t=z.1 ∧ b*t=z.2 := by
    obtain ⟨hprod,hle⟩:=mem_filter.mp hz
    obtain ⟨hg,hh⟩:=mem_product.mp hprod
    obtain ⟨hglo,hghi⟩:=mem_Icc.mp hg
    obtain ⟨hhlo,hhhi⟩:=mem_Icc.mp hh
    have hg0 : 0<z.1 := lt_of_lt_of_le (Nat.mul_pos hR hR) hglo
    have hh0 : 0<z.2 := lt_of_lt_of_le (Nat.mul_pos hR hR) hhlo
    let t:=Nat.gcd z.1 z.2
    let a:=z.1/t
    let b:=z.2/t
    have ht : 0<t := Nat.gcd_pos_of_pos_left _ hg0
    have hta : t≤z.1 := Nat.gcd_le_left _ hg0
    have htb : t≤z.2 := by dsimp [t]; rw [Nat.gcd_comm]; exact Nat.gcd_le_left _ hh0
    have he1 : a*t=z.1 := Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)
    have he2 : b*t=z.2 := Nat.div_mul_cancel (Nat.gcd_dvd_right _ _)
    have ha0 : 0<a := Nat.div_pos hta ht
    have hb0 : 0<b := Nat.div_pos htb ht
    have hab : a≤b := Nat.div_le_div_right hle
    have hlarge : R≤t ∨ R≤a := by
      by_contra! hc
      have hl1 : a*t<a*R := Nat.mul_lt_mul_of_pos_left hc.1 ha0
      have hl2 : a*R≤R*R := Nat.mul_le_mul_right R (Nat.le_of_lt hc.2)
      omega
    exact ⟨ht,hta.trans hghi,ha0,(Nat.div_le_self _ _).trans hghi,
      hb0,(Nat.div_le_self _ _).trans hhhi,hab,hlarge,he1,he2⟩
  have hmap : ∀ z∈Plo,i z∈T := by
    intro z hz
    obtain ⟨ht,htL,ha,haL,hb,hbL,_,_,_,_⟩:=hdata z hz
    change (Nat.gcd z.1 z.2,z.1/Nat.gcd z.1 z.2,z.2/Nat.gcd z.1 z.2) ∈
      (Icc 1 L).product ((Icc 1 L).product (Icc 1 L))
    exact mem_product.mpr ⟨mem_Icc.mpr ⟨ht,htL⟩,
      mem_product.mpr ⟨mem_Icc.mpr ⟨ha,haL⟩,mem_Icc.mpr ⟨hb,hbL⟩⟩⟩
  have hinj : Set.InjOn i Plo := by
    intro z hz z' hz' he
    obtain ⟨_,_,_,_,_,_,_,_,he1,he2⟩:=hdata z hz
    obtain ⟨_,_,_,_,_,_,_,_,he1',he2'⟩:=hdata z' hz'
    have h1 := congrArg (fun w : ℕ×ℕ×ℕ=>w.2.1*w.1) he
    have h2 := congrArg (fun w : ℕ×ℕ×ℕ=>w.2.2*w.1) he
    change z.1 / Nat.gcd z.1 z.2 * Nat.gcd z.1 z.2 =
      z'.1 / Nat.gcd z'.1 z'.2 * Nat.gcd z'.1 z'.2 at h1
    change z.2 / Nat.gcd z.1 z.2 * Nat.gcd z.1 z.2 =
      z'.2 / Nat.gcd z'.1 z'.2 * Nat.gcd z'.1 z'.2 at h2
    rw [he1,he1'] at h1
    rw [he2,he2'] at h2
    exact Prod.ext h1 h2
  have hval : ∀ z∈Plo,f z≤W (i z) := by
    intro z hz
    obtain ⟨ht,_,ha,_,hb,_,hab,hlarge,he1,he2⟩:=hdata z hz
    have hle : z.1≤z.2 := (mem_filter.mp hz).2
    let t:=Nat.gcd z.1 z.2
    let a:=z.1/t
    let b:=z.2/t
    change 0<t at ht
    change 0<a at ha
    change 0<b at hb
    change a≤b at hab
    change R≤t ∨ R≤a at hlarge
    change a*t=z.1 at he1
    change b*t=z.2 at he2
    change (t:ℚ)/((z.1:ℚ)*(z.2:ℚ)*(max z.1 z.2:ℕ)) ≤
      if a≤b ∧ (R≤t ∨ R≤a) then tripleW (t,a,b) else 0
    rw [ite_eq_left ⟨hab,hlarge⟩, max_eq_right hle]
    have hq1 : (a:ℚ)*(t:ℚ)=z.1 := by exact_mod_cast he1
    have hq2 : (b:ℚ)*(t:ℚ)=z.2 := by exact_mod_cast he2
    rw [← hq1,← hq2]
    apply le_of_eq
    unfold tripleW invSq invN
    dsimp
    have htq : (0:ℚ)<t := by exact_mod_cast ht
    have haq : (0:ℚ)<a := by exact_mod_cast ha
    have hbq : (0:ℚ)<b := by exact_mod_cast hb
    field_simp [htq.ne',haq.ne',hbq.ne']
  have hposW (z : ℕ×ℕ×ℕ) : 0≤W z := by
    dsimp [W]
    split
    · exact mul_nonneg (mul_nonneg (invSq_nonneg _) (invN_nonneg _)) (invSq_nonneg _)
    · exact le_rfl
  have hlo := sum_map_le Plo T i f W hmap hinj hval (fun z _=>hposW z)
  have htri : (∑ z∈T,W z) ≤ 16*invN R := by
    dsimp [T]
    rw [sum_product]
    simp_rw [sum_product]
    exact triangleBox R L hR
  change (∑ g∈G,∑ h∈G,f (g,h)) ≤ 32/(R:ℚ)
  rw [← sum_product']
  change (∑ z∈P,f z) ≤ 32/(R:ℚ)
  rw [hsym] at hfull
  unfold invN at htri
  simp only [div_eq_mul_inv,one_mul] at htri ⊢
  linarith [hfull,hlo,htri]

#print axioms reciprocal_gcd_tail
end SimonovitsSos
