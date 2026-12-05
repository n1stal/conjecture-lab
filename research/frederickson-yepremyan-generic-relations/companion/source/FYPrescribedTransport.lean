module
public import FYBase
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Fintype.Pigeonhole
public import Mathlib.Tactic.Abel

@[expose] public section
noncomputable section
namespace FYGeneric.Prescribed
open Finset
open scoped BigOperators Classical

variable {K : Type*} [Field K] [Fintype K] {n : ℕ}
abbrev PairK (K : Type*) (n : ℕ) := V K n × V K n

def fibreMap (t : K) (x : PairK K n) : V K n := t • x.1 + x.2

def fibre (G : Finset (PairK K n)) (t : K) (z : V K n) :=
  G.filter (fun p => fibreMap t p = z)

def prune (D : ℕ) (t : K) (G : Finset (PairK K n)) :=
  G.filter (fun p => D < (fibre G t (fibreMap t p)).card)

theorem prune_subset (D : ℕ) (t : K) (G : Finset (PairK K n)) :
    prune D t G ⊆ G := by
  exact Finset.filter_subset _ _

theorem prune_card_loss (D : ℕ) (t : K) (G : Finset (PairK K n)) :
    G.card ≤ (prune D t G).card + D * Fintype.card (V K n) := by
  classical
  let B := G \ prune D t G
  have hB : B.card ≤ D * Fintype.card (V K n) := by
    calc
      B.card = ∑ z : V K n, (B.filter (fun p => fibreMap t p = z)).card := by
        exact Finset.card_eq_sum_card_fiberwise (fun x _ => Finset.mem_univ _)
      _ ≤ ∑ _z : V K n, D := by
        apply Finset.sum_le_sum
        intro z hz
        by_cases he : (B.filter (fun p => fibreMap t p = z)).Nonempty
        · obtain ⟨p,hp⟩ := he
          have hq := Finset.mem_filter.mp hp
          have hBq := Finset.mem_sdiff.mp hq.1
          have hs : (fibre G t z).card ≤ D := by
            by_contra! h
            apply hBq.2
            exact Finset.mem_filter.mpr ⟨hBq.1, by simpa [hq.2] using h⟩
          apply le_trans _ hs
          apply Finset.card_le_card
          intro q hq'
          have hm := Finset.mem_filter.mp hq'
          exact Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hm.1).1,hm.2⟩
        · have hz0 : B.filter (fun p => fibreMap t p = z) = ∅ :=
            Finset.not_nonempty_iff_eq_empty.mp he
          simp [hz0]
      _ = D * Fintype.card (V K n) := by simp [Nat.mul_comm]
  have h := Finset.card_sdiff_add_card_eq_card (prune_subset D t G)
  change B.card + (prune D t G).card = G.card at h
  omega

def generated {H : Type*} [Fintype H] (x : H → V K n) :
    Finset (V K n) := Finset.univ.image (fun c : H → K => lin c x)

theorem generated_card {H : Type*} [Fintype H] (x : H → V K n) :
    (generated x).card ≤ (Fintype.card K) ^ Fintype.card H := by
  exact Finset.card_image_le.trans (by simp [Fintype.card_pi_const])

/-- This is the actual rank predicate, with unrestricted K-linear relations. -/
def Indep {H : Type*} [Fintype H] (x : H → V K n) : Prop :=
  ∀ c : H → K, lin c x = 0 → ∀ i, c i = 0

theorem fibreMap_first_inj {G : Finset (PairK K n)} {t : K} {z : V K n} :
    Set.InjOn Prod.fst (↑(fibre G t z) : Set (PairK K n)) := by
  intro p hp q hq h
  have h1 := (Finset.mem_filter.mp hp).2
  have h2 := (Finset.mem_filter.mp hq).2
  apply Prod.ext h
  unfold fibreMap at h1 h2
  rw [h] at h1
  exact add_left_cancel (h1.trans h2.symm)

theorem fibre_fresh {H : Type*} [Fintype H] (x : H → V K n)
    {G : Finset (PairK K n)} {D : ℕ} {t : K} {z : V K n}
    (hD : (Fintype.card K)^Fintype.card H ≤ D)
    (hbig : D < (fibre G t z).card) :
    ∃ p ∈ G, fibreMap t p = z ∧ p.1 ∉ generated x := by
  classical
  by_contra! hn
  have hc : (fibre G t z).card ≤ (generated x).card :=
    Finset.card_le_card_of_injOn Prod.fst
      (fun p hp => by
        have h := Finset.mem_filter.mp hp
        exact hn p h.1 h.2) fibreMap_first_inj
  exact (not_lt_of_ge (hc.trans ((generated_card x).trans hD))) hbig

theorem lin_split {H J : Type*} [Fintype H] [Fintype J]
    (c : H ⊕ J → K) (x : H → V K n) (y : J → V K n) :
    lin c (Sum.elim x y) = lin (c ∘ Sum.inl) x + lin (c ∘ Sum.inr) y := by
  simp [lin,Fintype.sum_sum_type,Function.comp_def]

theorem indep_extend {H : Type*} [Fintype H] {x : H → V K n}
    {y : V K n} (hx : Indep x) (hy : y ∉ generated x) :
    Indep (Sum.elim x (fun _ : Unit => y)) := by
  intro c hc
  have h : lin (c ∘ Sum.inl) x + c (Sum.inr ()) • y = 0 := by
    rw [lin_split] at hc
    simpa [lin] using hc
  by_cases hz : c (Sum.inr ())=0
  · have h0 : lin (c ∘ Sum.inl) x = 0 := by simpa [hz] using h
    intro i; cases i with
    | inl i => exact hx _ h0 i
    | inr i => cases i; exact hz
  · exfalso
    apply hy
    refine Finset.mem_image.mpr ⟨fun i => -(c (Sum.inr ()))⁻¹ * c (Sum.inl i),
      Finset.mem_univ _,?_⟩
    have hneg : lin (c ∘ Sum.inl) x = -(c (Sum.inr ()) • y) := eq_neg_of_add_eq_zero_left h
    have hlin : lin (fun i => -(c (Sum.inr ()))⁻¹ * c (Sum.inl i)) x =
        -(c (Sum.inr ()))⁻¹ • lin (c ∘ Sum.inl) x := by
      simp [lin,Finset.smul_sum,mul_smul,Function.comp_def]
    rw [hlin,hneg]
    simp [smul_neg,neg_smul,smul_smul,hz]

theorem indep_unit {y : V K n} (hy : y ≠ 0) :
    Indep (fun _ : Unit => y) := by
  intro c hc i
  have h : c () • y = 0 := by simpa [lin] using hc
  cases i
  exact (smul_eq_zero.mp h).resolve_right hy

theorem indep_nil {H : Type*} [Fintype H] {x : H → V K n} (h : Indep x)
    (w : Fin 0 → V K n) : Indep (Sum.elim x w) := by
  intro c hc i
  have h0 : lin (c ∘ Sum.inl) x = 0 := by
    rw [lin_split] at hc
    simpa [lin] using hc
  cases i with
  | inl i => exact h _ h0 i
  | inr i => exact Fin.elim0 i

theorem indep_reassoc {H : Type*} [Fintype H] {m : ℕ}
    {x : H → V K n} {y : V K n} {v : Fin m → V K n}
    (h : Indep (Sum.elim (Sum.elim x (fun _ : Unit => y)) v)) :
    Indep (Sum.elim x (Fin.cons y v)) := by
  intro c hc i
  let d : (H ⊕ Unit) ⊕ Fin m → K :=
    Sum.elim (Sum.elim (c ∘ Sum.inl) (fun _ => c (Sum.inr 0)))
      (fun j => c (Sum.inr j.succ))
  have hd : lin d (Sum.elim (Sum.elim x (fun _ : Unit => y)) v) = 0 := by
    simpa [lin,Fintype.sum_sum_type,Fin.sum_univ_succ,d,Function.comp_def,add_assoc] using hc
  have hh := h d hd
  cases i with
  | inl i => exact hh (Sum.inl (Sum.inl i))
  | inr i =>
    refine Fin.cases ?_ (fun j => ?_) i
    · exact hh (Sum.inl (Sum.inr ()))
    · exact hh (Sum.inr j)

def transportGood (A : Finset (PairK K n)) (D : ℕ) :
    (m : ℕ) → K → (Fin (m+1) → K) → Finset (PairK K n)
  | 0, _, _ => A
  | m+1, t, a => prune D (t+a 0)
      (transportGood A D m (t+a 0) (fun i => a i.succ))

theorem transportGood_subset (A : Finset (PairK K n)) (D : ℕ) (m : ℕ)
    (t : K) (a : Fin (m+1) → K) :
    transportGood A D m t a ⊆ A := by
  induction m generalizing t with
  | zero => exact Finset.Subset.rfl
  | succ m ih =>
    exact (prune_subset D _ _).trans (ih _ _)

theorem transportGood_card (A : Finset (PairK K n)) (D : ℕ) (m : ℕ)
    (t : K) (a : Fin (m+1) → K) :
    A.card ≤ (transportGood A D m t a).card + m*(D*Fintype.card (V K n)) := by
  induction m generalizing t with
  | zero => simp [transportGood]
  | succ m ih =>
    have h := ih (t+a 0) (fun i => a i.succ)
    have hd := prune_card_loss D (t+a 0) (transportGood A D m (t+a 0) (fun i => a i.succ))
    rw [Nat.succ_mul]
    simp only [transportGood]
    omega

/-- Exact deterministic backwards transport in the actual finite product.
The independent entries are all newly selected first coordinates. The
unrestricted history may include the starting first coordinate. -/
theorem transport (A : Finset (V K n)) (D : ℕ) (m : ℕ) :
    ∀ {H : Type} [Fintype H] (x : H → V K n), Indep x →
    (Fintype.card K)^(Fintype.card H + m) ≤ D →
    ∀ (t : K) (a : Fin (m+1) → K), (∑ i, a i) = -t →
    ∀ p ∈ transportGood (A.product A) D m t a,
      ∃ v : Fin (m+1) → V K n, ∃ z ∈ A.product A,
        v 0 = p.1 ∧ (∀i, v i ∈ A) ∧
        Indep (Sum.elim x (Fin.tail v)) ∧
        z.2 = p.2 + t • p.1 + lin a v := by
  classical
  induction m with
  | zero =>
    intro H hH x hx hD t a ha p hp
    have hpA : p ∈ A.product A := hp
    refine ⟨fun _ => p.1,p,hpA,rfl,fun i => (Finset.mem_product.mp hpA).1,
      indep_nil hx _,?_⟩
    have ha0 : a 0 = -t := by simpa using ha
    simp [lin,ha0,neg_smul,add_assoc]
  | succ m ih =>
    intro H hH x hx hD t a ha p hp
    let G := transportGood (A.product A) D m (t+a 0) (fun i => a i.succ)
    have hp' : p ∈ prune D (t+a 0) G := hp
    have hG := Finset.mem_filter.mp hp'
    have hD0 : (Fintype.card K)^Fintype.card H ≤ D := by
      apply le_trans _ hD
      exact Nat.pow_le_pow_right (Fintype.card_pos) ((by omega))
    obtain ⟨q,hq,hqp,hqfresh⟩ :=
      fibre_fresh x hD0 hG.2
    have hx' := indep_extend hx hqfresh
    have hd' : (Fintype.card K)^(Fintype.card (H ⊕ Unit)+m) ≤ D := by
      simp only [Fintype.card_sum,Fintype.card_unit]
      convert hD using 2 <;> omega
    have ha' : (∑ i : Fin (m+1), a i.succ) = -(t+a 0) := by
      rw [Fin.sum_univ_succ] at ha
      apply eq_neg_of_add_eq_zero_left
      calc
        (∑ i : Fin (m+1), a i.succ) + (t+a 0) =
          (a 0 + (∑ i : Fin (m+1), a i.succ))+t := by abel
        _ = 0 := by rw [ha]; simp
    obtain ⟨v,z,hz,hv0,hv,hiv,hzlin⟩ :=
      ih (Sum.elim x (fun _ : Unit => q.1)) hx' hd' (t+a 0)
        (fun i => a i.succ) ha' q hq
    have hpA : p ∈ A.product A :=
      transportGood_subset (A.product A) D _ _ _ hG.1
    refine ⟨Fin.cons p.1 v,z,hz,by rfl,?_ ,?_ ,?_⟩
    · intro i
      refine Fin.cases (Finset.mem_product.mp hpA).1 (fun j => hv j) i
    · have hvcons : v = Fin.cons q.1 (Fin.tail v) := by
        funext i
        refine Fin.cases hv0 (fun j => rfl) i
      change Indep (Sum.elim x v)
      rw [hvcons]
      exact indep_reassoc hiv
    · have hqp' : q.2 + (t+a 0) • q.1 = p.2 + (t+a 0) • p.1 := by
        unfold fibreMap at hqp
        simpa [add_comm] using hqp
      rw [hzlin,hqp']
      simp only [lin,Fin.sum_univ_succ,Fin.cons_zero,Fin.cons_succ,add_smul]
      abel

end FYGeneric.Prescribed
