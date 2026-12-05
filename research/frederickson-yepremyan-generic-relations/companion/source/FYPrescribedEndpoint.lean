module
public import FYPrescribedTransport
public import Mathlib.FieldTheory.Finite.Basic

@[expose] public section
noncomputable section
namespace FYGeneric.Prescribed
open Finset
open scoped BigOperators Classical

variable {K : Type*} [Field K] [Fintype K] {n : ℕ}

def normalized {m : ℕ} (a : Fin (m+1) → K) : Fin (m+3) → K :=
  Fin.cons 1 (Fin.cons (-1) a)

theorem lin_cons {m : ℕ} (b : Fin (m+1) → K) (x : Fin (m+1) → V K n) :
    lin b x = b 0 • x 0 + lin (fun i => b i.succ) (Fin.tail x) := by
  exact Fin.sum_univ_succ (fun i => b i • x i)

theorem lin_double_cons {m : ℕ} (b : Fin (m+3) → K)
    (u z : V K n) (v : Fin (m+1) → V K n) :
    lin b (Fin.cons u (Fin.cons z v)) =
      b 0 • u + (b 1 • z + lin (fun i => b i.succ.succ) v) := by
  rw [lin_cons]
  simp only [Fin.cons_zero,Fin.tail,Fin.cons_succ]
  rw [lin_cons]
  rfl

theorem one_dependency {m : ℕ} {u : V K n} {v : Fin (m+1) → V K n}
    (a : Fin (m+1) → K) (h : Indep (Sum.elim (fun _ : Unit => u) v)) :
    Generic (normalized a) (Fin.cons u (Fin.cons (u+lin a v) v)) := by
  constructor
  · have h1 : normalized a (1:Fin (m+3)) = -1 := by rfl
    rw [lin_double_cons,h1]
    simp only [normalized,Fin.cons_zero,Fin.cons_succ,one_smul,neg_smul]
    abel
  · intro b hb
    let c : Unit ⊕ Fin (m+1) → K :=
      Sum.elim (fun _ => b 0 + b 1) (fun i => b i.succ.succ + b 1*a i)
    have hc : lin c (Sum.elim (fun _ : Unit => u) v)=0 := by
      rw [lin_split]
      simp only [lin,c,Function.comp_def,Sum.elim_inl,Sum.elim_inr,
        Finset.sum_const,Fintype.card_unit,Finset.card_univ,one_nsmul,
        add_smul,Finset.sum_add_distrib,mul_smul]
      rw [← Finset.smul_sum]
      rw [lin_double_cons,smul_add] at hb
      change b 0 • u + (b 1 • u + b 1 • (∑ i, a i • v i) +
        ∑ i, b i.succ.succ • v i) = 0 at hb
      calc
        _ = b 0 • u + (b 1 • u + b 1 • (∑ i, a i • v i) +
            ∑ i, b i.succ.succ • v i) := by abel
        _ = 0 := hb
    have h0 : b 0 + b 1 = 0 := h c hc (Sum.inl ())
    have h1 : ∀ i : Fin (m+1), b i.succ.succ + b 1 * a i = 0 :=
      fun i => h c hc (Sum.inr i)
    have hb1 : b 1 = -b 0 := eq_neg_of_add_eq_zero_right h0
    refine ⟨b 0,?_⟩
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · simp [normalized]
    · refine Fin.cases ?_ (fun j => ?_) j
      · simpa [normalized] using hb1
      · have hz := eq_neg_of_add_eq_zero_left (h1 j)
        simpa [normalized,hb1] using hz

def threshold (K : Type*) [Fintype K] (m : ℕ) : ℕ :=
  (m+1)*(Fintype.card K)^(m+2)+1

/-- Square-root size threshold, with one absolute finite constant for all
normalized coefficient lists of a fixed length and field. No affine-plane,
independence-position, or simplicity assumptions on A. -/
theorem normalized_square_root (A : Finset (V K n)) (m : ℕ)
    (a : Fin (m+1) → K) (ha : ∑ i,a i=0)
    (hlarge : threshold K m * Fintype.card (V K n) < A.card^2) :
    ∃ w : Fin (m+3) → A, Generic (normalized a) (fun i => (w i).val) := by
  classical
  let D := (Fintype.card K)^(m+2)
  let G := transportGood (A.product A) D m 0 a
  let H := prune D 0 G
  have hG := transportGood_card (A.product A) D m 0 a
  have hH := prune_card_loss D (0:K) G
  change (A.product A).card ≤ G.card + m*(D*Fintype.card (V K n)) at hG
  change G.card ≤ H.card + D*Fintype.card (V K n) at hH
  have hbound : Fintype.card (V K n) < H.card := by
    have hlarge' : (m+1)*(D*Fintype.card (V K n)) + Fintype.card (V K n) <
        (A.product A).card := by
      simpa [threshold,D,Finset.card_product,pow_two,Nat.add_mul,Nat.mul_assoc] using hlarge
    rw [Nat.add_mul,one_mul] at hlarge'
    omega
  obtain ⟨p,hp,hp0⟩ : ∃ p ∈ H, p.2 ≠ 0 := by
    by_contra! hh
    have hcount : H.card ≤ Fintype.card (V K n) := by
      simpa using Finset.card_le_card_of_injOn Prod.fst
        (t := (Finset.univ : Finset (V K n)))
        (fun x hx => Finset.mem_univ _) (by
          intro x hx y hy hxy
          exact Prod.ext hxy ((hh x hx).trans (hh y hy).symm))
    exact (not_lt_of_ge hcount) hbound
  have hp' : p ∈ prune D (0:K) G := hp
  have hpbig := (Finset.mem_filter.mp hp').2
  let x : Unit → V K n := fun _ => p.2
  have hx : Indep x := indep_unit hp0
  have hd : (Fintype.card K)^Fintype.card Unit ≤ D := by
    dsimp [D]
    apply Nat.pow_le_pow_right Fintype.card_pos
    omega
  obtain ⟨q,hq,hqp,hfresh⟩ := fibre_fresh x hd hpbig
  have hqp' : q.2=p.2 := by simpa [fibreMap] using hqp
  have hdx : (Fintype.card K)^(Fintype.card (Unit ⊕ Unit)+m) ≤ D := by
    simp [D,Nat.add_comm]
  have hxa : Indep (Sum.elim x (fun _ : Unit => q.1)) := indep_extend hx hfresh
  obtain ⟨v,z,hz,hv0,hv,hiv,hlin⟩ := transport A D m
    (Sum.elim x (fun _ : Unit => q.1)) hxa hdx (0:K) a (by simpa using ha) q hq
  have hvcons : v = Fin.cons q.1 (Fin.tail v) := by
    funext i
    refine Fin.cases hv0 (fun j => rfl) i
  have hi : Indep (Sum.elim x v) := by
    rw [hvcons]; exact indep_reassoc hiv
  have hlin' : z.2 = p.2+lin a v := by simpa [hqp'] using hlin
  have hGq : q ∈ A.product A := transportGood_subset (A.product A) D m 0 a hq
  have hu : p.2 ∈ A := by rw [← hqp']; exact (Finset.mem_product.mp hGq).2
  let w : Fin (m+3) → A := Fin.cons ⟨p.2,hu⟩
    (Fin.cons ⟨z.2,(Finset.mem_product.mp hz).2⟩ (fun i => ⟨v i,hv i⟩))
  refine ⟨w,?_⟩
  have hw : (fun i => (w i).val) = Fin.cons p.2 (Fin.cons (p.2+lin a v) v) := by
    funext i
    refine Fin.cases rfl (fun j => ?_) i
    refine Fin.cases hlin' (fun j => rfl) j
  rw [hw]
  exact one_dependency a hi

theorem lin_equiv {I J : Type*} [Fintype I] [Fintype J]
    (e : I ≃ J) (b : J → K) (x : J → V K n) :
    lin (b ∘ e) (x ∘ e) = lin b x := by
  exact e.sum_comp (fun j => b j • x j)

theorem generic_equiv {I J : Type*} [Fintype I] [Fintype J]
    (e : I ≃ J) (b : J → K) (x : J → V K n)
    (h : Generic (b ∘ e) (x ∘ e)) : Generic b x := by
  constructor
  · simpa only [lin_equiv] using h.1
  · intro c hc
    have hc' : lin (c ∘ e) (x ∘ e)=0 := by rwa [lin_equiv]
    obtain ⟨t,ht⟩ := h.2 _ hc'
    exact ⟨t,fun j => by simpa [Function.comp_def] using ht (e.symm j)⟩

theorem lin_scale {I : Type*} [Fintype I]
    (s : K) (b : I → K) (x : I → V K n) :
    lin (fun i => s*b i) x = s • lin b x := by
  simp [lin,Finset.smul_sum,mul_smul]

theorem generic_scale {I : Type*} [Fintype I] {s : K} (hs : s≠0)
    {b : I → K} {x : I → V K n} (h : Generic b x) :
    Generic (fun i => s*b i) x := by
  constructor
  · rw [lin_scale,h.1,smul_zero]
  · intro c hc
    obtain ⟨t,ht⟩ := h.2 c hc
    refine ⟨t/s,fun i => ?_⟩
    rw [ht]
    field_simp [hs] <;> ring

theorem prescribed_opposite_pair (A : Finset (V K n)) (m : ℕ)
    (b : Fin (m+3) → K) (hb : ∑ i,b i=0)
    {i j : Fin (m+3)} (hij : i≠j) (hi : b i≠0) (hj : b j = -b i)
    (hlarge : threshold K m * Fintype.card (V K n) < A.card^2) :
    ∃ w : Fin (m+3) → A, Generic b (fun i => (w i).val) := by
  classical
  let e0 := Equiv.swap (0:Fin (m+3)) i
  let j' := e0.symm j
  have hj' : j' ≠ 0 := by
    intro h
    have hjj : e0 j'=j := e0.apply_symm_apply j
    rw [h] at hjj
    have he0 : e0 0=i := Equiv.swap_apply_left _ _
    exact hij (he0.symm.trans hjj)
  let e1 := Equiv.swap (1:Fin (m+3)) j'
  let e := e1.trans e0
  have he0 : e 0=i := by
    change e0 (e1 0)=i
    rw [show e1 0=0 from Equiv.swap_apply_of_ne_of_ne Fin.zero_ne_one hj'.symm]
    exact Equiv.swap_apply_left _ _
  have he1 : e 1=j := by
    change e0 (e1 1)=j
    rw [show e1 1=j' from Equiv.swap_apply_left _ _]
    exact e0.apply_symm_apply j
  let a : Fin (m+1) → K := fun r => (b i)⁻¹ * b (e r.succ.succ)
  have hword : (fun r => (b i)⁻¹ * b (e r)) = normalized a := by
    funext r
    refine Fin.cases ?_ (fun j' => ?_) r
    · simp [normalized,he0,hi]
    · refine Fin.cases ?_ (fun s => rfl) j'
      change (b i)⁻¹ * b (e 1) = -1
      rw [he1,hj,mul_neg,inv_mul_cancel₀ hi]
  have ha : ∑ r,a r=0 := by
    have hsum : ∑ r, (b i)⁻¹ * b (e r)=0 := by
      rw [← Finset.mul_sum,e.sum_comp,hb] <;> simp
    change (∑ r, ((fun r => (b i)⁻¹ * b (e r)) r))=0 at hsum
    rw [hword] at hsum
    rw [Fin.sum_univ_succ,Fin.sum_univ_succ] at hsum
    simpa [normalized] using hsum
  obtain ⟨w,hw⟩ := normalized_square_root A m a ha hlarge
  have hg : Generic (b ∘ e) (fun i => (w i).val) := by
    have hw' := generic_scale hi hw
    have heq : (fun r => b i * normalized a r)=b ∘ e := by
      rw [← hword]
      funext r
      simp only [Function.comp_apply]
      rw [← mul_assoc,mul_inv_cancel₀ hi,one_mul]
    simpa only [heq] using hw'
  refine ⟨fun r => w (e.symm r),?_⟩
  apply generic_equiv e
  simpa [Function.comp_def] using hg

end FYGeneric.Prescribed
