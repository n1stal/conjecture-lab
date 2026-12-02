module
public import Counting
@[expose] public section
namespace Borda
open Equiv Finset

abbrev EvenParameters (n : Nat) := Perm (Fin n) × FirstHalves n

def back {n : Nat} (a : Fin n) : Nat := 2*n-1-a.val

theorem back_ge {n : Nat} (a : Fin n) : n ≤ back a := by
  have := a.isLt
  simp only [back]
  omega

theorem back_lt {n : Nat} (a : Fin n) : back a < 2*n := by
  have := a.isLt
  simp only [back]
  omega

theorem back_inj {n : Nat} : Function.Injective (back (n:=n)) := by
  intro a b h
  have := a.isLt
  have := b.isLt
  unfold back at h
  apply Fin.ext
  omega

theorem disjoint_pair {n : Nat} {p q p' q' : Nat}
    (hp : p<n) (hq : n≤q) (hp' : p'<n) (hq' : n≤q') (h1 : p≠p') (h2 : q≠q') :
    Disjoint ({p,q} : Finset Nat) {p',q'} := by
  apply disjoint_left.mpr
  intro x hx hx'
  simp only [mem_insert,mem_singleton] at hx hx'
  omega

theorem pair_ident {n p q p' q' : Nat}
    (hp : p<n) (hq : n≤q) (hp' : p'<n) (_hq' : n≤q')
    (h : ({p,q} : Finset Nat)={p',q'}) : p=p' ∧ q=q' := by
  have h1 : p∈({p',q'} : Finset Nat) := h ▸ (by simp : p∈({p,q} : Finset Nat))
  have h2 : q∈({p',q'} : Finset Nat) := h ▸ (by simp : q∈({p,q} : Finset Nat))
  simp only [mem_insert,mem_singleton] at h1 h2
  omega

theorem partition_ext {n m : Nat} {A B : Draft n m}
    (h : ∀ i, A.bundle i = B.bundle i) : A=B := by
  cases A
  cases B
  congr
  funext i
  exact h i

theorem pair_owner {n m : Nat} (D : Draft n m) {i j : Fin n} {t : Nat}
    (hi : t ∈ D.bundle i) (hj : t ∈ D.bundle j) : i=j := by
  by_contra ne
  exact disjoint_left.mp (D.disjoint i j ne) hi hj

def decodeEven {n : Nat} (s : EvenParameters n) : Draft n (2*n) where
  bundle i := {((s.2.val (s.1 i)).val), back (s.1 i)}
  disjoint i j hij := disjoint_pair (s.2.val (s.1 i)).isLt (back_ge _)
    (s.2.val (s.1 j)).isLt (back_ge _)
    (fun h => hij (s.1.injective (s.2.val.injective (Fin.ext h))))
    (fun h => hij (s.1.injective (back_inj h)))
  cover := by
    ext t
    simp only [mem_biUnion,mem_univ,true_and,mem_insert,mem_singleton,mem_range]
    constructor
    · rintro ⟨i,hi|hi⟩
      · have := (s.2.val (s.1 i)).isLt; omega
      · have := back_lt (s.1 i); omega
    · intro ht
      by_cases hn : t<n
      · let a : Fin n := ⟨t,hn⟩
        exact ⟨s.1.symm (s.2.val.symm a), Or.inl (by simp [a])⟩
      · let a : Fin n := ⟨2*n-1-t,by omega⟩
        refine ⟨s.1.symm a,Or.inr ?_⟩
        simp only [apply_symm_apply,back,a]
        omega

theorem decode_shape {n : Nat} (s : EvenParameters n) : (decodeEven s).EvenShape := by
  intro i
  refine ⟨(s.2.val (s.1 i)).val,back (s.1 i),rfl,(s.2.val (s.1 i)).isLt,back_ge _,?_⟩
  have := s.2.property (s.1 i)
  have := (s.1 i).isLt
  unfold back
  omega

def decoder {n : Nat} (s : EvenParameters n) : {D : Draft n (2*n) // D.EvenShape} :=
  ⟨decodeEven s,decode_shape s⟩

theorem decoder_inj {n : Nat} : Function.Injective (decoder (n:=n)) := by
  intro s t h
  have hj : ∀ i, (s.2.val (s.1 i)).val = (t.2.val (t.1 i)).val ∧ back (s.1 i) = back (t.1 i) := by
    intro i
    apply pair_ident (s.2.val (s.1 i)).isLt (back_ge _) (t.2.val (t.1 i)).isLt (back_ge _)
    exact congrArg (fun x : {D : Draft n (2*n) // D.EvenShape} => x.val.bundle i) h
  have he : s.1 = t.1 := Equiv.ext (fun i => back_inj (hj i).2)
  apply Prod.ext he
  apply Subtype.ext
  apply Equiv.ext
  intro i
  obtain ⟨j,rfl⟩ := s.1.surjective i
  apply Fin.ext
  simpa only [he] using (hj j).1

noncomputable def permOfInj {n : Nat} (f : Fin n → Fin n) (h : Function.Injective f) :
    Perm (Fin n) := Equiv.ofBijective f ⟨h,Finite.surjective_of_injective h⟩

theorem decoder_surj {n : Nat} : Function.Surjective (decoder (n:=n)) := by
  rintro ⟨D,hd⟩
  have hd' : D.EvenShape := hd
  choose p q hs hp hq hb using hd'
  have hqm : ∀ i, q i < 2*n := fun i => D.turn_lt (i:=i) (by simp [hs i])
  let f : Fin n → Fin n := fun i => ⟨p i,hp i⟩
  let g : Fin n → Fin n := fun i => ⟨2*n-1-q i,by have := hq i; have := i.isLt; omega⟩
  have hg : ∀ i, back (g i) = q i := by
    intro i; have := hqm i; change 2*n-1-(2*n-1-q i) = q i; omega
  have hfi : Function.Injective f := by
    intro i j h
    have e : p i = p j := congrArg Fin.val h
    apply pair_owner D (t:=p i)
    · simp [hs i]
    · simp [e,hs j]
  have hgi : Function.Injective g := by
    intro i j h
    have e : q i=q j := (hg i).symm.trans ((congrArg back h).trans (hg j))
    apply pair_owner D (t:=q i)
    · simp [hs i]
    · simp [e,hs j]
  let α := permOfInj g hgi
  let φ := permOfInj f hfi
  let β := α.symm.trans φ
  have hβ : Bounded β := by
    intro a
    obtain ⟨i,rfl⟩ := α.surjective a
    have hbi := hb i
    have hqi := hqm i
    simp only [β,Equiv.trans_apply,Equiv.symm_apply_apply]
    change p i ≤ (2*n-1-q i)+1
    omega
  refine ⟨(α,⟨β,hβ⟩),Subtype.ext (partition_ext fun i => ?_)⟩
  change ({(β (α i)).val,back (g i)} : Finset Nat) = D.bundle i
  simp only [β,Equiv.trans_apply,Equiv.symm_apply_apply,hg,hs]
  rfl

noncomputable def evenShapeEquiv (n : Nat) :
    EvenParameters n ≃ {D : Draft n (2*n) // D.EvenShape} :=
  Equiv.ofBijective decoder ⟨decoder_inj,decoder_surj⟩

theorem evenShape_count (n : Nat) :
    Nat.card {D : Draft (n+1) (2*(n+1)) // D.EvenShape} = (n+1).factorial * 2^n := by
  rw [← Nat.card_congr (evenShapeEquiv (n+1)),Nat.card_eq_fintype_card]
  exact labelledParameters_card n

end Borda

