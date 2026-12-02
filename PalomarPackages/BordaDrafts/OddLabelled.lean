module
public import Labelled
@[expose] public section
namespace Borda
open Equiv Finset

def oddBundle {n : Nat} (p : Fin n) : Finset Nat :=
  if p.val=0 then {0} else {p.val,back p}

theorem mem_oddBundle {n : Nat} {t : Nat} {p : Fin n} :
    t ∈ oddBundle p ↔ t=p.val ∨ (p.val ≠ 0 ∧ t=back p) := by
  by_cases h : p.val=0 <;> simp [oddBundle,h]

theorem oddFirst {n : Nat} (p : Fin n) : p.val ∈ oddBundle p := mem_oddBundle.mpr (Or.inl rfl)

theorem oddBundle_inj {n : Nat} : Function.Injective (oddBundle (n:=n)) := by
  intro p q eq
  have hh := oddFirst p
  rw [eq,mem_oddBundle] at hh
  have := p.isLt
  have := back_ge q
  exact Fin.ext (by omega)

def oddDecoder {n : Nat} (π : Perm (Fin n)) : Draft n (2*n-1) where
  bundle i := oddBundle (π i)
  disjoint i j hij := by
    apply disjoint_left.mpr
    intro t hi hj
    rw [mem_oddBundle] at hi hj
    have := (π i).isLt
    have := (π j).isLt
    have := back_ge (π i)
    have := back_ge (π j)
    have hne : (π i).val ≠ (π j).val := fun e => hij (π.injective (Fin.ext e))
    have hne' : back (π i) ≠ back (π j) := fun e => hij (π.injective (back_inj e))
    omega
  cover := by
    ext t
    simp only [mem_biUnion,mem_univ,true_and,mem_oddBundle,mem_range]
    constructor
    · rintro ⟨i,hi|⟨hp,hi⟩⟩
      · have := (π i).isLt; omega
      · unfold back at hi; have := (π i).isLt; omega
    · intro ht
      by_cases hn : t<n
      · let a : Fin n := ⟨t,hn⟩
        exact ⟨π.symm a,Or.inl (by simp [a])⟩
      · let a : Fin n := ⟨2*n-1-t,by omega⟩
        refine ⟨π.symm a,Or.inr ?_⟩
        simp only [apply_symm_apply,back,a]
        omega

theorem oddDecodeShape {n : Nat} (hn : 0<n) (π : Perm (Fin n)) : (oddDecoder π).OddShape := by
  let z : Fin n := ⟨0,hn⟩
  refine ⟨⟨π.symm z,?_⟩,?_⟩
  · change oddBundle (π (π.symm z)) = {0}
    simp [oddBundle,z]
  intro i
  by_cases h : (π i).val = 0
  · left; change oddBundle _ = _; simp [oddBundle,h]
  · right
    have hpi := (π i).isLt
    exact ⟨(π i).val,back (π i),by simp [oddDecoder,oddBundle,h],by omega,hpi,back_ge _,
      by unfold back; omega⟩

noncomputable def oddShapeEquiv {n : Nat} (hn : 0<n) :
    Perm (Fin n) ≃ {D : Draft n (2*n-1) // D.OddShape} := by
  let f := fun π : Perm (Fin n) =>
    (⟨oddDecoder π,oddDecodeShape hn π⟩ : {D : Draft n (2*n-1) // D.OddShape})
  refine Equiv.ofBijective f ⟨?_,?_⟩
  · intro π ρ he
    apply Equiv.ext
    intro i
    exact oddBundle_inj (congrArg (fun x : {D : Draft n (2*n-1) // D.OddShape} =>
      x.val.bundle i) he)
  · rintro ⟨D,hd⟩
    have pick : ∀ i, ∃ p : Fin n, D.bundle i = oddBundle p := by
      intro i
      rcases hd.2 i with hs | ⟨p,q,hpq,hp0,hpn,_,hsum⟩
      · exact ⟨⟨0,hn⟩,by simp [oddBundle,hs]⟩
      · have hq : q = 2*n-1-p := by omega
        exact ⟨⟨p,hpn⟩,by simp [oddBundle,hp0.ne',back,hq,hpq]⟩
    choose p hb using pick
    have hpi : Function.Injective p := by
      intro i j he
      apply pair_owner D (t:=(p i).val)
      · rw [hb]; exact oddFirst _
      · rw [hb,he]; exact oddFirst _
    let π : Perm (Fin n) := permOfInj p hpi
    refine ⟨π,Subtype.ext (partition_ext fun i => ?_)⟩
    exact (hb i).symm

theorem oddShape_count {n : Nat} (hn : 0<n) :
    Nat.card {D : Draft n (2*n-1) // D.OddShape} = n.factorial := by
  rw [← Nat.card_congr (oddShapeEquiv hn),Nat.card_eq_fintype_card,Fintype.card_perm,Fintype.card_fin]

end Borda

