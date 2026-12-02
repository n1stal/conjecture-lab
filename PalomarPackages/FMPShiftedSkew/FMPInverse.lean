module
public import FMPCutSum
public import FMPAnalytic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
@[expose] public section
open Finset
namespace FMPInverse
open scoped Classical
noncomputable section

abbrev SurvivorDesc (u m:ℕ→ℕ)(lo N K:ℕ) :=
  {x:DescSeq u m 0 N K // lo≤u 0 ∧ ∀i,(x.val i).val<lo}

noncomputable instance (u m:ℕ→ℕ)(lo N K:ℕ):Fintype (SurvivorDesc u m lo N K) := Fintype.ofFinite _

def survivorDescEquiv (u m:ℕ→ℕ)(lo N K:ℕ):Survivor u m lo N K ≃ SurvivorDesc u m lo N K where
  toFun x:=by
    obtain ⟨hv,hN⟩:=x.property
    let y:DescSeq u m 0 N K := by
      refine ⟨x.val,?_,?_⟩
      · intro i j hij
        have hh:=hv.2.2.2.2.2 i.val j.val (by omega) hij j.isLt
        simpa [valAt,i.isLt,j.isLt] using hh
      · intro i
        have hh:=hv.2.2.2.2.1 i.val (by omega) i.isLt
        simpa [valAt,i.isLt] using hh
    refine ⟨y,hv.2.1,?_⟩
    intro i
    have hpos:0<N:=by have:=i.isLt;omega
    have hs:valAt x.val 0<lo:=hN.resolve_left (by omega)
    have hzero:valAt x.val 0=(x.val ⟨0,hpos⟩).val:=valAt_lt _ _ _
    have hle : (⟨0,hpos⟩ : Fin N) ≤ i := by change 0 ≤ i.val; omega
    have hm: (x.val i).val≤(x.val ⟨0,hpos⟩).val := y.property.1.antitone hle
    change (x.val i).val<lo
    exact hm.trans_lt (hzero ▸ hs)
  invFun y:=by
    refine ⟨y.val.val,⟨le_refl 0|>.trans (Nat.zero_le N),y.property.1,?_,?_,?_,?_⟩,?_⟩
    · intro i hi; omega
    · intro i j hij hj; omega
    · intro i hi hil
      have hh:=y.val.property.2 ⟨i,hil⟩
      simpa [valAt,hil] using hh
    · intro i j hi hij hj
      have hil:i<N:=hij.trans hj
      have hh:=y.val.property.1 (show (⟨i,hil⟩:Fin N)<⟨j,hj⟩ from hij)
      simpa [valAt,hil,hj] using hh
    · by_cases h:N=0
      · exact Or.inl h
      · exact Or.inr (by simpa [valAt,show 0<N by omega] using y.property.2 ⟨0,by omega⟩)
  left_inv x:=Subtype.ext rfl
  right_inv y:=Subtype.ext (Subtype.ext rfl)

def Hentry (u m:ℕ→ℕ)(K k j:ℕ):ℚ :=
  if j≤k then (Fintype.card (WeakSeq (m j) (u k) (k-j) K):ℚ) else 0

def Ientry (u m:ℕ→ℕ)(K k j:ℕ):ℚ :=
  if j≤k then (-1:ℚ)^(k-j)*(Fintype.card (DescSeq u m j (k-j) K):ℚ) else 0

theorem desc_shift (u m:ℕ→ℕ)(s h N K:ℕ):
    Fintype.card (DescSeq (fun i=>u (s+i)) (fun i=>m (s+i)) h N K)=
      Fintype.card (DescSeq u m (s+h) N K) := by
  apply Fintype.card_congr
  exact {
    toFun := fun x=>⟨x.val,x.property.1,by simpa only [Nat.add_assoc] using x.property.2⟩
    invFun := fun x=>⟨x.val,x.property.1,by simpa only [Nat.add_assoc] using x.property.2⟩
    left_inv := fun _=>Subtype.ext rfl
    right_inv := fun _=>Subtype.ext rfl }

theorem survivor_self (u m:ℕ→ℕ)(N K:ℕ)(h:m 0≤u 0):
    Fintype.card (Survivor u m (m 0) N K)=if N=0 then 1 else 0 := by
  rw [Fintype.card_congr (survivorDescEquiv u m (m 0) N K)]
  by_cases hz:N=0
  · subst N
    rw [ite_eq_left rfl]
    let : Unique (SurvivorDesc u m (m 0) 0 K) := {
      default := ⟨⟨Fin.elim0,by intro i; exact Fin.elim0 i,by intro i; exact Fin.elim0 i⟩,h,by intro i; exact Fin.elim0 i⟩
      uniq := fun x => Subtype.ext (Subtype.ext (funext fun i=>Fin.elim0 i)) }
    exact Fintype.card_unique
  · rw [ite_eq_right hz]
    have : IsEmpty (SurvivorDesc u m (m 0) N K) := ⟨fun x=>by
      let i:Fin N:=⟨0,by omega⟩
      have hh:=x.val.property.2 i
      have hl:=x.property.2 i
      dsimp [i] at hh hl
      omega⟩
    exact Fintype.card_of_isEmpty

theorem inverse_convolution (u m:ℕ→ℕ)(K j k:ℕ)
    (hU:Antitone u)(hM:Antitone m)(hdiag:m j≤u j)(hjk:j≤k):
    (∑ h∈Icc j k,Ientry u m K k h*Hentry u m K h j) =
      if j=k then 1 else 0 := by
  have hC := signed_cut_count (fun i=>u (j+i)) (fun i=>m (j+i)) (m j) (k-j) K
    (fun a b hab=>hU (by omega)) (fun i=>hM (by omega))
  have hs := survivor_self (fun i=>u (j+i)) (fun i=>m (j+i)) (k-j) K (by simpa using hdiag)
  simp only [Nat.add_zero] at hs hC
  rw [hs] at hC
  have hQ := congrArg (fun z:ℤ=>(z:ℚ)) hC
  push_cast at hQ
  simp_rw [desc_shift] at hQ
  have hRange : Icc j k = (range (k-j+1)).image (fun h=>j+h) := by
    ext h
    simp only [mem_Icc,mem_image,mem_range]
    constructor
    · intro hh; exact ⟨h-j,by omega,by omega⟩
    · rintro ⟨l,hl,rfl⟩; omega
  rw [hRange,sum_image (by intro a _ b _ h; dsimp at h;omega)]
  have hEq : ∀h∈range (k-j+1),
    Ientry u m K k (j+h)*Hentry u m K (j+h) j =
    (-1:ℚ)^(k-j-h)*(Fintype.card (WeakSeq (m j) (u (j+h)) h K):ℚ)*
      (Fintype.card (DescSeq u m (j+h) (k-j-h) K):ℚ) := by
    intro h hh
    have hle:=mem_range.mp hh
    unfold Ientry Hentry
    rw [ite_eq_left (by omega),ite_eq_left (by omega),show k-(j+h)=k-j-h by omega,show j+h-j=h by omega]
    ring
  rw [sum_congr rfl hEq,hQ]
  by_cases he:j=k
  · subst k
    simp
  · have hn:k-j≠0:=by omega
    simp [he,hn]
#print axioms inverse_convolution

end
end FMPInverse
