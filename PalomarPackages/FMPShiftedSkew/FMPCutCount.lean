module
public import FMPCut
public import FMPRowPath

@[expose] public section
open Finset
namespace FMPInverse
open FMPShifted
open scoped Classical
set_option linter.unnecessarySimpa false

def valAt {N K:ℕ}(x:Fin N→Fin K)(i:ℕ):ℕ :=
  if h:i<N then (x ⟨i,h⟩).val else 0

@[simp] theorem valAt_lt {N K:ℕ}(x:Fin N→Fin K)(i:ℕ)(hi:i<N):
    valAt x i=(x ⟨i,hi⟩).val := by simp [valAt,hi]

abbrev CutSet (u m:ℕ→ℕ)(lo N K h:ℕ) : Type :=
  {x:Fin N→Fin K // ValidCut u m lo N (valAt x) h}

abbrev WeakSeq (lo hi h K:ℕ):Type :=
  {x:Fin h→Fin K // lo≤hi ∧ Monotone x ∧ ∀i,lo≤(x i).val ∧ (x i).val≤hi}

abbrev DescSeq (u m:ℕ→ℕ)(offset len K:ℕ):Type :=
  {x:Fin len→Fin K // StrictAnti x ∧ ∀i,m (offset+i.val)≤(x i).val ∧ (x i).val≤u (offset+i.val+1)}

noncomputable instance (u m:ℕ→ℕ)(lo N K h:ℕ):Fintype (CutSet u m lo N K h) := Fintype.ofFinite _
noncomputable instance (lo hi h K:ℕ):Fintype (WeakSeq lo hi h K) := Fintype.ofFinite _
noncomputable instance (u m:ℕ→ℕ)(offset len K:ℕ):Fintype (DescSeq u m offset len K) := Fintype.ofFinite _

def cutPrefix {u m:ℕ→ℕ}{lo N K h:ℕ}(x:CutSet u m lo N K h):
    WeakSeq lo (u h) h K := by
  have hle:=x.property.1
  refine ⟨fun i=>x.val ⟨i.val,lt_of_lt_of_le i.isLt hle⟩,x.property.2.1,?_,?_⟩
  · intro i j hij
    have hh:=x.property.2.2.2.1 i.val j.val hij j.isLt
    simpa [valAt,lt_of_lt_of_le i.isLt hle,lt_of_lt_of_le j.isLt hle] using hh
  · intro i
    have hh:=x.property.2.2.1 i.val i.isLt
    simpa [valAt,lt_of_lt_of_le i.isLt hle] using hh

def cutSuffix {u m:ℕ→ℕ}{lo N K h:ℕ}(x:CutSet u m lo N K h):
    DescSeq u m h (N-h) K := by
  have hle:=x.property.1
  refine ⟨fun i=>x.val ⟨h+i.val,by have :=i.isLt; omega⟩,?_,?_⟩
  · intro i j hij
    have hil:=i.isLt
    have hjl:=j.isLt
    have hij' : i.val<j.val:=hij
    have hh:=x.property.2.2.2.2.2 (h+i.val) (h+j.val) (by omega) (by omega) (by omega)
    simpa [valAt,show h+i.val<N by omega,show h+j.val<N by omega] using hh
  · intro i
    have hi:=i.isLt
    have hh:=x.property.2.2.2.2.1 (h+i.val) (by omega) (by omega)
    simpa [valAt,show h+i.val<N by omega] using hh

def joinCuts {u m:ℕ→ℕ}{lo N K h:ℕ}(hN:h≤N)
    (P:WeakSeq lo (u h) h K)(S:DescSeq u m h (N-h) K):CutSet u m lo N K h := by
  let x:Fin N→Fin K:=fun i=>if hi:i.val<h then P.val ⟨i.val,hi⟩ else S.val ⟨i.val-h,by have :=i.isLt; omega⟩
  refine ⟨x,hN,P.property.1,?_,?_,?_,?_⟩
  · intro i hi
    have hh:=P.property.2.2 ⟨i,hi⟩
    simpa [valAt,x,show i<N by omega,hi] using hh
  · intro i j hij hj
    have hi:i<h:=by omega
    have hh:=P.property.2.1 (show (⟨i,hi⟩:Fin h)≤⟨j,hj⟩ from hij)
    simpa [valAt,x,show i<N by omega,show j<N by omega,hi,hj] using hh
  · intro i hi hil
    have hfin:i-h<N-h:=by omega
    have hh:=S.property.2 ⟨i-h,hfin⟩
    have he:h+(i-h)=i:=by omega
    simpa [valAt,x,hil,not_lt.mpr hi,he] using hh
  · intro i j hi hij hj
    have hil:i<N:=hij.trans hj
    have hjb:h≤j:=hi.trans hij.le
    have hh:=S.property.1 (show (⟨i-h,by omega⟩:Fin (N-h))<⟨j-h,by omega⟩ by change i-h<j-h;omega)
    simpa [valAt,x,hil,hj,not_lt.mpr hi,not_lt.mpr hjb] using hh

def cutEquiv {u m:ℕ→ℕ}{lo N K h:ℕ}(hN:h≤N):
    CutSet u m lo N K h ≃ WeakSeq lo (u h) h K × DescSeq u m h (N-h) K where
  toFun x:=(cutPrefix x,cutSuffix x)
  invFun P:=joinCuts hN P.1 P.2
  left_inv x:=by
    apply Subtype.ext
    funext i
    simp only [joinCuts,cutPrefix,cutSuffix]
    split
    · rfl
    · exact congrArg x.val (Fin.ext (by change h+(i.val-h)=i.val; omega))
  right_inv P:=by
    rcases P with ⟨P,S⟩
    apply Prod.ext
    · apply Subtype.ext
      funext i
      simp [cutPrefix,joinCuts]
    · apply Subtype.ext
      funext i
      simp [cutSuffix,joinCuts]

theorem card_cutSet (u m:ℕ→ℕ)(lo N K h:ℕ)(hh:h≤N):
    Fintype.card (CutSet u m lo N K h)=
      Fintype.card (WeakSeq lo (u h) h K)*Fintype.card (DescSeq u m h (N-h) K) := by
  rw [Fintype.card_congr (cutEquiv hh),Fintype.card_prod]

def weakSeqHeightsEquiv (lo hi h K:ℕ)(hK:hi<K):
    WeakSeq lo hi h K ≃ RowHeights (0,lo) (h,hi) where
  toFun P:=by
    refine ⟨fun j=> (P.val ⟨j.val,by simpa using j.isLt⟩).val,?_,?_,by simp,P.property.1⟩
    · intro i j hij
      exact P.property.2.1 (show (⟨i.val,by simpa using i.isLt⟩:Fin h)≤⟨j.val,by simpa using j.isLt⟩ from hij)
    · intro i
      exact P.property.2.2 ⟨i.val,by simpa using i.isLt⟩
  invFun R:=by
    refine ⟨fun j=>⟨R.val ⟨j.val,by simpa using j.isLt⟩,(R.property.2.1 ⟨j.val,by simpa using j.isLt⟩).2.trans_lt hK⟩,
      R.property.2.2.2,?_,?_⟩
    · intro i j hij
      exact R.property.1 (show (⟨i.val,by simpa using i.isLt⟩:Fin (h-0))≤⟨j.val,by simpa using j.isLt⟩ from hij)
    · intro i
      exact R.property.2.1 _
  left_inv P:=by
    apply Subtype.ext
    funext i
    apply Fin.ext
    rfl
  right_inv R:=by
    apply Subtype.ext
    funext i
    rfl

theorem card_weakSeq (lo hi h K:ℕ)(hK:hi<K):
    Fintype.card (WeakSeq lo hi h K)=if lo≤hi then (hi-lo+h).choose h else 0 := by
  rw [← Nat.card_eq_fintype_card]
  rw [Nat.card_congr (weakSeqHeightsEquiv lo hi h K hK),Nat.card_congr (pathHeightEquiv _ _).symm,path_count]
  simp only [level,zero_add,Nat.sub_zero]
  by_cases hh:lo≤hi
  · simp [hh]
    congr 1
    omega
  · simp [hh]

#print axioms card_cutSet
#print axioms card_weakSeq
end FMPInverse
