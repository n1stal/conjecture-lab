module
public import MatrixModel
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.Algebra.BigOperators.RingEquiv
public import Mathlib.Data.Rat.Cast.Order
@[expose] public section
namespace SuperStandardIncidence
open Finset Matrix Module LinearMap
open scoped BigOperators
noncomputable section

def ambientEval {K : Type*} [CommRing K] {n : ℕ} (c : Word n → K) (b : Word n) : K :=
  ∑ a,c a*(evalEntry a b:K)

def AmbientRep {K : Type*} [CommRing K] {n : ℕ} (k : ℕ) (f c : Word n → K) : Prop :=
  (∀ a, ¬RowFamily n k a → c a=0) ∧
  ∀ b, StdFamily n k b → ambientEval c b=f b

def HasInterpolation (K : Type*) [CommRing K] (n k : ℕ) : Prop :=
  ∀ f : Word n → K, ∃! c : Word n → K, AmbientRep k f c

def extendCoeff {K : Type*} [CommRing K] {n i : ℕ} (c : SourceRows n i → K) (a : Word n) : K := by
  classical
  exact if ha : RowFamily n i a then c (rowEquiv n i ⟨a,ha⟩) else 0

theorem extendCoeff_row {K : Type*} [CommRing K] {n i} (c : SourceRows n i → K)
    (A : SourceRows n i) : extendCoeff c (wordOf A.val)=c A := by
  classical
  have ha := ((rowEquiv n i).symm A).property
  change RowFamily n i (wordOf A.val) at ha
  unfold extendCoeff
  rw [dite_eq_left ha]
  congr 1
  apply Subtype.ext
  exact support_wordOf _

theorem extendCoeff_zero {K : Type*} [CommRing K] {n i} (c : SourceRows n i → K)
    (a : Word n) (ha : ¬RowFamily n i a) : extendCoeff c a=0 := by
  classical
  simp [extendCoeff,ha]

theorem extend_restrict {K : Type*} [CommRing K] {n i k}
    (hik : k ≤ i) (c : Word n→K) (hc:∀a,¬RowFamily n k a→c a=0) :
    extendCoeff (fun A : SourceRows n i => c (wordOf A.val))=c := by
  classical
  funext a
  by_cases ha:RowFamily n i a
  · rw [extendCoeff,dite_eq_left ha]
    change c (wordOf (support a))=c a
    rw [wordOf_support]
  · rw [extendCoeff_zero _ _ ha,hc a (fun h=>ha (rowFamily_mono hik a h))]

theorem ambient_extend_sum {K : Type*} [CommRing K] {n i} [fr:Fintype (SourceRows n i)]
    (c : SourceRows n i → K) (b : Word n) :
    ambientEval (extendCoeff c) b =
      ∑ A : SourceRows n i, c A * ((if A.val ⊆ support b then 1 else 0 : ℤ):K) := by
  classical
  unfold ambientEval
  have hzero (a : Word n) (ha : ¬RowFamily n i a) :
      extendCoeff c a * (evalEntry a b:K)=0 := by rw [extendCoeff_zero _ _ ha,zero_mul]
  calc
    _ = ∑ a ∈ univ.filter (RowFamily n i), extendCoeff c a * (evalEntry a b:K) := by
      symm
      apply sum_filter_of_ne
      intro a _ ha
      by_contra hn
      exact ha (hzero a hn)
    _ = ∑ a : {a : Word n // RowFamily n i a}, extendCoeff c a.val * (evalEntry a.val b:K) := by
      rw [←Finset.sum_subtype_eq_sum_filter]
      congr 1
      ext x
      simp
    _ = _ := by
      apply Fintype.sum_equiv (rowEquiv n i)
      intro a
      rw [extendCoeff,dite_eq_left a.property,evalEntry_eq_subset]
      rfl

def sourceEval {K : Type*} [CommRing K] {n i j} [fr:Fintype (SourceRows n i)]
    (c : SourceRows n i→K) (B : SourceCols n j) : K :=
  ∑ A,c A*(sourceMatrix n i j A B:K)

theorem ambient_extend_col {K : Type*} [CommRing K] {n i j} [fr:Fintype (SourceRows n i)]
    (c : SourceRows n i→K) (B : SourceCols n j) :
    ambientEval (extendCoeff c) (wordOf B.val) = sourceEval c B := by
  rw [ambient_extend_sum,support_wordOf]
  rfl

theorem column_restrict {K : Type*} [CommRing K] {n i j} [fr:Fintype (SourceRows n i)]
    (c : SourceRows n i → K) (b : Word n) (hb : StdFamily n j b) :
    ambientEval (extendCoeff c) b = sourceEval c (colEquiv n j ⟨b,hb⟩) := by
  have h := ambient_extend_col c (colEquiv n j ⟨b,hb⟩)
  change ambientEval (extendCoeff c) (wordOf (support b)) = _ at h
  rwa [wordOf_support] at h

def extendValues {K : Type*} [CommRing K] {n j}
    (y : SourceCols n j→K) (b:Word n) : K := by
  classical
  exact if hb : StdFamily n j b then y (colEquiv n j ⟨b,hb⟩) else 0

theorem extendValues_col {K : Type*} [CommRing K] {n j}
    (y : SourceCols n j→K) (B : SourceCols n j) : extendValues y (wordOf B.val)=y B := by
  classical
  have hb:=((colEquiv n j).symm B).property
  change StdFamily n j (wordOf B.val) at hb
  unfold extendValues
  rw [dite_eq_left hb]
  congr 1
  exact Subtype.ext (support_wordOf _)

theorem source_surj {K : Type*} [CommRing K] {n i j} [fr:Fintype (SourceRows n i)]
    (hij : j ≤ i) (h : HasInterpolation K n j) :
    Function.Surjective (sourceEval (n:=n) (i:=i) (j:=j) (K:=K)) := by
  intro y
  obtain ⟨c,hc,_⟩:=h (extendValues y)
  refine ⟨fun A => c (wordOf A.val),?_⟩
  funext B
  have he:=ambient_extend_col (fun A : SourceRows n i => c (wordOf A.val)) B
  rw [extend_restrict hij c hc.1] at he
  have hp : StdFamily n j (wordOf B.val) := ((colEquiv n j).symm B).property
  rw [←he,hc.2 _ hp,extendValues_col]

theorem source_inj {K : Type*} [CommRing K] {n i j} [fr:Fintype (SourceRows n i)]
    (hij : i ≤ j) (h : HasInterpolation K n j) :
    Function.Injective (sourceEval (n:=n) (i:=i) (j:=j) (K:=K)) := by
  intro c d he
  let f := ambientEval (extendCoeff c)
  have hc : AmbientRep j f (extendCoeff c) := ⟨fun a ha=>extendCoeff_zero c a
      (fun hh=>ha (rowFamily_mono hij a hh)),fun _ _=>rfl⟩
  have hd : AmbientRep j f (extendCoeff d) := by
    refine ⟨fun a ha=>extendCoeff_zero d a (fun hh=>ha (rowFamily_mono hij a hh)),?_⟩
    intro b hb
    unfold f
    rw [column_restrict d b hb,column_restrict c b hb,he]
  have hx := (h f).unique hc hd
  funext A
  have hv := congrFun hx (wordOf A.val)
  rwa [extendCoeff_row,extendCoeff_row] at hv

theorem cast_eval {n : ℕ} (c:Word n→ℤ) (b:Word n) :
    ((ambientEval c b : ℤ):ℚ)=ambientEval (fun a=>(c a:ℚ)) b := by
  simp [ambientEval,Int.cast_sum,Int.cast_mul]

theorem cast_extend {n i : ℕ} (c:SourceRows n i→ℤ) :
    (fun a=>((extendCoeff (K:=ℤ) c a:ℤ):ℚ))=extendCoeff (fun A=>(c A:ℚ)) := by
  classical
  funext a
  by_cases ha:RowFamily n i a
  · simp [extendCoeff,ha]
  · simp [extendCoeff,ha]

theorem index_one_from_interpolation {n i j} [fr:Fintype (SourceRows n i)]
    (hZ : HasInterpolation ℤ n j) (hQ : HasInterpolation ℚ n j) :
    IndexOne (sourceMatrix n i j) := by
  intro y hy
  by_cases hij:j ≤ i
  · obtain ⟨d,hd⟩:=source_surj hij hZ y
    exact ⟨d,fun B=>congrFun hd B⟩
  · have hle:i ≤ j:=by omega
    obtain ⟨a,ha⟩:=hy
    obtain ⟨c,hc,_⟩:=hZ (extendValues y)
    have hrep : AmbientRep j (fun b=>((extendValues (K:=ℤ) y b:ℤ):ℚ)) (fun b=>(c b:ℚ)) := by
      refine ⟨fun b hb=>by simp [hc.1 b hb],?_⟩
      intro b hb
      rw [←cast_eval,hc.2 b hb]
    have ha' : AmbientRep j (fun b=>((extendValues (K:=ℤ) y b:ℤ):ℚ)) (extendCoeff a) := by
      refine ⟨fun b hb=>extendCoeff_zero a b (fun hh=>hb (rowFamily_mono hle b hh)),?_⟩
      intro b hb
      rw [column_restrict a b hb]
      unfold sourceEval
      rw [ha]
      simp [extendValues,hb]
    have he := (hQ _).unique hrep ha'
    have hs : ∀ b,¬RowFamily n i b→c b=0 := by
      intro b hb
      have hh:=congrFun he b
      rw [extendCoeff_zero a b hb] at hh
      exact_mod_cast hh
    refine ⟨fun A=>c (wordOf A.val),?_⟩
    intro B
    have hh:=ambient_extend_col (fun A : SourceRows n i => c (wordOf A.val)) B
    rw [extend_restrict (le_refl i) c hs] at hh
    change sourceEval (fun A : SourceRows n i=>c (wordOf A.val)) B = y B
    have hp : StdFamily n j (wordOf B.val) := ((colEquiv n j).symm B).property
    rw [←hh,hc.2 _ hp,extendValues_col]

end
end SuperStandardIncidence
