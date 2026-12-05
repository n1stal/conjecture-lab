module
public import CesaroChebBase
public import CesaroBase
public import Mathlib.Data.Int.Interval

@[expose] public section
noncomputable section
namespace Erdos1991Cesaro.Uniform
open Finset Polynomial Set Real Filter
open scoped BigOperators Topology Classical Polynomial

/-- The full-circle grid has twice as many points as the actual cosine pool. -/
def circleAngle {M : ℕ} (b : Fin (2*M)) : ℝ :=
  ((b.val : ℝ)+1/2)*Real.pi/(M:ℝ)

def cosPoint (θ : ℝ) : Domain := ⟨Real.cos θ,Real.cos_mem_Icc _⟩

def NearTuple {n M : ℕ} (a : ℝ) (σ : Fin n → Fin M) : Prop :=
  ∀ i, |chebAngle (σ i)-chebAngle i| ≤ a*Real.pi/(n:ℝ)

/-- All good tuples give actual rows of n distinct points. The fallback for
zero probability invalid tuples is immaterial, but makes the finite
probability space a full dependent product. -/
def tupleRow {n M : ℕ} (σ : Fin n → Fin M) : Row n :=
  if h : Function.Injective σ then
    (Function.Embedding.mk σ h).trans (chebRow M)
  else chebRow n

theorem tupleRow_apply {n M : ℕ} (σ : Fin n → Fin M)
    (h : Function.Injective σ) (i : Fin n) :
    tupleRow σ i = chebRow M (σ i) := by
  simp [tupleRow,h]

theorem nearTuple_strictMono {n M : ℕ} {a : ℝ} (ha : a<1/4)
    {σ : Fin n → Fin M} (hσ : NearTuple a σ) : StrictMono σ := by
  intro i j hij
  have hn : 0<(n:ℝ) := by exact_mod_cast (Nat.zero_lt_of_lt i.isLt)
  have hM : 0<(M:ℝ) := by exact_mod_cast (Nat.zero_lt_of_lt (σ i).isLt)
  have hij' : (i.val:ℝ)+1 ≤ (j.val:ℝ) := by exact_mod_cast (Nat.succ_le_of_lt hij)
  have hag : Real.pi/(n:ℝ) ≤ chebAngle j-chebAngle i := by
    unfold chebAngle
    have he : ((j.val:ℝ)+1/2)*Real.pi/(n:ℝ)-((i.val:ℝ)+1/2)*Real.pi/(n:ℝ)
        = ((j.val:ℝ)-(i.val:ℝ))*(Real.pi/(n:ℝ)) := by ring
    rw [he]
    have hh : 1 ≤ (j.val:ℝ)-(i.val:ℝ) := by linarith
    simpa using mul_le_mul_of_nonneg_right hh (div_nonneg Real.pi_pos.le hn.le)
  have hp : 0<Real.pi/(n:ℝ) := div_pos Real.pi_pos hn
  have hi := abs_le.mp (hσ i)
  have hj := abs_le.mp (hσ j)
  have hshort : a*Real.pi/(n:ℝ) < (Real.pi/(n:ℝ))/4 := by
    rw [mul_div_assoc]
    linarith [mul_lt_mul_of_pos_right ha hp]
  have hang : chebAngle (σ i) < chebAngle (σ j) := by linarith [hi.2,hj.1,hshort]
  by_contra hle
  have hji : σ j ≤ σ i := le_of_not_gt hle
  have hjiv : ((σ j).val:ℝ) ≤ ((σ i).val:ℝ) := by exact_mod_cast hji
  have hangle : chebAngle (σ j) ≤ chebAngle (σ i) := by
    unfold chebAngle
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by linarith) Real.pi_pos.le) hM.le
  exact (not_le_of_gt hang) hangle

theorem nearTuple_injective {n M : ℕ} {a : ℝ} (ha : a<1/4)
    {σ : Fin n → Fin M} (hσ : NearTuple a σ) : Function.Injective σ :=
  (nearTuple_strictMono ha hσ).injective

/-- Coefficient polynomial of the literal actual Lagrange evaluation
functional at a common pool atom. -/
def tupleAtomPoly {n M : ℕ} (σ : Fin n → Fin M) (b : Fin M) : ℝ[X] :=
  ∑ i ∈ (Finset.univ : Finset (Fin n)).filter (fun i => σ i=b),
    cardPoly (tupleRow σ) i

structure RowLaw (a : ℝ) (n M : ℕ) where
  mass : (Fin n→Fin M) → ℝ
  nonneg : ∀ σ, 0≤mass σ
  total : ∑ σ,mass σ=1
  near_of_pos : ∀ σ, 0<mass σ → NearTuple a σ

def lawAtomPoly {a : ℝ} {n M : ℕ} (law : RowLaw a n M) (b : Fin M) : ℝ[X] :=
  ∑ σ, Polynomial.C (law.mass σ) * tupleAtomPoly σ b

def lawEval {a : ℝ} {n M : ℕ} (law : RowLaw a n M)
    (f : Fin M→ℝ) (x : ℝ) : ℝ :=
  ∑ b, f b * (lawAtomPoly law b).eval x

theorem lawAtomPoly_eval {a : ℝ} {n M : ℕ} (law : RowLaw a n M)
    (b : Fin M) (x : ℝ) :
    (lawAtomPoly law b).eval x = ∑ σ, law.mass σ*(tupleAtomPoly σ b).eval x := by
  simp [lawAtomPoly,Polynomial.eval_finsetSum,Polynomial.eval_mul]

theorem tupleAtomPoly_eval_single {n M : ℕ} {σ : Fin n→Fin M}
    (hinj : Function.Injective σ) (b : Fin M) (x : ℝ) :
    (∀ i, σ i≠b) ∧ (tupleAtomPoly σ b).eval x=0 ∨
    ∃ i, σ i=b ∧ (tupleAtomPoly σ b).eval x=(cardPoly (tupleRow σ) i).eval x := by
  by_cases h : ∃ i, σ i=b
  · obtain ⟨i,hi⟩ := h
    right
    refine ⟨i,hi,?_⟩
    have he : (Finset.univ : Finset (Fin n)).filter (fun j=>σ j=b)={i} := by
      ext j
      simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_singleton]
      exact ⟨fun hj=>hinj (hj.trans hi.symm),fun hj=>hj.symm ▸ hi⟩
    simp [tupleAtomPoly,he]
  · left
    have hall : ∀i,σ i≠b := by simpa only [not_exists] using h
    refine ⟨hall,?_⟩
    have he : (Finset.univ : Finset (Fin n)).filter (fun j=>σ j=b)=∅ := by
      ext j
      simp [hall j]
    simp [tupleAtomPoly,he]

theorem tupleAtomPoly_interp {n M : ℕ} {σ : Fin n→Fin M}
    (hinj : Function.Injective σ) (f : Domain→ℝ) (x : Domain) :
    interpEval (tupleRow σ) f x =
      ∑ b : Fin M, f (chebRow M b)*(tupleAtomPoly σ b).eval (x:ℝ) := by
  unfold interpEval tupleAtomPoly
  simp only [Polynomial.eval_finsetSum,Finset.sum_filter,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_eq_single (σ i)]
  · simp [tupleRow_apply σ hinj i]
  · intro b _ hb
    have hb' : σ i≠b := Ne.symm hb
    simp [hb']
  · simp

end Erdos1991Cesaro.Uniform
