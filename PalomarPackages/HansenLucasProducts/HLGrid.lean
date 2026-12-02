module
public import HLModel
public import Mathlib.Data.Fintype.Prod
@[expose] public section
namespace HL
open Finset
open scoped BigOperators
set_option maxHeartbeats 1500000

abbrev GridV (m:ℕ) := Fin m × Fin m

def gridAdj {m:ℕ} (v w:GridV m) : Prop :=
  (v.1=w.1 ∧ v.2≠w.2) ∨ (v.1≠w.1 ∧ v.2=w.2)

instance {m} (v w:GridV m) : Decidable (gridAdj v w) :=
  inferInstanceAs (Decidable ((v.1=w.1 ∧ v.2≠w.2) ∨ (v.1≠w.1 ∧ v.2=w.2)))

def gridDist {m:ℕ} (v w:GridV m) : ℕ :=
  (if v.1=w.1 then 0 else 1)+(if v.2=w.2 then 0 else 1)

lemma gridAdj_symm {m} {v w:GridV m} : gridAdj v w ↔ gridAdj w v := by
  unfold gridAdj
  tauto

lemma gridDist_self {m} (v:GridV m) : gridDist v v=0 := by simp [gridDist]
lemma gridDist_le_two {m} (v w:GridV m):gridDist v w ≤ 2 := by unfold gridDist; split_ifs <;> omega

lemma coord_triangle {α:Type*} [DecidableEq α] (a b c:α) :
    (if a=c then (0:ℕ) else 1) ≤ (if a=b then 0 else 1)+(if b=c then 0 else 1) := by
  by_cases h1:a=b <;> by_cases h2:b=c <;> by_cases h3:a=c <;> simp_all

lemma gridDist_triangle {m} (v w z:GridV m):gridDist v z ≤ gridDist v w+gridDist w z := by
  have h1:=coord_triangle v.1 w.1 z.1
  have h2:=coord_triangle v.2 w.2 z.2
  unfold gridDist
  omega

lemma gridDist_edge {m} {v w:GridV m} (h:gridAdj v w):gridDist v w=1 := by
  rcases h with ⟨h1,h2⟩|⟨h1,h2⟩ <;> simp [gridDist,h1,h2]

inductive GridWalkLen (m:ℕ) : GridV m→GridV m→ℕ→Prop
  | nil (v:GridV m) : GridWalkLen m v v 0
  | cons {v w z:GridV m} {d:ℕ} (h:gridAdj v w) (t:GridWalkLen m w z d) :
      GridWalkLen m v z (d+1)

lemma gridWalk_bound {m} {v w:GridV m} {d:ℕ} (p:GridWalkLen m v w d) : gridDist v w ≤ d := by
  induction p with
  | nil => simp [gridDist_self]
  | @cons v w z d h p ih =>
    have h' := gridDist_triangle v w z
    rw [gridDist_edge h] at h'
    omega

lemma grid_path {m} (v w:GridV m) : GridWalkLen m v w (gridDist v w) := by
  by_cases h1:v.1=w.1
  · by_cases h2:v.2=w.2
    · have he:v=w:=Prod.ext h1 h2
      subst w
      rw [gridDist_self]
      exact GridWalkLen.nil v
    · have h:gridAdj v w:=Or.inl ⟨h1,h2⟩
      rw [gridDist_edge h]
      exact GridWalkLen.cons h (GridWalkLen.nil w)
  · by_cases h2:v.2=w.2
    · have h:gridAdj v w:=Or.inr ⟨h1,h2⟩
      rw [gridDist_edge h]
      exact GridWalkLen.cons h (GridWalkLen.nil w)
    · let u : GridV m := (v.1,w.2)
      have ha:gridAdj v u:=Or.inl ⟨rfl,h2⟩
      have hb:gridAdj u w:=Or.inr ⟨h1,rfl⟩
      have hd:gridDist v w=2:=by simp [gridDist,h1,h2]
      rw [hd]
      exact GridWalkLen.cons ha (GridWalkLen.cons hb (GridWalkLen.nil w))

theorem grid_distance_fidelity {m} (v w:GridV m) :
    GridWalkLen m v w (gridDist v w) ∧ ∀d, GridWalkLen m v w d→gridDist v w ≤ d :=
  ⟨grid_path v w,fun _ h=>gridWalk_bound h⟩

noncomputable def gridNorm {m:ℕ} (x:GridV m→ℝ) : ℝ := ∑ v,x v^2

noncomputable def gridEnergy {m:ℕ} (x:GridV m→ℝ) : ℝ :=
  (∑ v,∑ w,if gridAdj v w then (x v+x w)^2 else 0)/2

def gridQRatios (m:ℕ) : Set ℝ :=
  {r | ∃ x:GridV m→ℝ,0 < gridNorm x ∧ r=gridEnergy x/gridNorm x}

noncomputable def gridQIndex (m:ℕ) : ℝ := sSup (gridQRatios m)

noncomputable def degMass {m:ℕ} (v:GridV m) : ℝ :=
  ∑ w,if gridAdj v w then 1 else 0

lemma degMass_bound {m:ℕ} (v:GridV m) : degMass v ≤ 2*(m:ℝ) := by
  unfold degMass
  calc
    _ ≤ ∑ w:GridV m,((if v.1=w.1 then (1:ℝ) else 0)+(if v.2=w.2 then 1 else 0)) := by
      apply sum_le_sum
      intro w hw
      by_cases h1:v.1=w.1 <;> by_cases h2:v.2=w.2 <;> simp [gridAdj,h1,h2]
    _ = _ := by
      rw [sum_add_distrib]
      simp only [Fintype.sum_prod_type]
      have h1 : (∑ a:Fin m,∑ b:Fin m,if v.1=a then (1:ℝ) else 0)=(m:ℝ) := by
        rw [sum_comm]
        simp [sum_ite_eq]
      have h2 : (∑ a:Fin m,∑ b:Fin m,if v.2=b then (1:ℝ) else 0)=(m:ℝ) := by
        simp [sum_ite_eq]
      rw [h1,h2]
      ring

lemma gridEnergy_bound {m:ℕ} (x:GridV m→ℝ) : gridEnergy x ≤ 4*(m:ℝ)*gridNorm x := by
  unfold gridEnergy gridNorm
  apply (div_le_iff₀ (by norm_num : (0:ℝ) < 2)).2
  calc
    _ ≤ ∑ v:GridV m,∑ w:GridV m,if gridAdj v w then 2*x v^2+2*x w^2 else 0 := by
      apply sum_le_sum
      intro v hv
      apply sum_le_sum
      intro w hw
      by_cases he:gridAdj v w
      · simp [he]; nlinarith [sq_nonneg (x v-x w)]
      · simp [he]
    _ = ∑ v:GridV m,∑ w:GridV m,((if gridAdj v w then 2*x v^2 else 0)+(if gridAdj v w then 2*x w^2 else 0)) := by
      apply sum_congr rfl
      intro v hv
      apply sum_congr rfl
      intro w hw
      split_ifs <;> simp
    _ = 2*(∑ v:GridV m,2*x v^2*degMass v) := by
      simp_rw [sum_add_distrib]
      have hc : (∑ v:GridV m,∑ w:GridV m,if gridAdj v w then 2*x w^2 else 0)=
          ∑ v:GridV m,∑ w:GridV m,if gridAdj v w then 2*x v^2 else 0 := by
        rw [sum_comm]
        apply sum_congr rfl
        intro v hv
        apply sum_congr rfl
        intro w hw
        by_cases h:gridAdj v w
        · simp [h,gridAdj_symm.mp h]
        · have h' : ¬gridAdj w v := fun hh=>h (gridAdj_symm.mp hh)
          simp [h,h']
      rw [hc]
      have hrow : (∑ v:GridV m,∑ w:GridV m,if gridAdj v w then 2*x v^2 else 0)=
          ∑ v:GridV m,2*x v^2*degMass v := by
        apply sum_congr rfl
        intro v hv
        unfold degMass
        rw [mul_sum]
        apply sum_congr rfl
        intro w hw
        split_ifs <;> ring
      rw [hrow]
      ring
    _ ≤ _ := by
      have hh : (∑ v:GridV m,2*x v^2*degMass v) ≤ ∑ v:GridV m,2*x v^2*(2*(m:ℝ)) := by
        apply sum_le_sum
        intro v hv
        exact mul_le_mul_of_nonneg_left (degMass_bound v) (by positivity)
      have he : (∑ v:GridV m,2*x v^2*(2*(m:ℝ)))=4*(m:ℝ)*(∑v,x v^2) := by
        rw [mul_sum]
        apply sum_congr rfl
        intro v hv; ring
      rw [he] at hh
      linarith

lemma gridQ_nonempty (m:ℕ) (hm:0 < m): (gridQRatios m).Nonempty := by
  refine ⟨_,(fun _=>1),?_,rfl⟩
  unfold gridNorm
  simp [GridV]
  positivity

lemma gridQ_upper (m:ℕ) (hm:0 < m):gridQIndex m ≤ 4*(m:ℝ) := by
  apply csSup_le (gridQ_nonempty m hm)
  rintro v ⟨x,hx,rfl⟩
  exact (div_le_iff₀ hx).2 (gridEnergy_bound x)

noncomputable def gridTotal {m:ℕ} (v:GridV m) : ℝ :=
  ∑ w,(gridDist v w:ℝ)

def gridTotals (m:ℕ) : Set ℝ := {r | ∃ v:GridV m,r=gridTotal v}

noncomputable def gridRemoteness (m:ℕ) : ℝ := sSup (gridTotals m)/((m:ℝ)^2-1)

lemma gridRemote_upper (m:ℕ) (hm:2 ≤ m):gridRemoteness m ≤ 3 := by
  have ne:(gridTotals m).Nonempty := ⟨_,(⟨0,by omega⟩,⟨0,by omega⟩),rfl⟩
  have hbound : sSup (gridTotals m) ≤ 2*(m:ℝ)^2 := by
    apply csSup_le ne
    rintro r ⟨v,rfl⟩
    unfold gridTotal
    calc
      _ ≤ ∑ w:GridV m,(2:ℝ) := sum_le_sum fun w _=>by exact_mod_cast gridDist_le_two v w
      _ = _ := by simp [GridV]; ring
  have hm' : (2:ℝ) ≤ m := by exact_mod_cast hm
  unfold gridRemoteness
  apply (div_le_iff₀ (by nlinarith : 0 < (m:ℝ)^2-1)).2
  nlinarith

theorem grid_order (m:ℕ):Fintype.card (GridV m)=m^2 := by simp [GridV,pow_two]

/-- The lower-sum inequality (18) of Hansen–Lucas Conjecture 23 is false
for every rook graph of side 2N with N≥9. -/
theorem conjecture23_sum_counterexamples (N:ℕ) (hN:9 ≤ N) :
    let n := Fintype.card (GridV (2*N))
    4 ≤ n ∧ Even n ∧
      gridQIndex (2*N)+gridRemoteness (2*N)<
        4+((n:ℝ)^2)/(4*((n:ℝ)-1)) := by
  dsimp only
  rw [grid_order]
  have hN' : (9:ℝ) ≤ N := by exact_mod_cast hN
  have hNp : 0 < (N:ℝ) := by linarith
  refine ⟨?_,?_,?_⟩
  · nlinarith
  · refine ⟨2*N*N,?_⟩
    ring
  · have hq := gridQ_upper (2*N) (by omega)
    have hr := gridRemote_upper (2*N) (by omega)
    push_cast at hq
    push_cast
    have hs : 8*(N:ℝ)+3 < 4+(N:ℝ)^2 := by
      nlinarith [sq_nonneg ((N:ℝ)-9)]
    have ht : (N:ℝ)^2 ≤ ((2*(N:ℝ))^2)^2/(4*((2*(N:ℝ))^2-1)) := by
      apply (le_div_iff₀ (by nlinarith : 0 < 4*((2*(N:ℝ))^2-1))).2
      nlinarith [sq_nonneg (N:ℝ)]
    have hu : gridQIndex (2*N)+gridRemoteness (2*N) ≤ 8*(N:ℝ)+3 := by linarith
    exact hu.trans_lt (hs.trans_le (by linarith [ht]))

#print axioms conjecture23_sum_counterexamples
end HL
