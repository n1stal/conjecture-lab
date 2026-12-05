module
public import PowerSumInteriorAsymptotic
public import PowerSumExterior
public import PowerSumExteriorUpper

@[expose] public section
noncomputable section
namespace Erdos1983PowerSum
open Filter Set Real
open scoped Topology BigOperators Classical

/-- Literal unit-modulus marked-coordinate domains, without imposing a particular phase. -/
def InsideUnit {n : ℕ} (z : Fin n→ℂ) : Prop :=
  ∃ i : Fin n, ‖z i‖=1 ∧ ∀ j : Fin n, j≠i→‖z j‖<1

def OutsideUnit {n : ℕ} (z : Fin n→ℂ) : Prop :=
  ∃ i : Fin n, ‖z i‖=1 ∧ ∀ j : Fin n, j≠i→1<‖z j‖

theorem inside_unit {n : ℕ} {z : Fin n→ℂ} (h : Inside z) : InsideUnit z := by
  obtain ⟨i,hi,hrest⟩:=h
  exact ⟨i,by simp [hi],hrest⟩

theorem outside_unit {n : ℕ} {z : Fin n→ℂ} (h : Outside z) : OutsideUnit z := by
  obtain ⟨i,hi,hrest⟩:=h
  exact ⟨i,by simp [hi],hrest⟩

def insideValues (n : ℕ) : Set ℝ :=
  {s|∃ z : Fin n→ℂ, InsideUnit z ∧ s=powerTotal z}

def outsideValues (n : ℕ) : Set ℝ :=
  {s|∃ z : Fin n→ℂ, OutsideUnit z ∧ s=powerTotal z}

/-- Erdős's printed minima are interpreted as infima, since strict radii
need not give compact domains. No extrema are postulated. -/
def insideInf (n : ℕ) : ℝ := sInf (insideValues n)
def outsideInf (n : ℕ) : ℝ := sInf (outsideValues n)

theorem insideValues_bddBelow (n : ℕ) : BddBelow (insideValues n) := by
  refine ⟨0,?_⟩
  intro s hs
  obtain ⟨z,hz,rfl⟩:=hs
  exact powerTotal_nonneg z

theorem outsideValues_bddBelow (n : ℕ) : BddBelow (outsideValues n) := by
  refine ⟨0,?_⟩
  intro s hs
  obtain ⟨z,hz,rfl⟩:=hs
  exact powerTotal_nonneg z

theorem insideValues_nonempty {n : ℕ} (hn : 0<n) : (insideValues n).Nonempty := by
  let i : Fin n := ⟨0,hn⟩
  let z : Fin n→ℂ := fun j=>if j=i then 1 else 0
  refine ⟨powerTotal z,z,?_,rfl⟩
  refine ⟨i,by simp [z],?_⟩
  intro j hj
  simp [z,hj]

theorem outsideValues_nonempty {n : ℕ} (hn : 0<n) : (outsideValues n).Nonempty := by
  obtain ⟨z,hz,_⟩:=exterior_total_upper_approx hn 1 (by norm_num)
  exact ⟨powerTotal z,z,outside_unit hz,rfl⟩

/-- Sharp leading logarithmic coefficient of the literal strict interior
infimum, and not merely a sequence of selected dimensions. -/
theorem interior_inf_epsilon (ε : ℝ) (hε : 0<ε) :
    ∀ᶠ n : ℕ in atTop,
      (1/2-ε)*Real.log (n:ℝ) ≤ insideInf n ∧
      insideInf n≤(1/2+ε)*Real.log (n:ℝ) := by
  filter_upwards [sharp_universal_lower ε hε,sharp_interior_upper ε hε,
    eventually_ge_atTop (1:ℕ)] with n hlow hup hn
  constructor
  · apply le_csInf (insideValues_nonempty (by omega))
    intro s hs
    obtain ⟨z,⟨i,hi,_⟩,rfl⟩:=hs
    exact hlow z ⟨i,hi⟩
  · obtain ⟨z,hz,hbound⟩:=hup
    exact (csInf_le (insideValues_bddBelow n)
      (show powerTotal z∈insideValues n from ⟨z,inside_unit hz,rfl⟩)).trans hbound

theorem interior_inf_ratio :
    Tendsto (fun n : ℕ=>insideInf n/Real.log (n:ℝ)) atTop (𝓝 (1/2:ℝ)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [interior_inf_epsilon (ε/2) (by positivity),
    eventually_ge_atTop (2:ℕ)] with n hn h2
  have hlog : 0<Real.log (n:ℝ) := Real.log_pos (by exact_mod_cast (show 1<n by omega))
  have hl := (le_div_iff₀ hlog).mpr hn.1
  have hu := (div_le_iff₀ hlog).mpr (show insideInf n≤(1/2+ε/2)*Real.log (n:ℝ) from hn.2)
  rw [Real.dist_eq,abs_lt]
  constructor <;> linarith

/-- First original question: f(n) tends to infinity. -/
theorem interior_inf_diverges : Tendsto insideInf atTop atTop := by
  apply tendsto_atTop.mpr
  intro b
  filter_upwards [interior_inf_epsilon (1/4) (by norm_num),
    eventually_log_ge (4*b)] with n hn hlog
  linarith [hn.1]

/-- Second original question: the strict exterior infimum is of linear
order, with explicit uniform constants for every positive degree. -/
theorem exterior_inf_bounds {n : ℕ} (hn : 0<n) :
    (n:ℝ)/2≤outsideInf n ∧ outsideInf n≤(n:ℝ) := by
  constructor
  · apply le_csInf (outsideValues_nonempty hn)
    intro s hs
    obtain ⟨z,⟨i,hi,hrest⟩,rfl⟩:=hs
    apply exterior_total_lower z
    intro j
    by_cases hj:j=i
    · subst j
      rw [hi]
    · exact (hrest j hj).le
  · by_contra! hbad
    let ε:= (outsideInf n-(n:ℝ))/2
    have he : 0<ε := by dsimp [ε]; linarith
    obtain ⟨z,hz,hbound⟩:=exterior_total_upper_approx hn ε he
    have hInf := csInf_le (outsideValues_bddBelow n)
      (show powerTotal z∈outsideValues n from ⟨z,outside_unit hz,rfl⟩)
    change outsideInf n ≤ powerTotal z at hInf
    dsimp [ε] at hbound
    linarith

#print axioms universal_total_bound
#print axioms sharp_universal_lower
#print axioms sharp_interior_upper
#print axioms exterior_total_lower
#print axioms exterior_total_upper_approx
#print axioms interior_inf_epsilon
#print axioms interior_inf_ratio
#print axioms interior_inf_diverges
#print axioms exterior_inf_bounds

end Erdos1983PowerSum
