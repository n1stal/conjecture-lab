module
public import EHPUniformScale
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Tactic.Push

@[expose] public section
noncomputable section
namespace GHRAOne
open Set Filter Finset
open scoped BigOperators Classical Topology

private def circleIntoOutlier (c D : ℝ) (x : circleSet c) : circleOutlierSet c D :=
  ⟨(x:ℂ),Or.inl x.property⟩

private theorem circleIntoOutlier_injective (c D : ℝ) :
    Function.Injective (circleIntoOutlier c D) := by
  intro x y h
  apply Subtype.ext
  exact congrArg (fun z : circleOutlierSet c D => (z:ℂ)) h

private theorem circleOutlier_log_lower (c D : ℝ) (hc:0<c) (n:ℕ)
    (hp : 0<transfiniteDiameter (circleSet c) n) :
    0<transfiniteDiameter (circleOutlierSet c D) n ∧
    Real.log (transfiniteDiameter (circleSet c) n) ≤
      Real.log (transfiniteDiameter (circleOutlierSet c D) n) := by
  obtain ⟨x,hx,_⟩ := exists_fekete (circleSet_compact c) (circleSet_nonempty hc.le) n
  have hix := fekete_injective_of_pos n x hx hp
  let y := circleIntoOutlier c D ∘ x
  have hiy : Function.Injective y := (circleIntoOutlier_injective c D).comp hix
  obtain ⟨hpos,hbound⟩:=log_transfinite_ge_tuple (circleOutlier_compact c D)
    (circleOutlier_nonempty c D) n y hiy
  have hs : pairLogSum n y = pairLogSum n x := rfl
  exact ⟨hpos,by rw [fekete_log_eq n x hx hix]; rw [hs] at hbound; exact hbound⟩

/-- Ordered log-pair sum of an actual tuple, deleting one specified index.
There is exactly one contribution for each orientation of each surviving
point paired with the deleted point. -/
private theorem pairLogSum_delete {K : Set ℂ} (n : ℕ)
    (x : Fin (n+3) → K) (p : Fin (n+3)) :
    pairLogSum (n+1) x =
      pairLogSum n (x ∘ p.succAbove) +
      (∑ j : Fin (n+2), logKernel (x p) (x (p.succAbove j))) +
      (∑ i : Fin (n+2), logKernel (x (p.succAbove i)) (x p)) := by
  unfold pairLogSum
  simp only [Function.comp_apply]
  rw [Fin.sum_univ_succAbove (fun i : Fin (n+3) =>
    ∑ j : Fin (n+3), if i=j then 0 else logKernel (x i) (x j)) p]
  have hrow (i : Fin (n+3)) :
      (∑ j : Fin (n+3), if i=j then 0 else logKernel (x i) (x j)) =
      (if i=p then 0 else logKernel (x i) (x p)) +
        ∑ j : Fin (n+2), if i=p.succAbove j then 0 else logKernel (x i) (x (p.succAbove j)) :=
    Fin.sum_univ_succAbove _ p
  rw [hrow p]
  simp_rw [hrow]
  simp only [ite_true,zero_add,Fin.ne_succAbove,Fin.succAbove_ne,ite_false,
    Fin.succAbove_right_inj,Finset.sum_add_distrib]
  ring

/-- Finite upper bound after deletion of the unique possible outlier of
an injective maximizing tuple. Both the no-outlier case and the one-outlier
case are retained as a max, avoiding all assumptions about sign of logs. -/
theorem circleOutlier_log_upper (c D : ℝ) (hc : 0<c) (hD : 2*c<D) (n:ℕ)
    (hp : 0<transfiniteDiameter (circleSet c) (n+1)) :
    Real.log (transfiniteDiameter (circleOutlierSet c D) (n+1)) ≤
      max (Real.log (transfiniteDiameter (circleSet c) (n+1)))
        (((n:ℝ)+1)/((n:ℝ)+3)*Real.log (transfiniteDiameter (circleSet c) n) +
          2/((n:ℝ)+3)*Real.log (D+c)) := by
  have hpos := (circleOutlier_log_lower c D hc (n+1) hp).1
  obtain ⟨x,hx,_⟩ := exists_fekete (circleOutlier_compact c D)
    (circleOutlier_nonempty c D) (n+1)
  have hi := fekete_injective_of_pos (n+1) x hx hpos
  by_cases hall : ∀ i, (x i:ℂ) ∈ circleSet c
  · apply le_trans _ (le_max_left _ _)
    let y : Fin (n+3) → circleSet c := fun i=>⟨(x i:ℂ),hall i⟩
    have hj : Function.Injective y := by
      intro i j he
      exact hi (Subtype.ext (congrArg (fun z : circleSet c => (z:ℂ)) he))
    have hs : pairLogSum (n+1) x = pairLogSum (n+1) y := rfl
    rw [fekete_log_eq (n+1) x hx hi,hs]
    exact (log_transfinite_ge_tuple (circleSet_compact c) (circleSet_nonempty hc.le)
      (n+1) y hj).2
  · push_neg at hall
    obtain ⟨p,hp'⟩ := hall
    have hDpos : 0<D := by linarith
    have hxp : (x p:ℂ) = (D:ℂ) :=
      Set.mem_singleton_iff.mp ((x p).property.resolve_left hp')
    have hother (j : Fin (n+2)) : (x (p.succAbove j):ℂ) ∈ circleSet c := by
      by_contra hn
      have he : (x (p.succAbove j):ℂ) = (D:ℂ) :=
        Set.mem_singleton_iff.mp ((x (p.succAbove j)).property.resolve_left hn)
      exact Fin.succAbove_ne p j (hi (Subtype.ext (he.trans hxp.symm)))
    let y : Fin (n+2) → circleSet c := fun j => ⟨(x (p.succAbove j):ℂ),hother j⟩
    have hj : Function.Injective y := by
      intro i j he
      apply (Fin.succAbove_right_injective (p:=p))
      exact hi (Subtype.ext (congrArg (fun z : circleSet c => (z:ℂ)) he))
    have hbound := (log_transfinite_ge_tuple (circleSet_compact c) (circleSet_nonempty hc.le)
      n y hj).2
    have hs : pairLogSum n (x ∘ p.succAbove) = pairLogSum n y := rfl
    have hlog (j:Fin (n+2)) : logKernel (x p) (x (p.succAbove j)) ≤ Real.log (D+c) := by
      unfold logKernel
      apply Real.log_le_log
      · exact dist_pos.mpr (fun h => Fin.ne_succAbove p j (hi h))
      · change dist (x p:ℂ) (x (p.succAbove j):ℂ) ≤ D+c
        have hn : ‖(x (p.succAbove j):ℂ)‖ = c := hother j
        rw [hxp]
        calc
          _ ≤ ‖(D:ℂ)‖ + ‖(x (p.succAbove j):ℂ)‖ := dist_le_norm_add_norm _ _
          _ = _ := by rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos hDpos,hn]
    have hcross₁ : (∑ j : Fin (n+2), logKernel (x p) (x (p.succAbove j))) ≤
        ((n:ℝ)+2)*Real.log (D+c) := by
      calc
        _ ≤ ∑ _j : Fin (n+2),Real.log (D+c) := Finset.sum_le_sum (fun j _=>hlog j)
        _ = _ := by simp [Finset.sum_const,nsmul_eq_mul,Nat.cast_add]
    have hcross₂ : (∑ j : Fin (n+2), logKernel (x (p.succAbove j)) (x p)) ≤
        ((n:ℝ)+2)*Real.log (D+c) := by
      simp_rw [logKernel_comm (x (p.succAbove _)) (x p)]
      exact hcross₁
    have hb : pairLogSum n y ≤ ((n:ℝ)+2)*((n:ℝ)+1)*
        Real.log (transfiniteDiameter (circleSet c) n) := by
      have h := (div_le_iff₀ (by positivity : 0<((n:ℝ)+2)*((n:ℝ)+1))).mp hbound
      linarith only [h]
    have hsum : pairLogSum (n+1) x ≤ ((n:ℝ)+2)*((n:ℝ)+1)*
        Real.log (transfiniteDiameter (circleSet c) n) +
        2*((n:ℝ)+2)*Real.log (D+c) := by
      rw [pairLogSum_delete n x p,hs]
      linarith only [hb,hcross₁,hcross₂]
    apply le_trans _ (le_max_right _ _)
    rw [fekete_log_eq (n+1) x hx hi]
    push_cast
    calc
      _ ≤ (((n:ℝ)+2)*((n:ℝ)+1)*Real.log (transfiniteDiameter (circleSet c) n) +
          2*((n:ℝ)+2)*Real.log (D+c)) /
          ((((n:ℝ)+1)+2)*(((n:ℝ)+1)+1)) :=
        div_le_div_of_nonneg_right hsum (by positivity)
      _ = _ := by field_simp <;> ring

/-- Adding one isolated outlier to the radius-c circle leaves its actual
transfinite-diameter capacity exactly c. For each n the bound uses the
same true finite distance products, not a measure assumption. -/
theorem circleOutlier_transfinite {c D : ℝ} (hc : 0<c) (hD : 2*c<D) :
    Tendsto (transfiniteDiameter (circleOutlierSet c D)) atTop (𝓝 c) := by
  have hC := circleSet_transfinite hc
  have hpos : ∀ᶠ n in atTop, 0<transfiniteDiameter (circleSet c) n :=
    hC.eventually_const_lt hc
  have hlog : Tendsto (fun n=>Real.log (transfiniteDiameter (circleSet c) n))
      atTop (𝓝 (Real.log c)) := by
    simpa only [Function.comp_def] using
      (Real.continuousAt_log hc.ne').tendsto.comp hC
  have hshift : Tendsto (fun n=>Real.log (transfiniteDiameter (circleSet c) (n+1)))
      atTop (𝓝 (Real.log c)) := (tendsto_add_atTop_iff_nat 1).2 hlog
  have hposshift : ∀ᶠ n in atTop, 0<transfiniteDiameter (circleSet c) (n+1) :=
    (tendsto_add_atTop_nat 1).eventually hpos
  have hratio : Tendsto (fun n : ℕ => ((n:ℝ)+1)/((n:ℝ)+3)) atTop (𝓝 1) := by
    have H := (tendsto_natCast_div_add_atTop (2:ℝ)).comp (tendsto_add_atTop_nat 1)
    convert H using 1
    ext n
    norm_num [Function.comp_def,Nat.cast_add] <;> ring_nf
  have hrecip : Tendsto (fun n : ℕ => 1/((n:ℝ)+3)) atTop (𝓝 0) := by
    have H := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜:=ℝ)).comp (tendsto_add_atTop_nat 2)
    convert H using 1
    ext n
    norm_num [Function.comp_def,Nat.cast_add] <;> ring_nf
  have herror : Tendsto (fun n : ℕ => 2/((n:ℝ)+3)*Real.log (D+c)) atTop (𝓝 0) := by
    have H := (hrecip.const_mul (2:ℝ)).mul_const (Real.log (D+c))
    simpa [div_eq_mul_inv,mul_assoc] using H
  have hup : Tendsto (fun n=>max (Real.log (transfiniteDiameter (circleSet c) (n+1)))
      (((n:ℝ)+1)/((n:ℝ)+3)*Real.log (transfiniteDiameter (circleSet c) n) +
        2/((n:ℝ)+3)*Real.log (D+c))) atTop (𝓝 (Real.log c)) := by
    simpa only [one_mul,add_zero,max_self] using hshift.max ((hratio.mul hlog).add herror)
  have hlo : ∀ᶠ n : ℕ in atTop,
      Real.log (transfiniteDiameter (circleSet c) (n+1)) ≤
      Real.log (transfiniteDiameter (circleOutlierSet c D) (n+1)) :=
    hposshift.mono (fun n hn=>(circleOutlier_log_lower c D hc (n+1) hn).2)
  have hhi : ∀ᶠ n : ℕ in atTop,
      Real.log (transfiniteDiameter (circleOutlierSet c D) (n+1)) ≤
        max (Real.log (transfiniteDiameter (circleSet c) (n+1)))
          (((n:ℝ)+1)/((n:ℝ)+3)*Real.log (transfiniteDiameter (circleSet c) n) +
            2/((n:ℝ)+3)*Real.log (D+c)) :=
    hposshift.mono (fun n hn=>circleOutlier_log_upper c D hc hD n hn)
  have hlim : Tendsto (fun n=>Real.log (transfiniteDiameter (circleOutlierSet c D) (n+1)))
      atTop (𝓝 (Real.log c)) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' hshift hup hlo hhi
  have he : ∀ᶠ n in atTop, Real.exp (Real.log (transfiniteDiameter (circleOutlierSet c D) (n+1))) =
      transfiniteDiameter (circleOutlierSet c D) (n+1) :=
    hposshift.mono (fun n hn=>Real.exp_log (circleOutlier_log_lower c D hc (n+1) hn).1)
  apply (tendsto_add_atTop_iff_nat 1).1
  have H := Real.continuous_exp.continuousAt.tendsto.comp hlim
  simpa only [Function.comp_def,Real.exp_log hc] using H.congr' he

#print axioms circleOutlier_transfinite
end GHRAOne
