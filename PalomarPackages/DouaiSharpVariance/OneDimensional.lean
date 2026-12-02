module
public import ActualPolytope

@[expose] public section


namespace DouaiBarycentric
open DouaiStellar DouaiStar DouaiSharp MeasureTheory Set ENNReal Finset Matrix Classical Polynomial

abbrev OneL := LV (Fin 1)
abbrev OneR := RV (Fin 1)

theorem dotI_one (u x:OneL) : dotI u x=u 0*x 0 := by
  simp [dotI]

theorem scalar_one (u:OneL) (x:OneR) : scalar (castVec u) x=(u 0:ℝ)*x 0 := by
  simp [scalar,castVec]

/-- Every one-dimensional finite integral reflexive H/V polytope
has maximal normal +1 and minimal normal -1. -/
theorem one_dim_normals (P:ReflexiveHV (Fin 1)) :
    (∀ u∈P.normals,-1≤u 0∧u 0≤1) ∧
      (∃ u∈P.normals,u 0=1) ∧ (∃ u∈P.normals,u 0= -1) := by
  classical
  obtain ⟨a,ha,hmax⟩:=exists_max_image P.normals (fun u=>u 0) P.normals_nonempty
  obtain ⟨b,hb,hmin⟩:=exists_min_image P.normals (fun u=>u 0) P.normals_nonempty
  have ha_pos:0<a 0 := by
    let x:OneR:=fun _=>1
    have hx:x≠0 := by intro h;have hh:=congrFun h 0;norm_num [x] at hh
    obtain ⟨u,hu,h⟩:=P.positive_normal hx
    rw [scalar_one] at h
    have hpos:0<u 0:=by exact_mod_cast (show 0<(u 0:ℝ) from by simpa [x] using h)
    exact lt_of_lt_of_le hpos (hmax u hu)
  have hb_neg:b 0<0 := by
    let x:OneR:=fun _=>-1
    have hx:x≠0 := by intro h;have hh:=congrFun h 0;norm_num [x] at hh
    obtain ⟨u,hu,h⟩:=P.positive_normal hx
    rw [scalar_one] at h
    have hneg:u 0<0:=by
      have hh:(u 0:ℝ)<0:=by dsimp [x] at h;linarith
      exact_mod_cast hh
    exact lt_of_le_of_lt (hmin u hu) hneg
  have haone:a 0=1 := by
    let y:OneR:=fun _=>(a 0:ℝ)⁻¹
    have hpos:0<(a 0:ℝ):=by exact_mod_cast ha_pos
    have hy:∀ u∈P.normals,scalar (castVec u) y≤1 := by
      intro u hu
      rw [scalar_one]
      change (u 0:ℝ)*(a 0:ℝ)⁻¹≤1
      rw [←div_eq_mul_inv]
      exact (div_le_iff₀ hpos).mpr (by simpa using (show (u 0:ℝ)≤(a 0:ℝ) from by exact_mod_cast hmax u hu))
    have he:scalar (castVec a) y=1:=by rw [scalar_one];exact mul_inv_cancel₀ hpos.ne'
    obtain ⟨c,hc,hsum⟩:=P.hv y hy
    have hp:∃ v∈P.vertices,0<c v := by
      by_contra! hn
      have he:∑ v∈P.vertices,c v=0:=sum_eq_zero (fun v hv=>le_antisymm (hn v hv) (hc.1 v hv))
      linarith
    obtain ⟨v,hv,hcv⟩:=hp
    have hface:=P.equality_support ha hc (hsum.trans he.symm) v hv hcv
    have hf:scalar (castVec a) (castVec v)=1:=(mem_facet.mp hface).2
    rw [←cast_dotI,dotI_one] at hf
    have hi:a 0*v 0=1:=by exact_mod_cast hf
    rcases Int.mul_eq_one_iff_eq_one_or_neg_one.mp hi with h|h
    · exact h.1
    · omega
  have hbone:b 0= -1 := by
    let y:OneR:=fun _=>(b 0:ℝ)⁻¹
    have hneg:(b 0:ℝ)<0:=by exact_mod_cast hb_neg
    have hy:∀ u∈P.normals,scalar (castVec u) y≤1 := by
      intro u hu
      rw [scalar_one]
      change (u 0:ℝ)*(b 0:ℝ)⁻¹≤1
      rw [←div_eq_mul_inv]
      exact (div_le_iff_of_neg hneg).mpr (by simpa using (show (b 0:ℝ)≤(u 0:ℝ) from by exact_mod_cast hmin u hu))
    have he:scalar (castVec b) y=1:=by rw [scalar_one];exact mul_inv_cancel₀ hneg.ne
    obtain ⟨c,hc,hsum⟩:=P.hv y hy
    have hp:∃ v∈P.vertices,0<c v := by
      by_contra! hn
      have he:∑ v∈P.vertices,c v=0:=sum_eq_zero (fun v hv=>le_antisymm (hn v hv) (hc.1 v hv))
      linarith
    obtain ⟨v,hv,hcv⟩:=hp
    have hface:=P.equality_support hb hc (hsum.trans he.symm) v hv hcv
    have hf:scalar (castVec b) (castVec v)=1:=(mem_facet.mp hface).2
    rw [←cast_dotI,dotI_one] at hf
    have hi:b 0*v 0=1:=by exact_mod_cast hf
    rcases Int.mul_eq_one_iff_eq_one_or_neg_one.mp hi with h|h
    · omega
    · exact h.1
  refine ⟨?_,⟨a,ha,haone⟩,⟨b,hb,hbone⟩⟩
  intro u hu
  have h1:=hmax u hu
  have h2:=hmin u hu
  rw [haone] at h1
  rw [hbone] at h2
  exact ⟨h2,h1⟩

theorem one_dim_height (P:ReflexiveHV (Fin 1)) (x:OneL) :
    P.heightZ x=|x 0| := by
  obtain ⟨hbound,⟨a,ha,haone⟩,⟨b,hb,hbone⟩⟩:=one_dim_normals P
  apply le_antisymm
  · apply (P.heightZ_le x).mpr
    intro u hu
    rw [dotI_one]
    have hh:=hbound u hu
    by_cases h:0≤x 0
    · rw [abs_of_nonneg h]
      simpa using mul_le_mul_of_nonneg_right hh.2 h
    · rw [abs_of_neg (lt_of_not_ge h)]
      have hmul:=mul_le_mul_of_nonpos_right hh.1 (le_of_not_ge h)
      simpa using hmul
  · have h1:=P.dot_le_height x ha
    rw [dotI_one,haone,one_mul] at h1
    have h2:=P.dot_le_height x hb
    rw [dotI_one,hbone,neg_one_mul] at h2
    exact abs_le.mpr ⟨by linarith,h1⟩

#print axioms one_dim_normals
#print axioms one_dim_height
end DouaiBarycentric

