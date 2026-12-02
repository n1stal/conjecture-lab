module
public import Angle

@[expose] public section
namespace DouaiRankTwo

def phaseOf (u : Ray) (hu : u≠(0,0)) : Phase := by
  by_cases h0 : 0<u.1 ∧ 0≤u.2
  · exact ⟨0,u.1,u.2,h0.1,h0.2⟩
  by_cases h1 : u.1≤0 ∧ 0<u.2
  · exact ⟨1,u.2,-u.1,h1.2,by omega⟩
  by_cases h2 : u.1<0 ∧ u.2≤0
  · exact ⟨2,-u.1,-u.2,by omega,by omega⟩
  have hn : ¬(u.1=0 ∧ u.2=0) := fun h=>hu (Prod.ext h.1 h.2)
  have hh : 0≤u.1 ∧ u.2<0 := by omega
  exact ⟨3,-u.2,u.1,by omega,hh.1⟩

theorem phaseOf_ray (u : Ray) (hu : u≠(0,0)) :
    (phaseOf u hu).ray=u := by
  unfold phaseOf
  split <;> try split <;> try split
  all_goals apply Prod.ext <;> norm_num [Phase.ray,rotateQ]

noncomputable def angleKey (u : Ray) : ℝ :=
  if h:u=(0,0) then 0 else (phaseOf u h).key

theorem primitive_ne_zero {u : Ray} (hu : Primitive u) : u≠(0,0) := by
  obtain ⟨v,hv⟩ := hu
  intro h
  simp [h,det] at hv

theorem angle_bounds {u : Ray} (hu : u≠(0,0)) :
    0≤angleKey u ∧ angleKey u<4 := by
  rw [angleKey,dite_eq_right hu]
  exact (phaseOf u hu).key_bounds

theorem angle_det {u v : Ray} (hu : u≠(0,0)) (hv : v≠(0,0)) :
    0<det u v ↔ Arc (angleKey u) (angleKey v) := by
  rw [angleKey,dite_eq_right hu,angleKey,dite_eq_right hv,← phase_det_sign,phaseOf_ray,phaseOf_ray]

private theorem phase_key_q_eq {p r : Phase} (hk : p.key=r.key) : p.q=r.q := by
  have hp := p.frac_bounds
  have hr := r.frac_bounds
  unfold Phase.key at hk
  apply Fin.ext
  by_contra he
  rcases lt_or_gt_of_ne he with h|h
  · have h' : (p.q.val:ℝ)+1≤r.q.val := by exact_mod_cast (show p.q.val+1≤r.q.val by omega)
    linarith
  · have h' : (r.q.val:ℝ)+1≤p.q.val := by exact_mod_cast (show r.q.val+1≤p.q.val by omega)
    linarith

private theorem phase_positive_multiple {p r : Phase} (hq : p.q=r.q)
    (h : det p.ray r.ray=0) (hp : Primitive p.ray) (hr : Primitive r.ray) : p.ray=r.ray := by
  obtain ⟨z,hz⟩ := hp
  have hcoord := basis_coordinates hz r.ray
  rw [h] at hcoord
  have he : scaleRay (det r.ray z) p.ray=r.ray := by
    simpa [scaleRay,addRay] using hcoord
  obtain ⟨w,hw⟩ := hr
  have hh : det r.ray z * det p.ray w=1 := by rw [← det_scale_left,he,hw]
  rcases Int.mul_eq_one_iff_eq_one_or_neg_one.mp hh with hk|hk
  · rw [hk.1] at he
    simpa [scaleRay] using he
  · rw [hk.1] at he
    rcases p with ⟨i,a,b,ha,hb⟩
    rcases r with ⟨j,c,d,hc,hd⟩
    change i=j at hq
    subst j
    fin_cases i <;>
      have h1 := congrArg Prod.fst he <;> have h2 := congrArg Prod.snd he <;>
      norm_num [scaleRay,Phase.ray,rotateQ] at h1 h2 <;> omega

theorem angleKey_injective {u v : Ray} (hu : Primitive u) (hv : Primitive v)
    (h : angleKey u=angleKey v) : u=v := by
  have hu0 := primitive_ne_zero hu
  have hv0 := primitive_ne_zero hv
  let p := phaseOf u hu0
  let r := phaseOf v hv0
  have hpk : p.key=r.key := by simpa [angleKey,hu0,hv0,p,r] using h
  have hn : ¬0<det u v := by
    rw [angle_det hu0 hv0,h]
    simp [Arc]
  have hn' : ¬0<det v u := by
    rw [angle_det hv0 hu0,← h]
    simp [Arc]
  have hd : det u v=0 := by
    rw [det_antisymm v u] at hn'
    omega
  have hpr : p.ray=u := phaseOf_ray u hu0
  have hrr : r.ray=v := phaseOf_ray v hv0
  exact (hpr.symm.trans (phase_positive_multiple (phase_key_q_eq hpk) (by rw [hpr,hrr,hd])
      (by rw [hpr];exact hu) (by rw [hrr];exact hv))).trans hrr

/-- Unwrapped forward key gap. 4 rather than 0 at coincidence ensures
an actual sector always has strictly positive width. -/
noncomputable def gap (s t : ℝ) : ℝ := if s<t then t-s else t+4-s

theorem arc_iff_gap {s t : ℝ} (_hs0 : 0≤s) (hs4 : s<4) (ht0 : 0≤t) (_ht4 : t<4) :
    Arc s t ↔ 0<gap s t ∧ gap s t<2 := by
  unfold Arc gap
  by_cases h : s<t
  · rw [ite_eq_left h]
    constructor
    · rintro (⟨h1,h2⟩|h2) <;> constructor <;> linarith
    · rintro ⟨h1,h2⟩; left; constructor <;> linarith
  · rw [ite_eq_right h]
    constructor
    · rintro (⟨h1,h2⟩|h2) <;> constructor <;> linarith
    · rintro ⟨h1,h2⟩; right; linarith

#print axioms angleKey_injective
#print axioms angle_det
end DouaiRankTwo


