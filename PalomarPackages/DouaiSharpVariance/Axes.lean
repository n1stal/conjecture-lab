module
public import OrderedRefine
public import Mathlib.Tactic.IntervalCases

@[expose] public section
namespace DouaiRankTwo

def axisRay (k : Nat) : Ray :=
  match k%4 with
  | 0 => (1,0)
  | 1 => (0,1)
  | 2 => (-1,0)
  | _ => (0,-1)

theorem axis_key_0 : angleKey (1,0)=0 := by
  norm_num [angleKey,phaseOf,Phase.key,Phase.frac]
theorem axis_key_1 : angleKey (0,1)=1 := by
  norm_num [angleKey,phaseOf,Phase.key,Phase.frac]
theorem axis_key_2 : angleKey (-1,0)=2 := by
  norm_num [angleKey,phaseOf,Phase.key,Phase.frac]
theorem axis_key_3 : angleKey (0,-1)=3 := by
  norm_num [angleKey,phaseOf,Phase.key,Phase.frac]

theorem axis_key (k : Nat) : angleKey (axisRay k) = (k%4:Nat) := by
  have hk := Nat.mod_lt k (by decide : 0<4)
  generalize hm : k%4=n at *
  interval_cases n <;> simp [axisRay,hm,axis_key_0,axis_key_1,axis_key_2,axis_key_3]

theorem axis_period (k : Nat) : axisRay (k+4)=axisRay k := by
  simp [axisRay]

theorem axis_det (k : Nat) : det (axisRay k) (axisRay (k+1))=1 := by
  have hk := Nat.mod_lt k (by decide : 0<4)
  rw [axisRay,axisRay,Nat.add_mod]
  generalize hm : k%4=n at *
  interval_cases n <;> norm_num [det]

theorem axis_primitive (k : Nat) : Primitive (axisRay k) :=
  ⟨axisRay (k+1),axis_det k⟩

noncomputable def axisAt (k : Nat) (hk : k<8) : LiftedRay :=
  ⟨axisRay k,k,axis_primitive k,by
    rw [IsLift,axis_key]
    by_cases h:k<4
    · left; rw [Nat.mod_eq_of_lt h]
    · right
      have he : k=(k%4)+4 := by omega
      exact_mod_cast he⟩

theorem axisAt_theta (k : Nat) (hk : k<8) : (axisAt k hk).theta=k := rfl
theorem axisAt_ray (k : Nat) (hk : k<8) : (axisAt k hk).ray=axisRay k := rfl

theorem axis_path (k : Nat) (hk : k+1<8) :
    OrderedPath (axisAt k (by omega)) [] (axisAt (k+1) hk) := by
  refine OrderedPath.nil _ _ (axis_det k) ?_
  simp [axisAt_theta]

theorem theta_eq_key {u : LiftedRay} (h : u.theta<4) : u.theta=angleKey u.ray := by
  have he := angle_bounds (primitive_ne_zero u.primitive)
  rcases u.isLift with hh|hh
  · exact hh
  · linarith

noncomputable def shift4 (u : LiftedRay) : LiftedRay :=
  if h:u.theta<4 then ⟨u.ray,u.theta+4,u.primitive,Or.inr (by rw [theta_eq_key h])⟩ else u

theorem shift4_theta {u : LiftedRay} (h : u.theta<4) :
    (shift4 u).theta=u.theta+4 := by rw [shift4,dite_eq_left h]

theorem shift4_ray (u : LiftedRay) : (shift4 u).ray=u.ray := by unfold shift4; split <;> rfl

theorem OrderedPath.shift4 {u v : LiftedRay} {xs : List LiftedRay}
    (h : OrderedPath u xs v) (hv : v.theta<4) :
    OrderedPath (DouaiRankTwo.shift4 u) (xs.map DouaiRankTwo.shift4) (DouaiRankTwo.shift4 v) := by
  induction h with
  | nil u v hd ht =>
    refine OrderedPath.nil _ _ (by simpa [shift4_ray] using hd) ?_
    rw [shift4_theta (by linarith),shift4_theta hv]
    linarith
  | cons u w v ws hd ht hp ih =>
    refine OrderedPath.cons _ _ _ _ (by simpa [shift4_ray] using hd) ?_ (ih hv)
    have hh := hp.end_order
    rw [shift4_theta (by linarith),shift4_theta (by linarith)]
    linarith

theorem shift_axis (q : Nat) (hq : q<4) :
    shift4 (axisAt q (by omega))=axisAt (q+4) (by omega) := by
  apply LiftedRay.eq_of_theta
  rw [shift4_theta (by rw [axisAt_theta];exact_mod_cast hq),axisAt_theta,axisAt_theta]
  push_cast
  rfl

theorem square_rotation (q : Nat) (hq : q<4) :
    RefinementClass squareFan [axisRay q,axisRay (q+1),axisRay (q+2),axisRay (q+3)] := by
  interval_cases q
  · exact RefinementClass.refl _
  · exact RefinementClass.rotate east [north,(-1,0),(0,-1)]
  · exact RefinementClass.rotate_prefix [east,north] [(-1,0),(0,-1)]
  · exact RefinementClass.rotate_prefix [east,north,(-1,0)] [(0,-1)]

theorem square_cycle_path (q : Nat) (hq : q<4) :
    OrderedPath (axisAt q (by omega))
      [axisAt (q+1) (by omega),axisAt (q+2) (by omega),axisAt (q+3) (by omega)]
      (axisAt (q+4) (by omega)) := by
  exact (axis_path q (by omega)).join ((axis_path (q+1) (by omega)).join
    ((axis_path (q+2) (by omega)).join (axis_path (q+3) (by omega))))

#print axioms axis_key
#print axioms square_cycle_path
end DouaiRankTwo


