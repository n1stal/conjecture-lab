module
public import WallFiber
public import DouaiFanAlgebra

@[expose] public section


namespace DouaiBarycentric
open DouaiStellar DouaiStar DouaiSharp MeasureTheory Set ENNReal Finset Matrix Classical Polynomial
variable {k:Nat}

noncomputable def heightSafe (P:ReflexiveHV (Dim k)) (r:L k) : ℕ :=
  max 1 (P.height r)

theorem heightSafe_pos (P:ReflexiveHV (Dim k)) (r:L k) : heightSafe P r≠0 := by
  unfold heightSafe
  omega

theorem heightSafe_on_ray (P:ReflexiveHV (Dim k)) (F:Fan (L k) k)
    (hray:∀ r,F.ray r=r) {s:Finset (L k)} (hs:s∈F.maxCones)
    {r:L k} (hr:r∈s) : heightSafe P r=P.height r := by
  have hp:=heightZ_mem_pos P F hray hs hr
  rw [←P.int_height] at hp
  have hh:0<P.height r:=by exact_mod_cast hp
  unfold heightSafe
  exact max_eq_right hh

noncomputable def wallOuterHeight (P:ReflexiveHV (Dim k)) (F:Fan (L k) k)
    (t:↥(walls F)) : ℚ :=
  (heightSafe P (wallNeighbor F t).left:ℚ)+(heightSafe P (wallNeighbor F t).right:ℚ)

noncomputable def starSize (F:Fan (L k) k) (r:↥(ridges F)) : ℚ :=
  ((originalStarRays F r.val).card:ℚ)

noncomputable def actualFanJet (P:ReflexiveHV (Dim k)) (F:Fan (L k) k) : ℚ[X] :=
  Douai.fanJet (fun s:↥F.maxCones=>s.val) (fun t:↥(walls F)=>t.val)
    (fun r:↥(ridges F)=>r.val) (heightSafe P)

noncomputable def actualFanV (P:ReflexiveHV (Dim k)) (F:Fan (L k) k) : ℚ :=
  ∑ s:↥F.maxCones,Douai.coneWeight s.val (heightSafe P)

noncomputable def actualFanG (P:ReflexiveHV (Dim k)) (F:Fan (L k) k) : ℚ :=
  ∑ t:↥(walls F),(wallOuterHeight P F t-
    ∑ i∈t.val,(wallCoefficient F t.val i:ℚ)*(heightSafe P i:ℚ))*
    Douai.coneWeight t.val (heightSafe P)

/-- Exact first three coefficients of the actual smooth fan jet.
All deletion fibers and rank-two correction identities come from
the original geometric fan. -/
theorem actualFanJet_coeffs (P:ReflexiveHV (Dim k)) (F:Fan (L k) k) :
    (actualFanJet P F).coeff 0=actualFanV P F ∧
    (actualFanJet P F).coeff 1=-(k+2:ℚ)*actualFanV P F/2 ∧
    (actualFanJet P F).coeff 2=(3*(k+2:ℚ)^2-5*(k+2:ℚ))*actualFanV P F/24+actualFanG P F/12 := by
  have h:=Douai.finite_fan_jet (k+2)
    (fun s:↥F.maxCones=>s.val) (fun t:↥(walls F)=>t.val) (fun r:↥(ridges F)=>r.val)
    (delTop F) (delWall F) (heightSafe P) (wallOuterHeight P F) (starSize F)
    (fun t i=>(wallCoefficient F t.val i:ℚ))
    (heightSafe_pos P)
    (fun s=>F.card _ s.property)
    (fun t=>by rw [((mem_walls F t.val).mp t.property).1])
    (fun s i hi=>delTop_spec F s hi)
    (fun t i hi=>delWall_spec F t hi)
    (fun t=>by rw [top_fiber_sum F t (fun _=>(1:ℚ))];norm_num)
    (fun t=>top_fiber_sum F t (fun i=>(heightSafe P i:ℚ)))
    (wall_fiber_count F)
    (wall_fiber_coeff F)
  dsimp [actualFanJet,actualFanV,actualFanG]
  simpa only [Nat.cast_add,Nat.cast_ofNat,Finset.univ_eq_attach] using h

#print axioms actualFanJet_coeffs
end DouaiBarycentric


