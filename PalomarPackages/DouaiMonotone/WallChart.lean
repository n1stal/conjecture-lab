module
public import WeightedVolume

@[expose] public section


namespace DouaiBarycentric
open DouaiStellar DouaiStar DouaiSharp MeasureTheory Set ENNReal Finset Matrix Classical
variable {k:Nat}

/-- Exact shared integral and real affine-coordinate chart for a ridge.
First and second coordinates are the actual support height and primitive
normal difference; the final factor is the full saturated tangent lattice. -/
structure RidgeChart (u z:L k) where
  integral : L k ≃ₗ[ℤ] ℤ×(ℤ×(Fin k→ℤ))
  real : RV (Dim k) ≃ₗ[ℝ] ℝ×(ℝ×(Fin k→ℝ))
  compat : ∀ x:L k,real (castVec x)=
    (((integral x).1:ℝ),((integral x).2.1:ℝ),fun i=>((integral x).2.2 i:ℝ))
  first : ∀ x:L k,(integral x).1=dotI u x
  second : ∀ x:L k,dotI z x=(integral x).1-(dualLength u z:ℤ)*(integral x).2.1
  first_real : ∀ x:RV (Dim k),(real x).1=scalar (castVec u) x
  second_real : ∀ x:RV (Dim k),scalar (castVec z) x=(real x).1-(dualLength u z:ℝ)*(real x).2.1

noncomputable def wallIndex (w:Finset (L k)) (hw:w.card=k+1) : Fin (k+1)≃↥w :=
  Fintype.equivOfCardEq (by simp [hw])

noncomputable def wallLin (w:Finset (L k)) (hw:w.card=k+1) : (Fin (k+1)→ℤ)→ₗ[ℤ] L k where
  toFun c:=∑ j:Fin (k+1),c j • (wallIndex w hw j).val
  map_add' c d:=by simp [add_smul,sum_add_distrib]
  map_smul' a c:=by simp only [Pi.smul_apply,smul_eq_mul,smul_sum,mul_smul,RingHom.id_apply]

/-- Integer wall expansion is determined exactly by the adjacent
unimodular dual coordinate basis. -/
theorem wallLin_eq (w:Finset (L k)) (hw:w.card=k+1)
    (c:L k→ℤ) :
    wallLin w hw (fun j=>c (wallIndex w hw j).val)=
      ∑ r∈w,c r • r := by
  change (∑ j:Fin (k+1),c (wallIndex w hw j).val • (wallIndex w hw j).val)=_
  rw [←sum_attach w (fun r=>c r • r)]
  exact (wallIndex w hw).sum_comp (fun r=>c r.val • r.val)

theorem wallLin_coord (F:Fan (L k) k) (hray:∀ r,F.ray r=r)
    {w:Finset (L k)} (N:WallNeighbors F w) (hw:w.card=k+1)
    (c:Fin (k+1)→ℤ) (j:Fin (k+1)) :
    dotZ (F.dual (insert N.left w) (wallIndex w hw j).val) (wallLin w hw c)=c j := by
  unfold wallLin
  change dotZ _ (∑ a:Fin (k+1),c a • (wallIndex w hw a).val)=_
  unfold dotZ
  simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,mul_sum]
  rw [sum_comm]
  have hh:∀ a:Fin (k+1),∑ i:Dim k,
      F.dual (insert N.left w) (wallIndex w hw j).val i*(c a*(wallIndex w hw a).val i)
      =c a*(if a=j then 1 else 0) := by
    intro a
    have he:=F.dual_pair (insert N.left w) N.left_present
      (wallIndex w hw j).val (mem_insert_of_mem (wallIndex w hw j).property)
      (wallIndex w hw a).val (mem_insert_of_mem (wallIndex w hw a).property)
    rw [hray] at he
    unfold dotZ at he
    have hEq:(if (wallIndex w hw j).val=(wallIndex w hw a).val then (1:ℤ) else 0)
      =(if a=j then 1 else 0) := by
      by_cases h:a=j
      · subst a;simp
      · have hn:(wallIndex w hw j).val≠(wallIndex w hw a).val :=
          fun h' => h ((wallIndex w hw).injective (Subtype.ext h')).symm
        simp [h,hn]
    rw [hEq] at he
    calc
      _=c a*∑ i:Dim k,F.dual (insert N.left w) (wallIndex w hw j).val i*(wallIndex w hw a).val i := by
        rw [mul_sum]
        exact sum_congr rfl (fun i _=>by ring)
      _=_:=by rw [he]
  simp_rw [hh]
  simp [mul_ite]

theorem wallLin_dual_zero (F:Fan (L k) k) (hray:∀ r,F.ray r=r)
    {w:Finset (L k)} (N:WallNeighbors F w) (hw:w.card=k+1)
    (c:Fin (k+1)→ℤ) :
    dotZ (F.dual (insert N.left w) N.left) (wallLin w hw c)=0 := by
  unfold wallLin
  change dotZ _ (∑ a:Fin (k+1),c a • (wallIndex w hw a).val)=_
  unfold dotZ
  simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,mul_sum]
  rw [sum_comm]
  apply sum_eq_zero
  intro a _
  have he:=F.dual_pair (insert N.left w) N.left_present
    N.left (mem_insert_self _ _) (wallIndex w hw a).val (mem_insert_of_mem (wallIndex w hw a).property)
  rw [hray] at he
  have hne:N.left≠(wallIndex w hw a).val:=fun h=>N.left_out (h.symm ▸ (wallIndex w hw a).property)
  rw [ite_eq_right hne] at he
  unfold dotZ at he
  calc
    _=c a*∑ i:Dim k,F.dual (insert N.left w) N.left i*(wallIndex w hw a).val i := by
      rw [mul_sum]
      exact sum_congr rfl (fun i _=>by ring)
    _=0:=by rw [he,mul_zero]

theorem wallLin_reconstruct (F:Fan (L k) k) (hray:∀ r,F.ray r=r)
    {w:Finset (L k)} (N:WallNeighbors F w) (hw:w.card=k+1)
    (x:L k) (hx:dotZ (F.dual (insert N.left w) N.left) x=0) :
    wallLin w hw (fun j=>dotZ (F.dual (insert N.left w) (wallIndex w hw j).val) x)=x := by
  rw [wallLin_eq w hw (fun r=>dotZ (F.dual (insert N.left w) r) x)]
  ext i
  have hh:=reconstructZ F (insert N.left w) N.left_present x i
  simp_rw [hray] at hh
  rw [sum_insert N.left_out,hx,zero_mul,zero_add] at hh
  rw [Finset.sum_apply]
  exact hh

#print axioms wallLin_coord
#print axioms wallLin_dual_zero
#print axioms wallLin_reconstruct
end DouaiBarycentric


