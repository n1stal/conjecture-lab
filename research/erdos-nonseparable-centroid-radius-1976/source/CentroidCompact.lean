module
public import CentroidCompactBounds

@[expose] public section
noncomputable section
namespace Erdos1976Centroid
open Finset
open scoped BigOperators Classical
set_option maxHeartbeats 600000

/-- Feasible configurations are closed: parametrizing the entire
variable interval by s in [0,1] gives a fixed family of continuous
inequalities. -/
theorem feasible_config_closed (n:ℕ) :
    IsClosed {z:((Fin n→ℝ) × ℝ × ℝ) | Feasible n z.1 z.2.1 z.2.2} := by
  let A : Set (((Fin n→ℝ) × ℝ × ℝ)) := {z|∑i,z.1 i=0}
  let B : Set (((Fin n→ℝ) × ℝ × ℝ)) := {z|z.2.1≤z.2.2}
  let C (i:Fin n) : Set (((Fin n→ℝ) × ℝ × ℝ)) :=
    {z|z.2.1≤z.1 i}∩{z|z.1 i≤z.2.2}
  let D (s: Set.Icc (0:ℝ) 1) : Set (((Fin n→ℝ) × ℝ × ℝ)) :=
    {z|distProd z.1 (z.2.1+(s:ℝ)*(z.2.2-z.2.1))≤1}
  have he : {z:((Fin n→ℝ) × ℝ × ℝ) | Feasible n z.1 z.2.1 z.2.2} =
      A∩(B∩((⋂i,C i)∩(⋂s,D s))) := by
    ext z
    change Feasible n z.1 z.2.1 z.2.2 ↔
      z∈A∩(B∩((⋂i,C i)∩(⋂s,D s)))
    simp only [Set.mem_inter_iff,Set.mem_iInter]
    change Feasible n z.1 z.2.1 z.2.2 ↔
      (∑i,z.1 i=0) ∧ z.2.1≤z.2.2 ∧
        (∀i,z.2.1≤z.1 i ∧ z.1 i≤z.2.2) ∧
        (∀s:Set.Icc (0:ℝ) 1,distProd z.1 (z.2.1+(s:ℝ)*(z.2.2-z.2.1))≤1)
    constructor
    · intro h
      refine ⟨h.mean_zero,h.ordered,h.roots,?_⟩
      intro s
      have hs:0≤(s:ℝ)∧(s:ℝ)≤1:=s.property
      apply h.bound
      constructor
      · have hh:=mul_nonneg hs.1 (sub_nonneg.mpr h.ordered)
        linarith
      · have hh:=mul_le_mul_of_nonneg_right hs.2 (sub_nonneg.mpr h.ordered)
        linarith
    · rintro ⟨hA,hB,hC,hD⟩
      refine ⟨hA,hB,hC,?_⟩
      intro t ht
      by_cases hz:z.2.1=z.2.2
      · have ht0:t=z.2.1:=by linarith [ht.1,ht.2]
        subst t
        have h0:=hD ⟨0,by norm_num⟩
        simpa using h0
      · have hpos:0<z.2.2-z.2.1:=sub_pos.mpr (lt_of_le_of_ne hB hz)
        let u:ℝ:=(t-z.2.1)/(z.2.2-z.2.1)
        have hu:u∈Set.Icc (0:ℝ) 1:=by
          constructor
          · exact div_nonneg (sub_nonneg.mpr ht.1) hpos.le
          · dsimp [u]
            apply (div_le_iff₀ hpos).mpr
            linarith [ht.2]
        have hd:=hD ⟨u,hu⟩
        have he:z.2.1+u*(z.2.2-z.2.1)=t:=by
          dsimp[u]
          field_simp [hpos.ne']
          ring
        change distProd z.1 (z.2.1+u*(z.2.2-z.2.1))≤1 at hd
        rw [he] at hd
        exact hd
  rw [he]
  apply IsClosed.inter
  · dsimp [A]
    apply isClosed_eq
    · apply continuous_finsetSum
      intro i _
      fun_prop
    · exact continuous_const
  apply IsClosed.inter
  · dsimp [B]
    exact isClosed_le (by fun_prop) (by fun_prop)
  apply IsClosed.inter
  · apply isClosed_iInter
    intro i
    dsimp [C]
    exact (isClosed_le (by fun_prop) (by fun_prop)).inter (isClosed_le (by fun_prop) (by fun_prop))
  · apply isClosed_iInter
    intro s
    dsimp [D]
    apply isClosed_le
    · unfold distProd
      apply continuous_finsetProd
      intro i _
      fun_prop
    · exact continuous_const

/-- The actual feasible interval with the greatest right endpoint exists. -/
theorem exists_max_config {n:ℕ} (hn:0<n) :
    ∃x:Fin n→ℝ,∃a b:ℝ,Feasible n x a b ∧
      ∀y:Fin n→ℝ,∀c d:ℝ,Feasible n y c d→d≤b := by
  let C:Set (((Fin n→ℝ) × ℝ × ℝ)):={z|Feasible n z.1 z.2.1 z.2.2}
  let J:Set ℝ:=Set.Icc (-2*(n:ℝ)) (2*(n:ℝ))
  let K:Set (((Fin n→ℝ) × ℝ × ℝ)):=(Set.univ.pi (fun _ : Fin n=>J))×ˢ(J×ˢJ)
  have hK:IsCompact K := by
    have hJ:IsCompact J:=isCompact_Icc
    exact (isCompact_univ_pi (fun _ : Fin n=>hJ)).prod (hJ.prod hJ)
  have hCK:C⊆K := by
    intro z hz
    have hh:=feasible_box_bound hn hz
    refine ⟨?_,hh.1,hh.2.1⟩
    intro i _
    exact hh.2.2 i
  have hC:IsCompact C:=hK.of_isClosed_subset (feasible_config_closed n) hCK
  have hne:C.Nonempty := by
    refine ⟨⟨fun _=>0,0,0⟩,?_⟩
    change Feasible n (fun _=>0) 0 0
    refine ⟨by simp,le_rfl,(fun _=>⟨le_rfl,le_rfl⟩),?_⟩
    intro t ht
    have he:t=0:=by linarith [ht.1,ht.2]
    rw [he]
    simp [distProd,hn.ne']
  obtain ⟨z,hz,hmax⟩:=hC.exists_isMaxOn hne
    (f:=fun z:((Fin n→ℝ) × ℝ × ℝ)=>z.2.2) (by fun_prop)
  refine ⟨z.1,z.2.1,z.2.2,hz,?_⟩
  intro y c d hy
  exact (isMaxOn_iff.mp hmax) ⟨y,c,d⟩ hy

#print axioms feasible_config_closed
#print axioms exists_max_config
end Erdos1976Centroid
