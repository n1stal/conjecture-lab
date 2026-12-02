module
public import WallRelation

@[expose] public section
namespace DouaiStar
open DouaiRankTwo Finset
variable {I : Type*} [DecidableEq I] {k : Nat}

structure WallNeighbors (F : Fan I k) (w:Finset I) where
  left : I
  right : I
  left_out : left∉w
  right_out : right∉w
  distinct : left≠right
  left_present : insert left w∈F.maxCones
  right_present : insert right w∈F.maxCones

theorem WallNeighbors.exists_of_containing (F : Fan I k) (w:Finset I)
    (hcard:w.card=k+1) (hcont:∃ σ∈F.maxCones,w⊆σ) :
    Nonempty (WallNeighbors F w) := by
  obtain ⟨σ,hσ,hw⟩ := hcont
  obtain ⟨a,ha,hσeq⟩ := wall_one_extra F hσ hw hcard
  rw [hσeq] at hσ
  obtain ⟨c,hc,hne,hτ⟩ := other_wall_cone F w hcard a ha hσ
  exact ⟨⟨a,c,ha,hc,hne.symm,hσ,hτ⟩⟩

theorem WallNeighbors.same_pair {F : Fan I k} {w:Finset I}
    (N N' : WallNeighbors F w) :
    (N.left=N'.left ∧ N.right=N'.right) ∨
    (N.left=N'.right ∧ N.right=N'.left) := by
  by_cases he:N.left=N'.left
  · left
    refine ⟨he,?_⟩
    apply wall_other_unique F w N.left N.right N'.right N.left_out N.right_out N'.right_out
      N.distinct (by rw [he];exact N'.distinct) N.left_present N.right_present N'.right_present
  · right
    have hr : N.right=N'.left :=
      wall_other_unique F w N.left N.right N'.left N.left_out N.right_out N'.left_out
        N.distinct he N.left_present N.right_present N'.left_present
    refine ⟨?_,hr⟩
    apply wall_other_unique F w N.right N.left N'.right N.right_out N.left_out N'.right_out
      N.distinct.symm (by rw [hr];exact N'.distinct) N.right_present N.left_present N'.right_present

theorem WallNeighbors.relation_exists {F : Fan I k} {w:Finset I} (N : WallNeighbors F w) :
    ∃ cf:I→ℤ,∀ j:Coord k,F.ray N.left j+F.ray N.right j=∑ r∈w,cf r*F.ray r j :=
  actual_integral_wall_relation F w N.left N.right N.left_out N.right_out N.distinct
    N.left_present N.right_present

noncomputable def wallCoefficient (F : Fan I k) (w:Finset I) : I→ℤ := by
  classical
  exact if h:Nonempty (WallNeighbors F w) then
    Classical.choose (WallNeighbors.relation_exists (Classical.choice h)) else fun _=>0

theorem wallCoefficient_spec {F : Fan I k} {w:Finset I} (N:WallNeighbors F w) :
    ∀ j:Coord k,F.ray N.left j+F.ray N.right j=
      ∑ r∈w,wallCoefficient F w r*F.ray r j := by
  classical
  let h : Nonempty (WallNeighbors F w) := ⟨N⟩
  let M := Classical.choice h
  have hm : ∀ j:Coord k,F.ray M.left j+F.ray M.right j=
      ∑ r∈w,wallCoefficient F w r*F.ray r j := by
    intro j
    unfold wallCoefficient
    rw [dite_eq_left h]
    exact Classical.choose_spec M.relation_exists j
  intro j
  rcases M.same_pair N with ⟨h1,h2⟩|⟨h1,h2⟩
  · simpa [h1,h2] using hm j
  · simpa [h1,h2,add_comm] using hm j

/-- Coefficients on the wall are uniquely determined by its lattice
vectors; any two integral linear combinations giving the same
vector agree coefficient by coefficient. -/
theorem wall_coeff_unique {F : Fan I k} {w:Finset I}
    (N : WallNeighbors F w) (cf df:I→ℤ)
    (he : ∀ j:Coord k,(∑ r∈w,cf r*F.ray r j) =
      ∑ r∈w,df r*F.ray r j)
    (r:I) (hr:r∈w) : cf r=df r := by
  let c : I→ℝ := fun a=>if a=N.left then 0 else (cf a:ℝ)
  let d : I→ℝ := fun a=>if a=N.left then 0 else (df a:ℝ)
  have hcc : combo F.ray (insert N.left w) c=combo F.ray (insert N.left w) d := by
    ext j
    unfold combo
    rw [sum_insert N.left_out,sum_insert N.left_out]
    simp only [c,d,ite_true,zero_mul,zero_add]
    have hc : ∀ a∈w,(if a=N.left then (0:ℝ) else (cf a:ℝ))*(F.ray a j:ℝ)=(cf a:ℝ)*(F.ray a j:ℝ) := by
      intro a ha
      have hne:a≠N.left := fun hh=>N.left_out (hh ▸ ha)
      simp [hne]
    have hd : ∀ a∈w,(if a=N.left then (0:ℝ) else (df a:ℝ))*(F.ray a j:ℝ)=(df a:ℝ)*(F.ray a j:ℝ) := by
      intro a ha
      have hne:a≠N.left := fun hh=>N.left_out (hh ▸ ha)
      simp [hne]
    rw [sum_congr rfl hc,sum_congr rfl hd]
    exact_mod_cast he j
  have hh := congrArg (dotR (F.dual (insert N.left w) r)) hcc
  rw [F.coeff_combo N.left_present (mem_insert_of_mem hr),
    F.coeff_combo N.left_present (mem_insert_of_mem hr)] at hh
  have hne:r≠N.left := fun he=>N.left_out (he ▸ hr)
  unfold c d at hh
  simp [hne] at hh
  exact_mod_cast hh

/-- Actual canonical wall coefficients satisfy all original
codimension-two star wall relations, without an existence assumption. -/
theorem canonical_wall_relations (F : Fan I k) (rho : Finset I) :
    OriginalWallRelations F rho (fun b r=>wallCoefficient F (insert b rho) r) := by
  intro a b c ha hb hc hab hbc hac hσ hτ
  have h1 : insert a (insert b rho)=rho∪{a,b} := by
    ext x;simp
  have h2 : insert c (insert b rho)=rho∪{b,c} := by
    ext x;simp [or_left_comm]
  have hao : a∉insert b rho := by simp [hab,ha]
  have hco : c∉insert b rho := by simp [hbc.symm,hc]
  let N : WallNeighbors F (insert b rho) :=
    ⟨a,c,hao,hco,hac,h1.symm ▸ hσ,h2.symm ▸ hτ⟩
  exact wallCoefficient_spec N

/-- Unconditional star wall-sum identity for the canonical integral
coefficients of every complete finite smooth fan in dimension k+2. -/
theorem canonical_quotient_star_sum (F : Fan I k) (rho : Finset I)
    (hcard:rho.card=k) (hcont:∃ σ∈F.maxCones,rho⊆σ) :
    (∑ b∈originalStarRays F rho,wallCoefficient F (insert b rho) b) =
    3*((originalStarRays F rho).card:ℤ)-12 :=
  quotient_star_wall_sum F rho hcard hcont _ (canonical_wall_relations F rho)

#print axioms WallNeighbors.exists_of_containing
#print axioms wallCoefficient_spec
#print axioms wall_coeff_unique
#print axioms canonical_quotient_star_sum
end DouaiStar


