module
public import FamilyCounts
public import FamilyScalar
public import MeasureArborization
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.NormNum
@[expose] public section
namespace FractionalForest
open Finset BigOperators SimpleGraph

variable {b d:ℕ}

def treeWeight (b d:ℕ)(v:TreeVertex b d):ℕ := levelWeight b d v.1.1

theorem tree_weight_decomp (S:Finset (TreeVertex b d)):
    ∑v∈S,treeWeight b d v = ∑j,levelWeight b d j*levelSelected S j := by
  have hEq : ∑v∈S,treeWeight b d v = ∑v:TreeVertex b d,if v∈S then treeWeight b d v else 0 := by simp
  rw [hEq,Fintype.sum_prod_type,Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro j _
  rw [levelSelected,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [Fintype.sum_bool]
  change (if node j i true∈S then levelWeight b d j else 0)+
    (if node j i false∈S then levelWeight b d j else 0)=
    levelWeight b d j*(present S j i false+present S j i true)
  by_cases h0:node j i false∈S <;> by_cases h1:node j i true∈S <;>
    simp [present,h0,h1,Nat.mul_succ]

theorem tree_weight_total (b d:ℕ): ∑v:TreeVertex b d,treeWeight b d v=2*(d+1)*b^d := by
  rw [tree_weight_decomp]
  have hSel:∀j:Fin (d+1),levelSelected (univ:Finset (TreeVertex b d)) j=2*b^j.val := by
    intro j
    simp [levelSelected,present,Nat.mul_comm]
  calc
    _ = ∑ _j:Fin (d+1),2*b^d := by
      apply Finset.sum_congr rfl
      intro j _
      rw [hSel]
      calc
        levelWeight b d j*(2*b^j.val)=2*(levelWeight b d j*b^j.val) := by ac_rfl
        _=2*b^d := by rw [weight_level_card]
    _ = _ := by simp [Nat.mul_comm,Nat.mul_left_comm]

theorem tree_induced_weight_le (hb:0<b)(hd:d≤b)(S:Finset (TreeVertex b d))
    (hs:((treeGraph b d).induce (S:Set (TreeVertex b d))).IsAcyclic):
    ∑v∈S,treeWeight b d v≤(d+3)*b^d := by
  rw [tree_weight_decomp]
  exact family_scalar_bound b d hb hd (levelSelected S) (levelNone S) (levelBoth S)
    (level_identity S) (level_both_le S) (level_none_lower hb S hs)

theorem tree_source_lower (hb:0<b)(hd:d≤b):
    2*((d:ℝ)+1)/((d:ℝ)+3) ≤ sourceFractionalVertexArboricity (treeGraph b d) := by
  have hpos : (0:ℝ)<(((d+3)*b^d:ℕ):ℝ) := by
    exact_mod_cast Nat.mul_pos (by omega) (Nat.pow_pos hb)
  have h:=source_fractional_lower_bound (treeGraph b d) (treeWeight b d)
    (((d+3)*b^d:ℕ):ℝ) hpos (by
      intro S hS
      unfold ForestWeight
      exact_mod_cast tree_induced_weight_le hb hd S hS)
  have htot : (∑v:TreeVertex b d,(treeWeight b d v:ℝ))=(((2*(d+1)*b^d):ℕ):ℝ) := by
    exact_mod_cast tree_weight_total b d
  rw [htot] at h
  push_cast at h
  have hb' : (0:ℝ)<(b:ℝ)^d := by exact_mod_cast Nat.pow_pos hb
  have hfrac : (2*((d:ℝ)+1)*(b:ℝ)^d)/(((d:ℝ)+3)*(b:ℝ)^d)=
      2*((d:ℝ)+1)/((d:ℝ)+3) := by
    field_simp [hb'.ne']
  exact hfrac ▸ h

theorem exists_depth_near_two (ε:ℝ)(hε:0<ε):
    ∃d:ℕ,2-ε<2*((d:ℝ)+1)/((d:ℝ)+3) := by
  obtain ⟨d,hd⟩:=exists_nat_gt (4/ε)
  refine ⟨d,?_⟩
  have hpos : 0<(d:ℝ)+3 := by positivity
  apply (lt_div_iff₀ hpos).2
  have hmul:= (div_lt_iff₀ hε).1 hd
  nlinarith


open MeasureTheory Set
theorem bipartite_source_upper {V:Type*} (G:SimpleGraph V)(c:V→Bool)
    (hc:∀{u v},G.Adj u v→c u≠c v) :
    sourceFractionalVertexArboricity G≤2 := by
  let φ : V→Set ℝ := fun v=> if c v then Ioo 0 1 else Ioo 1 2
  have hφ : MeasurableArborization G 2 φ := by
    refine ⟨by norm_num,?_,?_⟩
    · intro v
      refine ⟨?_,?_,?_⟩
      · cases hcv:c v <;> simp [φ,hcv]
      · cases hcv:c v <;> norm_num [φ,hcv,Real.volume_Ioo]
      · intro x hx
        cases hcv:c v
        · have hx':x∈Ioo (1:ℝ) 2 := by simpa [φ,hcv] using hx
          exact ⟨by linarith [hx'.1],hx'.2⟩
        · have hx':x∈Ioo (0:ℝ) 1 := by simpa [φ,hcv] using hx
          exact ⟨hx'.1,by linarith [hx'.2]⟩
    · intro α
      have hsame : ∀u v:V,α∈φ u→α∈φ v→c u=c v := by
        intro u v hu hv
        cases huC:c u <;> cases hvC:c v <;> simp_all [φ] <;> linarith
      have he : G.induce {v|α∈φ v}=⊥ := by
        ext u v
        simp only [bot_adj,iff_false]
        intro hAdj
        exact hc hAdj (hsame u.val v.val u.property v.property)
      rw [he]
      exact isAcyclic_bot
  unfold sourceFractionalVertexArboricity
  apply csInf_le
  · refine ⟨0,?_⟩
    rintro k ⟨ψ,hψ⟩
    exact hψ.1.le
  · exact ⟨φ,hφ⟩

theorem tree_source_upper (b d:ℕ):sourceFractionalVertexArboricity (treeGraph b d)≤2 :=
  bipartite_source_upper _ treeColor (fun h=>tree_color_adj h)

end FractionalForest
