module
public import WangModel
public import WangCycleModes
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Analysis.SpecificLimits.Basic
@[expose] public section
noncomputable section
open Matrix Filter Set
open scoped Topology
namespace WangRegular

lemma cycle_degree {n:ℕ} (hn:3≤n) (v:Fin n) :
    (SimpleGraph.cycleGraph n).degree v=2 := by
  obtain ⟨k,rfl⟩ : ∃ k,n=k+3 := ⟨n-3,by omega⟩
  exact SimpleGraph.cycleGraph_degree_three_le

lemma cycle_mulVec {n:ℕ} [NeZero n] (hn:3≤n) (f:Fin n→ℝ) (v:Fin n) :
    ((SimpleGraph.cycleGraph n).adjMatrix ℝ *ᵥ f) v=f (v-1)+f (v+1) := by
  obtain ⟨k,rfl⟩ : ∃ k,n=k+3 := ⟨n-3,by omega⟩
  rw [SimpleGraph.adjMatrix_mulVec_apply]
  have hne : v-1≠v+1 := by
    have hc:=cycle_degree hn v
    rw [SimpleGraph.degree] at hc
    change ((SimpleGraph.cycleGraph (k+1+2)).neighborFinset v).card=2 at hc
    rw [SimpleGraph.cycleGraph_neighborFinset] at hc
    intro h
    simp [h] at hc
  change ∑ w∈(SimpleGraph.cycleGraph (k+1+2)).neighborFinset v,f w=_
  rw [SimpleGraph.cycleGraph_neighborFinset,Finset.sum_pair hne]

lemma cycle_eigen_lower (m:ℕ) (hm:1≤m) (i:Fin (2*m+1)) :
    -2*Real.cos (Real.pi/(2*m+1:ℕ))≤
      (adjHermitian (SimpleGraph.cycleGraph (2*m+1))).eigenvalues i := by
  let n:=2*m+1
  have hn:3≤n:=by dsimp [n];omega
  let : NeZero n := ⟨by omega⟩
  let e:=ZMod.finEquiv n
  let hA:=adjHermitian (SimpleGraph.cycleGraph n)
  let b:=hA.eigenvectorBasis i
  let x:Fin n→ℝ:=⇑b
  let f:ZMod n→ℂ:=fun a=>x (e.symm a)
  have hf:f≠0 := by
    intro hz
    have hx : x=0 := by
      funext v
      have hp := congrFun hz (e v)
      change ((x (e.symm (e v)):ℝ):ℂ)=0 at hp
      rw [e.symm_apply_apply,Complex.ofReal_eq_zero] at hp
      exact hp
    have hb:b=0 := by ext v; exact congrFun hx v
    have hnorm:‖b‖=1:=hA.eigenvectorBasis.norm_eq_one i
    rw [hb,norm_zero] at hnorm
    norm_num at hnorm
  have he:∀ a,f (a-1)+f (a+1)=((hA.eigenvalues i:ℝ):ℂ)*f a := by
    intro a
    have h := congrFun (hA.mulVec_eigenvectorBasis i) (e.symm a)
    change ((SimpleGraph.cycleGraph n).adjMatrix ℝ *ᵥ x) (e.symm a)=
      (hA.eigenvalues i)*x (e.symm a) at h
    rw [cycle_mulVec hn] at h
    dsimp [f]
    rw [map_sub,map_add,map_one]
    exact_mod_cast h
  obtain ⟨j,hj,ht⟩:=periodic_eigenmode f (hA.eigenvalues i) hf he
  change -2*Real.cos (Real.pi/(n:ℕ))≤hA.eigenvalues i
  rw [ht]
  have hh:=odd_grid_cos_lower m j (show j<2*m+1 from hj)
  change -Real.cos (Real.pi/n)≤Real.cos (2*Real.pi*j/n) at hh
  linarith

lemma cycle_min_lower (m:ℕ) (hm:1≤m) :
    -2*Real.cos (Real.pi/(2*m+1:ℕ))≤graphMin (SimpleGraph.cycleGraph (2*m+1)) := by
  let : Nonempty (Fin (2*m+1)) := ⟨⟨0,by omega⟩⟩
  exact le_ciInf fun i=>cycle_eigen_lower m hm i

lemma cycle_lower_seq (m:ℕ) (hm:1≤m) :
    ((2*m+1:ℕ):ℝ)^2*(2-2*Real.cos (Real.pi/(2*m+1:ℕ)))≤
      ((2*m+1:ℕ):ℝ)^3*regularGamma (2*m+1) := by
  let n:=2*m+1
  have hn:3≤n:=by dsimp [n];omega
  have hodd:oddGirthAtLeast (SimpleGraph.cycleGraph n) n := by
    intro u p _ hp
    exact cycle_no_short_odd_walk hn p hp
  have h:=le_regularGamma (by omega :0<n) (SimpleGraph.cycleGraph n) (cycle_degree hn) hodd
  unfold regularRatio at h
  rw [Fintype.card_fin] at h
  have hnR : (0:ℝ)<n:=by exact_mod_cast (show 0<n by omega)
  have h' := (div_le_iff₀ hnR).1 h
  norm_num at h'
  have hl:=cycle_min_lower m hm
  change -2*Real.cos (Real.pi/n)≤graphMin (SimpleGraph.cycleGraph n) at hl
  have h'' : 2-2*Real.cos (Real.pi/n)≤regularGamma n*n := by linarith
  have hh:=mul_le_mul_of_nonneg_left h'' (show 0≤(n:ℝ)^2 by positivity)
  change (n:ℝ)^2*(2-2*Real.cos (Real.pi/n))≤(n:ℝ)^3*regularGamma n
  convert hh using 1; ring

#print axioms cycle_lower_seq
end WangRegular
