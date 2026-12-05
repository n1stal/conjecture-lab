module
public import CentroidBase

@[expose] public section
noncomputable section
namespace Erdos1976Centroid
open Finset
open scoped BigOperators Classical
set_option maxHeartbeats 600000

/-- n roots cannot cover n+1 pairwise well-separated points by their
closed unit neighborhoods. This bounds every feasible interval. -/
theorem feasible_width_le {n : ℕ} {x:Fin n→ℝ} {a b:ℝ}
    (hn:0<n) (h:Feasible n x a b) : b-a≤2*(n:ℝ) := by
  by_contra! hwide
  have hnR : (0:ℝ)<n := by exact_mod_cast hn
  let d:ℝ:=(b-a)/(n:ℝ)
  have hd:2<d := by
    dsimp [d]
    apply (lt_div_iff₀ hnR).mpr
    linarith
  let t:Fin (n+1)→ℝ := fun i=>a+(i.val:ℝ)*d
  have ht (i:Fin (n+1)):t i∈Set.Icc a b := by
    have hi : (i.val:ℝ)≤n := by exact_mod_cast (show i.val≤n by omega)
    constructor
    · dsimp [t]
      linarith [mul_nonneg (show 0≤(i.val:ℝ) by positivity) (show 0≤d by linarith)]
    · have hmul := mul_le_mul_of_nonneg_right hi (show 0≤d by linarith)
      have he : (n:ℝ)*d=b-a := by dsimp [d]; field_simp [hnR.ne']
      dsimp [t]
      linarith
  have hex (i:Fin (n+1)):∃j:Fin n,|t i-x j|≤1 := by
    by_contra! hh
    have hne : (Finset.univ : Finset (Fin n)).Nonempty :=
      ⟨⟨0,hn⟩,Finset.mem_univ _⟩
    have hlt : 1<distProd x (t i) := by
      have hp : (∏ j : Fin n,(1:ℝ)) < ∏ j:Fin n, |t i-x j| :=
        Finset.prod_lt_prod_of_nonempty₀ (fun _ _=>zero_lt_one) (fun j _=>hh j) hne
      simpa [distProd] using hp
    exact (not_lt_of_ge (h.bound _ (ht i))) hlt
  choose f hf using hex
  have hinj : Function.Injective f := by
    intro i j he
    by_contra hne
    have hdist : (2:ℝ) < |t i-t j| := by
      have hv : i.val≠j.val := fun h=>hne (Fin.ext h)
      rcases lt_or_gt_of_ne hv with hij|hji
      · have hgap:(1:ℝ)≤(j.val:ℝ)-(i.val:ℝ) := by
          have h' : i.val + 1 ≤ j.val := by omega
          have h'' : (i.val:ℝ) + 1 ≤ (j.val:ℝ) := by exact_mod_cast h'
          linarith
        have hm:=mul_le_mul_of_nonneg_right hgap (show 0≤d by linarith)
        have hh : 2<t j-t i := by dsimp [t]; nlinarith
        rw [abs_of_neg (by linarith)]
        linarith
      · have hgap:(1:ℝ)≤(i.val:ℝ)-(j.val:ℝ) := by
          have h' : j.val + 1 ≤ i.val := by omega
          have h'' : (j.val:ℝ) + 1 ≤ (i.val:ℝ) := by exact_mod_cast h'
          linarith
        have hm:=mul_le_mul_of_nonneg_right hgap (show 0≤d by linarith)
        have hh : 2<t i-t j := by dsimp [t]; nlinarith
        rw [abs_of_pos (by linarith)]
        exact hh
    have hin := hf i
    have hjn := hf j
    rw [←he] at hjn
    have hdiff : t i-t j=(t i-x (f i)) + -(t j-x (f i)) := by ring
    rw [hdiff] at hdist
    have htri:=abs_add_le (t i-x (f i)) (-(t j-x (f i)))
    rw [abs_neg] at htri
    linarith
  have hcard:=Fintype.card_le_of_injective f hinj
  simp only [Fintype.card_fin] at hcard
  omega

theorem feasible_box_bound {n : ℕ} {x:Fin n→ℝ} {a b:ℝ}
    (hn:0<n) (h:Feasible n x a b) :
    a∈Set.Icc (-2*(n:ℝ)) (2*(n:ℝ)) ∧
      b∈Set.Icc (-2*(n:ℝ)) (2*(n:ℝ)) ∧
      ∀i,x i∈Set.Icc (-2*(n:ℝ)) (2*(n:ℝ)) := by
  have hw:=feasible_width_le hn h
  have ha:=h.a_nonpos hn
  have hb:=h.b_nonneg hn
  have hn0:(0:ℝ)≤n:=by positivity
  refine ⟨⟨by linarith,by linarith⟩,⟨by linarith,by linarith⟩,?_⟩
  intro i
  exact ⟨by linarith [(h.roots i).1],by linarith [(h.roots i).2]⟩

#print axioms feasible_width_le
#print axioms feasible_box_bound
end Erdos1976Centroid
