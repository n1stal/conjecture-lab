module
public import CesaroChebGlobal
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Algebra.Order.Floor.Semiring

@[expose] public section
noncomputable section
set_option maxHeartbeats 400000
namespace Erdos1991Cesaro.Uniform
open Polynomial Finset Real
open scoped BigOperators Classical

def reciprocalRange (n : ℕ) : ℝ := ∑ k ∈ range n, 1/((k:ℝ)+1)

theorem reciprocalRange_bound {n : ℕ} (hn : 0<n) :
    reciprocalRange n ≤ 1+Real.log (n:ℝ) := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases h0 : n=0
    · subst n
      norm_num [reciprocalRange]
    · have hn' : 0<n := Nat.pos_of_ne_zero h0
      have hr : 0<(n:ℝ) := by exact_mod_cast hn'
      have hp : 0<(n:ℝ)+1 := by positivity
      have h := Real.one_sub_inv_le_log_of_pos (div_pos hp hr)
      rw [Real.log_div hp.ne' hr.ne'] at h
      have he : 1-(((n:ℝ)+1)/(n:ℝ))⁻¹ = 1/((n:ℝ)+1) := by
        field_simp [hr.ne',hp.ne']; ring
      rw [he] at h
      unfold reciprocalRange at *
      rw [Finset.sum_range_succ,Nat.cast_succ]
      exact (add_le_add (ih hn') h).trans_eq (by ring)

theorem sum_inv_index_le {n : ℕ} (s : Finset (Fin n)) (f : Fin n→ℕ)
    (hf : ∀ k∈s, f k<n) (hinj : Set.InjOn f (↑s : Set (Fin n))) :
    (∑ k ∈ s, 1/((f k:ℝ)+1)) ≤ reciprocalRange n := by
  have hsub : s.image f ⊆ range n := by
    intro a ha
    obtain ⟨k,hk,rfl⟩:=Finset.mem_image.mp ha
    exact Finset.mem_range.mpr (hf k hk)
  calc
    _ = ∑ a ∈ s.image f, 1/((a:ℝ)+1) := (Finset.sum_image hinj).symm
    _ ≤ reciprocalRange n := Finset.sum_le_sum_of_subset_of_nonneg hsub
      (fun _ _ _ => by positivity)

def perturbDist {n : ℕ} (i k : Fin n) : ℝ := |(i.val:ℝ)-(k.val:ℝ)|
def perturbEdge {n : ℕ} (k : Fin n) : ℝ :=
  1/((k.val:ℝ)+1)+1/((n:ℝ)-(k.val:ℝ))
def perturbWeight {n : ℕ} (i k : Fin n) : ℝ :=
  (perturbDist i k)⁻¹+perturbEdge k

theorem perturbDist_ge_one {n : ℕ} {i k : Fin n} (h : i≠k) :
    1 ≤ perturbDist i k := by
  have hv : i.val≠k.val := fun e => h (Fin.ext e)
  unfold perturbDist
  rcases lt_or_gt_of_ne hv with hlt|hgt
  · have hh : (i.val:ℝ)+1≤(k.val:ℝ) := by exact_mod_cast hlt
    rw [abs_of_nonpos (by linarith)]
    linarith
  · have hh : (k.val:ℝ)+1≤(i.val:ℝ) := by exact_mod_cast hgt
    rw [abs_of_nonneg (by linarith)]
    linarith

theorem perturbEdge_nonneg {n : ℕ} (k : Fin n) : 0≤perturbEdge k := by
  have h : (k.val:ℝ)<(n:ℝ) := by exact_mod_cast k.isLt
  unfold perturbEdge
  exact add_nonneg (div_nonneg zero_le_one (by positivity))
    (div_nonneg zero_le_one (sub_nonneg.mpr h.le))

theorem perturbWeight_nonneg {n : ℕ} (i k : Fin n) : 0≤perturbWeight i k := by
  exact add_nonneg (inv_nonneg.mpr (abs_nonneg _)) (perturbEdge_nonneg k)

theorem perturbWeight_le_three {n : ℕ} {i k : Fin n} (h : i≠k) :
    perturbWeight i k ≤ 3 := by
  have hd := perturbDist_ge_one h
  have hk : (k.val:ℝ)+1≤(n:ℝ) := by exact_mod_cast k.isLt
  have h1 : 1≤(k.val:ℝ)+1 := by
    have h0 : 0≤(k.val:ℝ):=by positivity
    linarith
  have h2 : 1≤(n:ℝ)-(k.val:ℝ) := by linarith
  have hD : (perturbDist i k)⁻¹≤1 := (inv_le_one₀ (by linarith)).2 hd
  have hE : 1/((k.val:ℝ)+1)≤1 := (div_le_iff₀ (by positivity)).2 (by simpa only [one_mul] using h1)
  have hF : 1/((n:ℝ)-(k.val:ℝ))≤1 := (div_le_iff₀ (by linarith)).2 (by simpa only [one_mul] using h2)
  unfold perturbWeight perturbEdge
  linarith

theorem perturbEdge_sum {n : ℕ} (s : Finset (Fin n)) :
    (∑ k ∈ s, perturbEdge k) ≤ 2*reciprocalRange n := by
  have hL := sum_inv_index_le s Fin.val (fun k _ => k.isLt)
    (fun i _ j _ h => Fin.ext h)
  have hR := sum_inv_index_le s (fun k => n-1-k.val)
    (fun k _ => by have := k.isLt; omega)
    (fun i _ j _ h => by
      change n-1-i.val=n-1-j.val at h
      have hi:=i.isLt
      have hj:=j.isLt
      apply Fin.ext
      omega)
  have hEq : ∀ k : Fin n, ((n-1-k.val:ℕ):ℝ)+1=(n:ℝ)-(k.val:ℝ) := by
    intro k
    have hh : n-1-k.val+1+k.val=n := by have := k.isLt; omega
    have he : ((n-1-k.val:ℕ):ℝ)+1+(k.val:ℝ)=(n:ℝ) := by exact_mod_cast hh
    linarith
  simp_rw [hEq] at hR
  simp_rw [perturbEdge,Finset.sum_add_distrib]
  linarith

theorem perturbDist_sum {n : ℕ} (i : Fin n) (s : Finset (Fin n))
    (hs : ∀ k∈s, k≠i) :
    (∑ k ∈ s,(perturbDist i k)⁻¹) ≤ 2*reciprocalRange n := by
  let L := s.filter (fun k => k.val < i.val)
  let U := s.filter (fun k => ¬ k.val < i.val)
  have hL := sum_inv_index_le L (fun k => i.val-k.val-1)
    (fun k hk => by
      have hh: k.val < i.val := (Finset.mem_filter.mp hk).2
      have := i.isLt
      omega)
    (fun k hk l hl h => by
      have hk' : k.val < i.val := (Finset.mem_filter.mp hk).2
      have hl' : l.val < i.val := (Finset.mem_filter.mp hl).2
      change i.val-k.val-1=i.val-l.val-1 at h
      apply Fin.ext; omega)
  have hUgt : ∀ k∈U, i.val < k.val := by
    intro k hk
    have h₁:= (Finset.mem_filter.mp hk).1
    have h₂ : ¬ k.val < i.val := (Finset.mem_filter.mp hk).2
    have hne : k.val≠i.val := fun h => hs k h₁ (Fin.ext h)
    omega
  have hU := sum_inv_index_le U (fun k => k.val-i.val-1)
    (fun k hk => by
      have hh:=hUgt k hk
      have :=k.isLt
      omega)
    (fun k hk l hl h => by
      have hk':=hUgt k hk
      have hl':=hUgt l hl
      change k.val-i.val-1=l.val-i.val-1 at h
      apply Fin.ext; omega)
  have hLE : (∑ k ∈ L, (perturbDist i k)⁻¹) =
      ∑ k ∈ L, 1/(((i.val-k.val-1:ℕ):ℝ)+1) := by
    apply Finset.sum_congr rfl
    intro k hk
    have hk' : k.val < i.val := (Finset.mem_filter.mp hk).2
    have hnat : i.val-k.val-1+1+k.val=i.val := by omega
    have hr : ((i.val-k.val-1:ℕ):ℝ)+1+(k.val:ℝ)=(i.val:ℝ) := by exact_mod_cast hnat
    have hge : (k.val:ℝ)≤(i.val:ℝ) := by exact_mod_cast hk'.le
    unfold perturbDist
    rw [abs_of_nonneg (sub_nonneg.mpr hge),one_div]
    congr 1
    linarith
  have hUE : (∑ k ∈ U,(perturbDist i k)⁻¹) =
      ∑ k ∈ U, 1/(((k.val-i.val-1:ℕ):ℝ)+1) := by
    apply Finset.sum_congr rfl
    intro k hk
    have hk':=hUgt k hk
    have hnat : k.val-i.val-1+1+i.val=k.val := by omega
    have hr : ((k.val-i.val-1:ℕ):ℝ)+1+(i.val:ℝ)=(k.val:ℝ) := by exact_mod_cast hnat
    have hge : (i.val:ℝ)≤(k.val:ℝ) := by exact_mod_cast hk'.le
    unfold perturbDist
    rw [abs_of_nonpos (sub_nonpos.mpr hge),one_div]
    congr 1
    linarith
  have hpart : (∑ k ∈ s,(perturbDist i k)⁻¹) =
      (∑ k ∈ L,(perturbDist i k)⁻¹)+(∑ k ∈ U,(perturbDist i k)⁻¹) := by
    exact (Finset.sum_filter_add_sum_filter_not s (fun k : Fin n => k.val < i.val)
      (fun k => (perturbDist i k)⁻¹)).symm
  rw [hpart,hLE,hUE]
  linarith

theorem perturbWeight_sum {n : ℕ} (hn : 0<n) (i : Fin n)
    (s : Finset (Fin n)) (hs : ∀ k∈s,k≠i) :
    (∑ k ∈ s,perturbWeight i k) ≤ 4*(1+Real.log (n:ℝ)) := by
  simp_rw [perturbWeight,Finset.sum_add_distrib]
  linarith [perturbDist_sum i s hs,perturbEdge_sum s,reciprocalRange_bound hn]

end Erdos1991Cesaro.Uniform
