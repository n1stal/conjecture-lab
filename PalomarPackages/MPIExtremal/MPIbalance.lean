module
public import MPIpotential
@[expose] public section
open Finset
namespace MPI
noncomputable def delta (d:ℕ) : ℝ := phi (d+1)-phi d
noncomputable def ell (d:ℕ) : ℝ := Real.log ((d+1:ℕ):ℝ)-Real.log (d:ℝ)

lemma delta_rec (d:ℕ) :
    ((d+2:ℕ):ℝ)*delta (d+1) =
      (d:ℝ)*delta d + ell (d+1) := by
  have h1:=phi_rec d
  have h2:=phi_rec (d+1)
  unfold delta ell
  push_cast at h1 h2 ⊢
  simp only [show d+1+1=d+2 by omega] at h2 ⊢
  linarith

lemma ell_nonneg (d:ℕ) (hd:0<d) : 0≤ell d := by
  unfold ell
  have h:Real.log (d:ℝ)≤Real.log ((d+1:ℕ):ℝ) := by
    apply Real.log_le_log (by positivity)
    exact_mod_cast Nat.le_succ d
  linarith

lemma ell_antitone_step (d:ℕ) (hd:0<d) : ell (d+1)≤ell d := by
  unfold ell
  rw [←Real.log_div (by positivity : ((d+1+1:ℕ):ℝ)≠0) (by positivity : ((d+1:ℕ):ℝ)≠0),
      ←Real.log_div (by positivity : ((d+1:ℕ):ℝ)≠0) (by positivity : (d:ℝ)≠0)]
  apply Real.log_le_log (by positivity)
  push_cast
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  ring_nf
  linarith

lemma ell_le_two_delta (d:ℕ) (hd:0<d) : ell d≤2*delta d := by
  induction d with
  | zero => omega
  | succ d ih =>
    by_cases h:d=0
    · subst d
      norm_num [ell,delta,phi,Nat.factorial]
      linarith
    · have hp:0<d:=by omega
      have h0:=ih hp
      have h1:=ell_antitone_step d hp
      have h2:=delta_rec d
      push_cast at h2
      have hn:(0:ℝ)<d:=by exact_mod_cast hp
      nlinarith

lemma delta_nonneg (d:ℕ) (hd:0<d) : 0≤delta d := by
  have h1:=ell_nonneg d hd
  have h2:=ell_le_two_delta d hd
  linarith

lemma delta_antitone_step (d:ℕ) (hd:0<d) : delta (d+1)≤delta d := by
  have h1:=ell_antitone_step d hd
  have h2:=ell_le_two_delta d hd
  have h3:=delta_rec d
  push_cast at h3
  have hn:(0:ℝ)<d:=by exact_mod_cast hd
  nlinarith

lemma delta_add_le (q s:ℕ) (hq:0<q) : delta (q+s)≤delta q := by
  induction s with
  | zero=>simp
  | succ s ih =>
    rw [show q+(s+1)=q+s+1 by omega]
    exact (delta_antitone_step (q+s) (by omega)).trans ih

lemma phi_forward (q s:ℕ) (hq:0<q) :
    phi (q+s)≤phi q+(s:ℝ)*delta q := by
  induction s with
  | zero=>simp
  | succ s ih =>
    have h1:=delta_add_le q s hq
    have h2:phi (q+s+1)=phi (q+s)+delta (q+s):=by unfold delta; ring
    rw [show q+(s+1)=q+s+1 by omega,h2]
    push_cast
    linarith

lemma phi_backward (r s:ℕ) (hr:0<r) :
    phi r≤phi (r+s)-(s:ℝ)*delta (r+s) := by
  induction s with
  | zero=>simp
  | succ s ih =>
    rw [show r+(s+1)=r+s+1 by omega]
    have h1:=delta_antitone_step (r+s) (by omega)
    have h2:phi (r+s+1)=phi (r+s)+delta (r+s):=by unfold delta; ring
    have h3:(s:ℝ)*delta (r+s+1)≤(s:ℝ)*delta (r+s):=
      mul_le_mul_of_nonneg_left h1 (by positivity)
    rw [h2]
    push_cast
    linarith

/-- Discrete supporting line for the concave log-factorial ratio, all positive indices. -/
lemma phi_support (q r:ℕ) (hq:0<q) (hr:0<r) :
    phi r≤phi q+((r:ℝ)-q)*delta q := by
  by_cases hqr:q≤r
  · obtain ⟨s,rfl⟩:=Nat.exists_eq_add_of_le hqr
    have h:=phi_forward q s hq
    push_cast
    linarith
  · obtain ⟨s,hs⟩:=Nat.exists_eq_add_of_le (show r≤q by omega)
    subst q
    have h:=phi_backward r s hr
    push_cast
    linarith
end MPI
