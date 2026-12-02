module
public import MPIasymptoticCore
@[expose] public section
open Finset Filter Topology
namespace MPI

noncomputable def rootCount (n m:ℕ):ℝ := Real.exp (Real.log (m:ℝ)/n)

lemma rootCount_mono (n a b:ℕ) (ha:0<a) (hab:a≤b) : rootCount n a≤rootCount n b := by
  unfold rootCount
  apply Real.exp_le_exp.mpr
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact Real.log_le_log (by positivity) (by exact_mod_cast hab)

lemma rootCount_pow_bound (n m k:ℕ) (hn:0<n) (hm:0<m) (hk:0<k) (hb:m≤k^n) :
    rootCount n m≤k := by
  have h:=rootCount_mono n m (k^n) hm hb
  have he:rootCount n (k^n)=(k:ℝ):=by
    unfold rootCount
    push_cast
    rw [Real.log_pow]
    have h0:(n:ℝ)≠0:=by positivity
    rw [mul_div_cancel_left₀ _ h0,Real.exp_log (by positivity)]
  rw [he] at h
  exact h

section
variable {V:Type*} [PartialOrder V] [DecidableEq V] [DecidableRel ((·≤·):V→V→Prop)]

lemma ext_pos_of_normalize (hN:NormalizeExists (V:=V)) (S:Finset V) : 0<extensionCount S := by
  have h := exp_lower compDistinct extensionCount (by simp [ext_empty]) (deletion_lower hN)
    (fun v=>fun hh=>hh.2 rfl)
    (fun u v=>by unfold compDistinct isComp; rw [or_comm]; simp [ne_comm]) S
  by_contra! he
  have hz:extensionCount S=0:=by omega
  have hp : (0:ℝ)<(S.card.factorial:ℝ):=by positivity
  simp [hz] at h
  exact (Nat.factorial_ne_zero _) h

lemma width_density (S:Finset V) (k:ℕ) (hk:0<k)
    (hcomp:k*(2*comparableCount S) ≤ S.card*(S.card-1)) :
    totalWidths compDistinct S≤S.card*(S.card/k+2) := by
  let n:=S.card
  have hrem:=Nat.mod_lt n hk
  have hd:=Nat.mod_add_div n k
  have hu:n-1≤k*(n/k+1):=by rw [Nat.mul_add,Nat.mul_one]; omega
  have hh:k*(n+2*comparableCount S)≤k*(n*(n/k+2)):=by
    calc
      _ = k*n+k*(2*comparableCount S):=by ring
      _ ≤ k*n+n*(n-1):=by exact Nat.add_le_add_left hcomp _
      _ ≤ k*n+n*(k*(n/k+1)):=Nat.add_le_add_left (Nat.mul_le_mul_left n hu) _
      _ = _:=by ring
  rw [comp_width_total]
  exact Nat.le_of_mul_le_mul_left hh hk

lemma root_lower_density (hN:NormalizeExists (V:=V)) (S:Finset V) (k:ℕ) (hk:0<k) (hn:0<S.card)
    (hcomp:k*(2*comparableCount S)≤S.card*(S.card-1)) :
    Real.exp (phi S.card-phi (S.card/k+2))≤rootCount S.card (extensionCount S) := by
  let n:=S.card
  let q:=n/k+2
  have hWidth:=width_density S k hk hcomp
  have hpot :=potential_le_two_sizes compDistinct S q n 0 (by dsimp [q]; exact Nat.succ_pos _) (by simp [n])
    (by simpa [q,n] using hWidth)
  simp at hpot
  have hp :=exp_lower compDistinct extensionCount (by simp [ext_empty]) (deletion_lower hN)
    (fun v=>fun hh=>hh.2 rfl)
    (fun u v=>by unfold compDistinct isComp; rw [or_comm]; simp [ne_comm]) S
  have hf:0<extensionCount S:=ext_pos_of_normalize hN S
  have hlog:=Real.log_le_log (by positivity : 0<(S.card.factorial:ℝ)) hp
  rw [Real.log_mul (by positivity : (extensionCount S:ℝ)≠0) (Real.exp_ne_zero _),Real.log_exp,←mul_phi] at hlog
  have hnR:(0:ℝ)<n:=by dsimp [n]; positivity
  unfold rootCount
  apply Real.exp_le_exp.mpr
  apply (le_div_iff₀ hnR).mpr
  change (phi n-phi q)*(n:ℝ)≤Real.log (extensionCount S:ℝ)
  change (n:ℝ)*phi n≤Real.log (extensionCount S:ℝ)+potential compDistinct S at hlog
  nlinarith
end
end MPI
