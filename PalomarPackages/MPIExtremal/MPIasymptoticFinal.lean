module
public import MPIchainCount
public import MPInormalize
public import Mathlib.Order.Lattice.Nat
@[expose] public section
open Finset Filter Topology
namespace MPI

/-- Exact finite minimum in the source at density 1/k: all partial orders
on the standard n-element ground set satisfying k*(2*comp)≤n*(n−1). -/
def countSet (n k:ℕ):Set ℕ :=
  { e | ∃ P : PartialOrder (Fin n),
      k*(2*compFor n P)≤n*(n-1) ∧ e=countFor n P }

noncomputable def fminus (n k:ℕ):ℕ := sInf (countSet n k)

lemma countSet_nonempty (n k:ℕ) (hk:0<k) : (countSet n k).Nonempty :=
  ⟨countFor n (chainOrder n k),chainOrder n k,chain_density n k hk,rfl⟩

lemma fminus_upper (n k:ℕ) (hk:0<k) : fminus n k≤k^n := by
  have hc: countFor n (chainOrder n k)∈countSet n k :=
    ⟨chainOrder n k,chain_density n k hk,rfl⟩
  exact (Nat.sInf_le hc).trans (chain_count_upper n k hk)

lemma countFor_pos (n:ℕ) (P:PartialOrder (Fin n)) : 0<countFor n P := by
  exact @ext_pos_of_normalize (Fin n) P inferInstance
    (Classical.decRel (fun a b:Fin n=>@LE.le (Fin n) P.toLE a b))
    (@normalize_exists (Fin n) P inferInstance
      (Classical.decRel (fun a b:Fin n=>@LE.le (Fin n) P.toLE a b))) univ

lemma fminus_pos (n k:ℕ) (hk:0<k) : 0<fminus n k := by
  obtain ⟨P,hc,he⟩:=Nat.sInf_mem (countSet_nonempty n k hk)
  change fminus n k=countFor n P at he
  rw [he]
  exact countFor_pos n P

lemma fminus_root_lower (n k:ℕ) (hk:0<k) (hn:0<n) :
    Real.exp (phi n-phi (n/k+2))≤rootCount n (fminus n k) := by
  obtain ⟨P,hc,he⟩:=Nat.sInf_mem (countSet_nonempty n k hk)
  change fminus n k=countFor n P at he
  rw [he]
  have h:=@root_lower_density (Fin n) P inferInstance
    (Classical.decRel (fun a b:Fin n=>@LE.le (Fin n) P.toLE a b))
    (@normalize_exists (Fin n) P inferInstance
      (Classical.decRel (fun a b:Fin n=>@LE.le (Fin n) P.toLE a b)))
    univ k hk (by simpa using hn) (by simpa [compFor] using hc)
  simpa [countFor] using h

/-- Literal Conjecture 13(a): the nth root of the minimum extension count
at comparable-pair density at most 1/k converges to k. -/
theorem conjecture_13_a (k:ℕ) (hk:2≤k) :
    Tendsto (fun n:ℕ=>rootCount n (fminus n k)) atTop (𝓝 (k:ℝ)) := by
  have hk0:0<k:=by omega
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (tendsto_phi_ratio k hk0) tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_ge_atTop (1:ℕ)] with n hn
    exact fminus_root_lower n k hk0 (by omega)
  · filter_upwards [eventually_ge_atTop (1:ℕ)] with n hn
    exact rootCount_pow_bound n (fminus n k) k (by omega)
      (fminus_pos n k hk0) hk0 (fminus_upper n k hk0)

#print axioms conjecture_13_a
end MPI
