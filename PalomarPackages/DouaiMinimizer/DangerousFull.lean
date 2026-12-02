module
public import SingleTailPenalty
public import CornerBalance
@[expose] public section
namespace DouaiSharp
open Finset DouaiVariance

theorem dangerous_circuit_full {d k n:ℕ}{V:Type*}(hk:3≤k)(hd:1≤d)(hdim:d≤k+1)
    (u:ℕ→Fin n→ℤ)(x:V→Fin n→ℤ)(b:ℕ→ℝ)
    (hb:∀i≤d,0<b i)(ho:∀i<d,b (i+1)≤b i)(ht:pref b (d+1)=1)
    (hbal:∀j,∑i∈range (d+1),b i*(u i j:ℝ)=0)
    (haff:AffineIndependent ℝ (fun i:Fin (d+1)=>fun j:Fin n=>(u i j:ℝ)))
    (hw:∀i≤d,∀v,dotZ (u i) (x v)≤1)
    (hsep:∀z:Fin n→ℤ,z≠0→∃v,0<dotZ z (x v))
    (high:cut k<penalty (range (d+1)) (residue u) b):d=k+1:=by
  have hsq:cut k<∑i∈range (d+1),(b i)^2:=
    high.trans_le (penalty_le _ _ (fun i hi=>(hb i (by have:=mem_range.mp hi;omega)).le))
  have huni:=DouaiVariance.strictUnique_of_vertices (I:=Fin (d+1)) (fun i=>u i) x (fun i=>b i)
    ((Fin.sum_univ_eq_sum_range b (d+1)).trans ht)
    (fun j=>(Fin.sum_univ_eq_sum_range (fun i=>b i*(u i j:ℝ)) (d+1)).trans (hbal j))
    (fun i v=>hw i (by have:=i.isLt;omega) v) hsep
  have hround:=rounding_of_simplex u b ht hbal haff huni
  by_contra! neq
  have hdk:d≤k:=by omega
  by_cases he:d=k
  · subst d
    have base:=high_prefix hd (by omega) le_rfl b hb ho ht hround hsq
    have T:=high_tail_shell_strengthened hk le_rfl b hb ho ht base hsq
    have H:=actual_corner_shell hk le_rfl u x b hb ht hbal haff hw hsep T.1
    obtain ⟨z,hz⟩:=actual_single_tail_data u x b ht hbal hw H.2
    exact (not_lt_of_ge (high_single_tail_excluded hk b u hb base ht T.2.1 z hz hbal)) high
  · rcases cut_rigidity hd (by omega) hdk b hb ho ht hround hsq with eq|h
    · have mb(j:Fin n):(∑i∈range (d+1),model d i*(u i j:ℝ))=0:=by
        rw [←hbal j];apply sum_congr rfl;intro i hi;rw [eq i (by have:=mem_range.mp hi;omega)]
      have res:residue u 0=residue u d:=funext (fun j=>greedy_collision_of_balance hd (fun i=>u i j) (mb j))
      have p:=penalty_pair (A:=range (d+1)) (residue u) b
        (fun i hi=>(hb i (by have:=mem_range.mp hi;omega)).le)
        (mem_range.mpr (by omega):0∈range (d+1)) (mem_range.mpr (by omega):d∈range (d+1)) (by omega) res
      have E:(∑i∈range (d+1),(b i)^2)=∑i∈range (d+1),(model d i)^2:=by
        apply sum_congr rfl;intro i hi;rw [eq i (by have:=mem_range.mp hi;omega)]
      have hcut:penalty (range (d+1)) (residue u) b≤cut d:=
        greedy_cut_all hd _ (by simpa only [E,eq 0 (by omega),eq d le_rfl] using p)
      exact (not_lt_of_ge (hcut.trans (cut_mono hdk))) high
    · exact he h.1

#print axioms dangerous_circuit_full
end DouaiSharp
