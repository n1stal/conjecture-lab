module
public import UnitEnergy
public import MonotoneCircuit
@[expose] public section
namespace DouaiSharp
open Finset
theorem finite_unit_energy {n d:ℕ}(hn:4≤n)(A:Finset (Fin d→ℤ))(hcard:A.card=n+1)
    (b:(Fin d→ℤ)→ℝ)(ht:∑u∈A,b u=1)(hb:∀j,∑u∈A,b u*(u j:ℝ)=0)
    (hp:∀u∈A,0<b u)(hu:∀u∈A,∃q:ℕ,b u=1/(q:ℝ)):
    1-cut (n-1)≤∑u∈A,∑v∈A,if u=v then 0 else b u*b v*(latticeLength u v:ℝ)^2:=by
  classical
  obtain ⟨k,rfl⟩:∃k,n=k+1:=⟨n-1,by omega⟩
  let t:Fin (k+2)≃A:=Fintype.equivOfCardEq (by simpa using hcard.symm)
  let e:Fin (k+2)≃A:=(Tuple.sortDesc (fun i=>b (t i))).trans t
  let pick:=fun i:ℕ=>(e (Fin.ofNat (k+2) i):Fin d→ℤ)
  have pfin (i:Fin (k+2)):pick i=(e i:Fin d→ℤ):=by simp [pick,Fin.ofNat_eq_cast]
  have pa(i):pick i∈A:=(e _).property
  have sr(f:(Fin d→ℤ)→ℝ):(∑i∈A,f i)=∑j∈range (k+2),f (pick j):=by
    rw [← Fin.sum_univ_eq_sum_range (fun j=>f (pick j))]
    simp only [pfin]
    exact (A.sum_subtype (fun _=>Iff.rfl) f).trans (e.sum_comp (fun j:A=>f j)).symm
  have hi {i j:ℕ}(h1:i<k+2)(h2:j<k+2)(he:pick i=pick j):i=j:=by
    have hh:=congrArg Fin.val (e.injective (Subtype.ext he))
    simpa [Fin.val_ofNat,Nat.mod_eq_of_lt h1,Nat.mod_eq_of_lt h2] using hh
  have hd(i j:ℕ)(hij:i≤j)(hj:j<k+2):b (pick j)≤b (pick i):=by
    apply Tuple.antitone_sortDesc (fun i=>b (t i))
    apply Fin.le_iff_val_le_val.mpr
    simp [Nat.mod_eq_of_lt hj,Nat.mod_eq_of_lt (by omega:i<k+2),hij]
  have score:=energy_unit_partition k (by omega) (fun i=>b (pick i)) pick
    ((sr b).symm.trans ht) (fun j=>(sr _).symm.trans (hb j))
    (fun i _=>hp _ (pa i)) hd (fun i _=>hu _ (pa i))
    (fun i h1 j h2 hne=>fun he=>hne (hi h1 h2 he))
  simp only [Nat.add_sub_cancel]
  convert score using 1
  unfold ridgeEnergy
  rw [sr];apply sum_congr rfl;intro i h1;rw [sr];apply sum_congr rfl;intro j h2
  by_cases ij:i=j
  · subst j;simp
  · have hh:pick i≠pick j:=fun he=>ij (hi (mem_range.mp h1) (mem_range.mp h2) he)
    simp [ij,hh]
#print axioms finite_unit_energy
end DouaiSharp
