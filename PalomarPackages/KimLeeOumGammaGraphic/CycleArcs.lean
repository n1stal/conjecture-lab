module
public import CycleModel
@[expose] public section
namespace GammaDelta
open Finset SimpleGraph
open scoped BigOperators
noncomputable section

def prefixSet (n k : ℕ) : Finset (CycleVertex n) := univ.filter fun i=>i.val<k

def finMod (n k : ℕ) : CycleVertex n := ⟨k%(n+3), Nat.mod_lt _ (by omega)⟩

theorem finMod_succ (n k:ℕ) : finMod n (k+1)=finMod n k+1 := by
  apply Fin.ext
  simp only [finMod, Fin.val_add, Fin.val_one]
  rw [Nat.add_mod k 1]
  simp

theorem finMod_eq (n k:ℕ) (hk:k<n+3) : finMod n k=⟨k,hk⟩ := by
  apply Fin.ext
  exact Nat.mod_eq_of_lt hk

theorem prefixSet_succ (n k:ℕ) (hk:k<n+3) :
    prefixSet n (k+1)=insert (⟨k,hk⟩:CycleVertex n) (prefixSet n k) := by
  ext x
  simp only [prefixSet,mem_filter,mem_univ,true_and,mem_insert]
  rw [Fin.ext_iff]
  simp
  omega

theorem prefix_sum {n:ℕ} {Γ:Type*} [AddCommGroup Γ] (g:CycleVertex n→Γ) (k:ℕ)
    (hk:k≤n+3) :
    (∑ i∈prefixSet n k,cycleLabels g i)=g (finMod n k-1)-g (0-1) := by
  induction k with
  | zero =>
    simp [prefixSet, finMod]
  | succ k ih =>
    have hk' : k<n+3 := by omega
    rw [prefixSet_succ n k hk',sum_insert (by simp [prefixSet]),ih (by omega)]
    rw [finMod_succ,add_sub_cancel_right,finMod_eq n k hk']
    unfold cycleLabels
    exact sub_add_sub_cancel _ _ _

/-- Cut the edge at index 0 and at index j. -/
def twoCutSet {n:ℕ} (j:CycleVertex n) : Finset (CycleVertex n) :=
  univ \ {0,j}

theorem mem_twoCutSet {n:ℕ} (j v:CycleVertex n) :
    v∈twoCutSet j ↔ v≠0 ∧ v≠j := by
  simp [twoCutSet]

theorem twoCut_adj_side {n:ℕ} {j u v:CycleVertex n}
    (h:(cutGraph (twoCutSet j)).Adj u v) : (u.val<j.val ↔ v.val<j.val) := by
  have hpath := cutGraph_path_le (twoCutSet j) (by simp [mem_twoCutSet]) h
  rcases h with ⟨hu,he⟩|⟨hv,he⟩
  · have huneq := (mem_twoCutSet j u).mp hu
    have hp:=pred_val u huneq.1
    rw [he]
    have hn : u.val≠j.val := fun h=>huneq.2 (Fin.ext h)
    omega
  · have hvneq := (mem_twoCutSet j v).mp hv
    have hp:=pred_val v hvneq.1
    rw [he]
    have hn : v.val≠j.val := fun h=>hvneq.2 (Fin.ext h)
    omega

theorem twoCut_reach_side {n:ℕ} {j u v:CycleVertex n}
    (h:(cutGraph (twoCutSet j)).Reachable u v) : (u.val<j.val ↔ v.val<j.val) := by
  obtain ⟨w⟩:=h
  induction w with
  | nil => rfl
  | cons h _ ih => exact (twoCut_adj_side h).trans ih

theorem twoCut_reach_of_le {n:ℕ} {j u v:CycleVertex n}
    (hle:u.val≤v.val) (hside:u.val<j.val ↔ v.val<j.val) :
    (cutGraph (twoCutSet j)).Reachable u v := by
  have hstep : ∀ d:ℕ, ∀ hd:u.val+d<n+3, u.val+d≤v.val →
      (cutGraph (twoCutSet j)).Reachable u ⟨u.val+d,hd⟩ := by
    intro d
    induction d with
    | zero =>
      intro hd _
      simp only [Nat.add_zero]
      exact (Reachable.rfl : (cutGraph (twoCutSet j)).Reachable u u)
    | succ d ih =>
      intro hd hle'
      have hdp:u.val+d<n+3:=by omega
      have hlep:u.val+d≤v.val:=by omega
      have hp := ih hdp hlep
      let a : CycleVertex n := ⟨u.val+d,hdp⟩
      let b : CycleVertex n := ⟨u.val+(d+1),hd⟩
      have hab : a.val+1=b.val := by simp [a,b,Nat.add_assoc]
      have hb0 : b≠0 := by intro he; have hv:=congrArg Fin.val he; simp [b] at hv
      have hbj : b≠j := by
        intro he
        have hv:=congrArg Fin.val he
        simp only [b] at hv
        omega
      have hadj := path_step_adj (twoCutSet j) a b hab ((mem_twoCutSet j b).mpr ⟨hb0,hbj⟩)
      exact hp.trans hadj.reachable
  have h := hstep (v.val-u.val) (by omega) (by omega)
  have he : (⟨u.val+(v.val-u.val),by omega⟩:CycleVertex n)=v := by
    apply Fin.ext
    change u.val+(v.val-u.val)=v.val
    omega
  exact he ▸ h

theorem twoCut_reach_iff {n:ℕ} {j u v:CycleVertex n} :
    (cutGraph (twoCutSet j)).Reachable u v ↔ (u.val<j.val ↔ v.val<j.val) := by
  refine ⟨twoCut_reach_side,?_⟩
  intro h
  by_cases huv:u.val≤v.val
  · exact twoCut_reach_of_le huv h
  · exact (twoCut_reach_of_le (by omega : v.val≤u.val) h.symm).symm

theorem twoCut_feasible {n:ℕ} {Γ:Type*} [AddCommGroup Γ] {g:CycleVertex n→Γ}
    (hg:Function.Injective g) (j:CycleVertex n) (hj:j≠0):
    cycleFeasible g (twoCutSet j) := by
  constructor
  · exact (isAcyclic_pathGraph _).anti (cutGraph_path_le _ (by simp [mem_twoCutSet]))
  · intro v
    classical
    have hs : (∑ i∈prefixSet n j.val,cycleLabels g i)=g (j-1)-g (0-1) := by
      rw [prefix_sum g j.val (by omega)]
      rw [finMod_eq n j.val j.isLt]
    have hne : g (j-1)-g (0-1)≠0 := by
      intro h
      have := hg (sub_eq_zero.mp h)
      exact hj (sub_left_inj.mp this)
    unfold componentSum
    by_cases hv:v.val<j.val
    · have he : univ.filter ((cutGraph (twoCutSet j)).Reachable v)=prefixSet n j.val := by
        ext w
        simp [prefixSet,twoCut_reach_iff,hv]
      rw [he,hs]
      exact hne
    · have he : univ.filter ((cutGraph (twoCutSet j)).Reachable v)=univ \ prefixSet n j.val := by
        ext w
        simp [prefixSet,twoCut_reach_iff,hv]
      rw [he]
      -- Use total zero and nonzero first arc.
      have ht:=labels_sum_zero g
      rw [← sum_add_sum_compl (prefixSet n j.val) (cycleLabels g),hs] at ht
      intro hzero
      change (∑ i∈(prefixSet n j.val)ᶜ,cycleLabels g i)=0 at hzero
      exact hne (by rw [hzero,add_zero] at ht;exact ht)

end
end GammaDelta
