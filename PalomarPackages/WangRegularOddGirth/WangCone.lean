module
public import CycleGeometry
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Linarith
@[expose] public section
namespace WangRegular
open SimpleGraph
noncomputable section
variable {V:Type*} (G:SimpleGraph V)

def cone (m:ℕ) (u v:V):ℝ := by
  classical
  exact if G.Reachable u v then coneProfile m (G.dist u v) else 0

lemma adj_reachable_iff {u x y:V} (h:G.Adj x y): G.Reachable u x ↔ G.Reachable u y :=
  ⟨fun h' => h'.trans h.reachable,fun h' => h'.trans h.symm.reachable⟩

lemma distance_adj_le {u x y:V} (h:G.Adj x y) (hu:G.Reachable u x):
    G.dist u y≤G.dist u x+1 := by
  obtain ⟨w,hw⟩:=hu.exists_walk_length_eq_dist
  have hs:=G.dist_le (w.append h.toWalk)
  simpa [hw] using hs

lemma distance_eq_adj_odd {u x y:V} (h:G.Adj x y) (hu:G.Reachable u x)
    (hd:G.dist u x=G.dist u y):
    ∃ w:G.Walk u u,Odd w.length∧w.length=2*(G.dist u x)+1:=by
  obtain ⟨a,ha⟩:=hu.exists_walk_length_eq_dist
  obtain ⟨b,hb⟩:=(hu.trans h.reachable).exists_walk_length_eq_dist
  let w:=(a.append h.toWalk).append b.reverse
  have hw:w.length=2*(G.dist u x)+1:=by simp [w,ha,hb,←hd];omega
  exact ⟨w,by rw [hw]; exact ⟨G.dist u x,by omega⟩,hw⟩

lemma profile_zero {m k:ℕ} (hk:m≤k):coneProfile m k=0:=by
  simp [coneProfile,Nat.sub_eq_zero_of_le hk]

lemma profile_step (m k:ℕ):|coneProfile m k+coneProfile m (k+1)|≤1:=by
  by_cases h:m≤k
  · rw [profile_zero h,profile_zero (by omega : m≤k+1)]
    norm_num
  · have hh:((m-k:ℕ):ℝ)=((m-(k+1):ℕ):ℝ)+1:=by
      exact_mod_cast (show m-k=m-(k+1)+1 by omega)
    unfold coneProfile
    rw [pow_succ,hh]
    have H:(-1:ℝ)^k*(((m-(k+1):ℕ):ℝ)+1)+(-1)^k*(-1)*((m-(k+1):ℕ):ℝ)=(-1)^k:=by ring
    rw [H,abs_pow]
    simp

lemma cone_edge_bound (m:ℕ) (hm:NoShortOddWalk G (2*m+1)) (u:V) {x y:V}
    (h:G.Adj x y): |cone G m u x+cone G m u y|≤1:=by
  classical
  by_cases hx:G.Reachable u x
  · have hy:=hx.trans h.reachable
    simp only [cone,ite_eq_left hx,ite_eq_left hy]
    have hab:=distance_adj_le G h hx
    have hba:=distance_adj_le G h.symm hy
    rcases lt_trichotomy (G.dist u x) (G.dist u y) with hlt|heq|hgt
    · rw [show G.dist u y=G.dist u x+1 by omega]
      exact profile_step _ _
    · obtain ⟨w,ho,hw⟩:=distance_eq_adj_odd G h hx heq
      have hm':=hm _ w ho
      have hge:m≤G.dist u x:=by omega
      rw [profile_zero hge,profile_zero (heq ▸ hge)]
      norm_num
    · rw [show G.dist u x=G.dist u y+1 by omega,add_comm]
      exact profile_step _ _
  · have hy:¬G.Reachable u y:=fun hy=>hx (hy.trans h.symm.reachable)
    simp [cone,hx,hy]

lemma cone_on_cycle {v:V} (p:G.Walk v v) {m:ℕ} (hl:p.length=2*m+1)
    (hm:NoShortOddWalk G p.length) (i j:Fin (2*m+1)):
    cone G m (cycleVertex G p i) (cycleVertex G p j)=coneProfile m (cycDist i j):=by
  classical
  simp [cone,cycle_reachable G p hl i j,cycle_isometric G p hl hm i j]

#print axioms cone_edge_bound
#print axioms cone_on_cycle
end
end WangRegular
