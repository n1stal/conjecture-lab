module
public import WangRayleigh
public import WangCone
@[expose] public section
namespace WangRegular
open SimpleGraph Finset
open scoped BigOperators
noncomputable section
set_option linter.unusedSectionVars false
variable {V:Type*} [Fintype V] [DecidableEq V] [Nonempty V] (G:SimpleGraph V) [DecidableRel G.Adj]

theorem noOdd_signless_zero (d:ℕ)(hd:∀v:V,G.degree v=d)
    (hno:¬∃v:V,∃p:G.Walk v v,Odd p.length): (d:ℝ)+graphMin G≤0:=by
  classical
  obtain ⟨r⟩:=‹Nonempty V›
  let f:V→ℝ:=fun v=>if G.Reachable r v then (-1:ℝ)^(G.dist r v) else 0
  have hf:∀u v:V,G.Adj u v→f u+f v=0:=by
    intro u v huv
    by_cases hu:G.Reachable r u
    · have hv:=hu.trans huv.reachable
      simp only [f,ite_eq_left hu,ite_eq_left hv]
      have hu':=distance_adj_le G huv hu
      have hv':=distance_adj_le G huv.symm hv
      have hne:G.dist r u≠G.dist r v:=by
        intro he
        obtain ⟨p,hp,_⟩:=distance_eq_adj_odd G huv hu he
        exact hno ⟨r,p,hp⟩
      rcases lt_or_gt_of_ne hne with h|h
      · rw [show G.dist r v=G.dist r u+1 by omega,pow_succ]
        ring
      · rw [show G.dist r u=G.dist r v+1 by omega,pow_succ]
        ring
    · have hv:¬G.Reachable r v:=fun hv=>hu (hv.trans huv.symm.reachable)
      simp [f,hu,hv]
  have he:(∑u:V,∑v:V,if G.Adj u v then (f u+f v)^2 else 0)=0:=by
    apply sum_eq_zero;intro u _
    apply sum_eq_zero;intro v _
    split_ifs with hv
    · rw [hf u v hv]; norm_num
    · rfl
  have hs:0<(∑u:V,f u^2):=by
    have hp:f r=1:=by simp [f]
    have hl:(f r)^2≤∑u:V,f u^2:=single_le_sum (fun u _=>sq_nonneg (f u)) (mem_univ r)
    rw [hp] at hl
    linarith
  have hh:=signless_real G d hd f
  rw [he] at hh
  by_contra! hp
  exact (not_lt_of_ge hh) (mul_pos (by linarith) hs)

#print axioms noOdd_signless_zero
end
end WangRegular
