module
public import MomentLowerDerivative
public import Mathlib.Topology.Order.IntermediateValue

@[expose] public section
open Polynomial Real Set Finset MeasureTheory intervalIntegral
namespace WangMomentSharp

noncomputable def realNodal (S:Finset ℝ):ℝ[X]:=∏ r∈S,(X-C r)

theorem realNodal_monic (S:Finset ℝ):(realNodal S).Monic :=
  monic_prod_of_monic _ _ (fun _x _=>monic_X_sub_C _)

theorem realNodal_degree (S:Finset ℝ):(realNodal S).natDegree=S.card := by
  rw [realNodal,natDegree_prod_of_monic _ _ (fun _x _=>monic_X_sub_C _)]
  simp

theorem realNodal_eval (S:Finset ℝ)(t:ℝ):(realNodal S).eval t=∏ r∈S,(t-r):=by
  simp[realNodal,eval_prod]

theorem root_of_mem_nodal {S:Finset ℝ}{r:ℝ}(hr:r∈S):(realNodal S).IsRoot r:=by
  rw [IsRoot,realNodal_eval]
  exact Finset.prod_eq_zero hr (sub_self r)

theorem no_roots_same_sign (p:ℝ[X])(h:∀x∈Ioo (0:ℝ) 1,p.eval x≠0) :
    ∃ s:ℝ,(s=1∨s= -1)∧∀x∈Ioo (0:ℝ) 1,0<p.eval x*s := by
  have hmid: (1/2:ℝ)∈Ioo (0:ℝ) 1:=by constructor<;>norm_num
  have hn:=h _ hmid
  have hpair (x y:ℝ)(hx:x∈Ioo (0:ℝ) 1)(hy:y∈Ioo (0:ℝ) 1)
      (hxN:p.eval x<0)(hyP:0<p.eval y): False := by
    by_cases hxy:x≤y
    · obtain ⟨z,hz,hz0⟩ := intermediate_value_Icc hxy p.continuous.continuousOn
          (show (0:ℝ)∈Icc (p.eval x) (p.eval y) from ⟨hxN.le,hyP.le⟩)
      exact h z ⟨hx.1.trans_le hz.1,hz.2.trans_lt hy.2⟩ hz0
    · obtain ⟨z,hz,hz0⟩ := intermediate_value_Icc' (le_of_not_ge hxy) p.continuous.continuousOn
          (show (0:ℝ)∈Icc (p.eval x) (p.eval y) from ⟨hxN.le,hyP.le⟩)
      exact h z ⟨hy.1.trans_le hz.1,hz.2.trans_lt hx.2⟩ hz0
  rcases lt_or_gt_of_ne hn with hn|hn
  · refine ⟨-1,Or.inr rfl,?_⟩
    intro x hx
    have hh:p.eval x<0:=by
      rcases lt_or_gt_of_ne (h x hx) with hd|hd
      · exact hd
      · exact False.elim (hpair _ _ hmid hx hn hd)
    linarith
  · refine ⟨1,Or.inl rfl,?_⟩
    intro x hx
    have hh:0<p.eval x:=by
      rcases lt_or_gt_of_ne (h x hx) with hd|hd
      · exact False.elim (hpair _ _ hx hmid hd hn)
      · exact hd
    simpa using hh

theorem sign_nodal_reduction (p:ℝ[X])(hp:p≠0) :
    ∃S:Finset ℝ,∃ s:ℝ,(s=1∨s= -1)∧
      (∀r∈S, r∈Ioo (0:ℝ) 1)∧realNodal S∣p∧S.card≤p.natDegree∧
      (∀x∈Ioo (0:ℝ) 1,p.eval x≠0→0<p.eval x*(s*(realNodal S).eval x)) := by
  classical
  induction hn:p.natDegree using Nat.strong_induction_on generalizing p with
  | ind n ih =>
    by_cases hroot:∃r∈Ioo (0:ℝ) 1,p.IsRoot r
    · obtain ⟨r,hr,hrp⟩:=hroot
      obtain ⟨g,hpg⟩:=(dvd_iff_isRoot.mpr hrp)
      have hg:g≠0:=by intro he;apply hp;simp[hpg,he]
      have hgd:g.natDegree<n:=by
        have hsum:p.natDegree=1+g.natDegree:=by rw[hpg,natDegree_mul (X_sub_C_ne_zero r) hg,natDegree_X_sub_C]
        omega
      by_cases hrg:g.IsRoot r
      · obtain ⟨q,hgq⟩:=dvd_iff_isRoot.mpr hrg
        have hq:q≠0:=by intro he;apply hg;simp[hgq,he]
        have hqd:q.natDegree<n:=by
          have hh:g.natDegree=1+q.natDegree:=by rw[hgq,natDegree_mul (X_sub_C_ne_zero r) hq,natDegree_X_sub_C]
          omega
        obtain ⟨S,s,hs,hS,hD,hcard,hpos⟩:=ih _ hqd q hq rfl
        refine ⟨S,s,hs,hS,?_,by omega,?_⟩
        · rw [hpg,hgq]
          exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_right hD _) _
        · intro x hx hpx
          have hqne:q.eval x≠0 :=by intro he;apply hpx;simp[hpg,hgq,he]
          have hxne:x-r≠0:=by intro he;apply hpx;simp[hpg,hgq,he]
          have hcalc:p.eval x=(x-r)^2*q.eval x:=by simp[hpg,hgq];ring
          rw [hcalc, mul_assoc]
          exact mul_pos (sq_pos_of_ne_zero hxne) (hpos x hx hqne)
      · obtain ⟨S,s,hs,hS,hD,hcard,hpos⟩:=ih _ hgd g hg rfl
        have hrS:r∉S :=by
          intro hm
          obtain ⟨q,hgq⟩:=hD
          apply hrg
          rw [IsRoot,hgq,eval_mul,root_of_mem_nodal hm]
          simp
        refine ⟨insert r S,s,hs,?_,?_,?_,?_⟩
        · intro t ht
          rcases Finset.mem_insert.mp ht with he|he
          · simpa[he] using hr
          · exact hS t he
        · rw [hpg,realNodal,Finset.prod_insert hrS,←realNodal]
          exact mul_dvd_mul_left _ hD
        · rw [Finset.card_insert_of_notMem hrS]
          omega
        · intro x hx hpx
          have hgne:g.eval x≠0 :=by intro he;apply hpx;simp[hpg,he]
          have hxne:x-r≠0:=by intro he;apply hpx;simp[hpg,he]
          have hcalc:p.eval x=(x-r)*g.eval x:=by simp[hpg]
          rw [hcalc,realNodal,Finset.prod_insert hrS,eval_mul,eval_sub,eval_X,eval_C,←realNodal]
          rw [show (x-r)*g.eval x*(s*((x-r)*(realNodal S).eval x))=
              (x-r)^2*(g.eval x*(s*(realNodal S).eval x)) by ring]
          exact mul_pos (sq_pos_of_ne_zero hxne) (hpos x hx hgne)
    · have hz:∀r∈Ioo (0:ℝ) 1,p.eval r≠0:=by
        intro r hr he
        exact hroot ⟨r,hr,he⟩
      obtain ⟨s,hs,hsgn⟩:=no_roots_same_sign p hz
      refine ⟨∅,s,hs,by simp,by simp[realNodal],by simp,?_⟩
      intro x hx _
      simpa[realNodal] using hsgn x hx

#print axioms sign_nodal_reduction
end WangMomentSharp
