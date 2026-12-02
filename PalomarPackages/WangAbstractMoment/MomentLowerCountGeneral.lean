module
public import MomentLowerBalance
@[expose] public section
open Polynomial Finset Set MeasureTheory intervalIntegral Real
namespace WangMomentSharp
noncomputable section
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

theorem jump_root_count (S:Finset ℝ)(a b c:ℝ)(H n:ℕ)(ha:1<a)(hb:0<b)(hb1:b<1)(hH:1≤H)
    (hc:0<c)(hcb:c≤b)(hcEq:c^2=a^2-4*(a^2-b^2))
    (hS:∀u∈S,0<u∧u<1)(hSn:S.card=n)
    (horth:∀j<n,(∫ t in 0..1,(if b≤t then (H:ℝ) else 1)*tailSign ((jumpRootPoly S).eval (t^2))*t^(2*j))+
      ∫t in 1..a,t^(2*j)=0)
    (hNe:(S.filter (b≤·)).Nonempty):
    (3:ℝ)^((S.filter (b≤·)).card-1)≤2*(H:ℝ)*lowerRootFactor n a c:=by
  classical
  obtain ⟨u,hu⟩:=hNe
  have huS: u∈S:=(mem_filter.mp hu).1
  have hbu:b≤u:=(mem_filter.mp hu).2
  let T:Finset ℝ:=(S.filter (b≤·)).erase u
  let R:Finset ℝ:=(S.erase u)\T
  let g:=jumpRootPoly R
  let q:=jumpRootPoly (S.erase u)
  have hTsub:T⊆S.erase u:=by intro x hx; exact mem_erase.mpr ⟨(mem_erase.mp hx).1,(mem_filter.mp (mem_erase.mp hx).2).1⟩
  have hq:q=jumpRootPoly T*g:=by
    dsimp[q,g,jumpRootPoly,R]
    rw [mul_comm,Finset.prod_sdiff hTsub]
  have hd:g.natDegree≤n:=by
    apply (jumpRootPoly_degree_le R).trans
    rw [←hSn]
    apply Finset.card_le_card
    exact Finset.sdiff_subset.trans (Finset.erase_subset _ _)
  have hT:∀x∈T,b≤x∧x≤a:=by
    intro x hx
    have h:=mem_filter.mp (mem_erase.mp hx).2
    exact ⟨h.2,((hS x h.1).2.trans ha).le⟩
  have hbal:=jump_root_balance S a b H n ha hb hb1 hH hS hSn horth u huS hbu c hc hcb
  have hqpos:0≤∫t in b..a,|q.eval (t^2)|:=integral_nonneg (hb1.trans ha).le (fun _ _=>abs_nonneg _)
  have hCast:0<(H:ℝ):=by exact_mod_cast (show 0<H by omega)
  have hbal':(∫t in 0..c,|q.eval (t^2)|)≤2*(H:ℝ)*(∫t in b..a,|q.eval (t^2)|):=hbal.trans (by nlinarith [mul_nonneg hCast.le hqpos])
  have h:=clustered_roots_bound T g q n a b c H hc hcb (hb1.trans ha) hCast hcEq (jumpRootPoly_ne_zero R) hd hT hq hbal'
  simpa [T,Finset.card_erase_of_mem hu] using h

#print axioms jump_root_count
end
end WangMomentSharp
