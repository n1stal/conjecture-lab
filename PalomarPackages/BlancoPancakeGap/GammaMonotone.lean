module

public import PancakeAbsSparse

@[expose] public section

-- These options govern style-only diagnostics, not kernel or axiom checking.
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unnecessarySimpa false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.unreachableTactic false
set_option linter.style.haveILetI false
namespace Pancake
open scoped BigOperators
open Finset Complex
noncomputable section
set_option maxHeartbeats 2000000

def pairLift {n:ℕ}(p:PairState n):PairState (n+1):=
  ⟨(p.a.castSucc,p.b.castSucc),pair_lt p⟩

def pairBottom {n:ℕ}(i:Fin n):PairState (n+1):=
  ⟨(i.castSucc,Fin.last n),by exact i.isLt⟩

def pairSplitEquiv (n:ℕ):PairState (n+1)≃PairState n⊕Fin n where
  toFun p:=if h:p.b.val< n then Sum.inl (mkPair n p.a.val p.b.val (pair_lt p) h)
    else Sum.inr ⟨p.a.val,by have hp:=pair_lt p;have hb:=p.b.isLt;omega⟩
  invFun p:=p.elim pairLift pairBottom
  left_inv p:=by
    dsimp only
    split_ifs with h
    · apply pair_ext <;> rfl
    · apply pair_ext
      · rfl
      · change n=p.b.val
        have hb:=p.b.isLt
        omega
  right_inv p:=by
    cases p with
    | inl q =>
      dsimp only [Sum.elim_inl]
      rw [dite_eq_left (show (pairLift q).b.val< n from q.b.isLt)]
      congr 1
    | inr i =>
      dsimp only [Sum.elim_inr]
      rw [dite_eq_right (show ¬(pairBottom i).b.val< n by change ¬n< n;omega)]
      congr 1

theorem pair_sum_split {n:ℕ}{R:Type*}[AddCommMonoid R](F:PairState (n+1)→R):
    (∑p:PairState (n+1),F p)=(∑p:PairState n,F (pairLift p))+
      ∑i:Fin n,F (pairBottom i):=by
  calc
    _=∑p:PairState n⊕Fin n,F ((pairSplitEquiv n).symm p):=
      Fintype.sum_equiv (pairSplitEquiv n) _ _ (by simp)
    _=_:=by rw [Fintype.sum_sum_type];rfl

theorem pairLift_flip {n:ℕ}(p:PairState n)(k:Fin n):
    pairFlip (pairLift p) k.castSucc=pairLift (pairFlip p k):=by
  by_cases hB:p.b.val≤ k.val
  · obtain ⟨h1,h2⟩:=pairFlip_both p k hB
    obtain ⟨h3,h4⟩:=pairFlip_both (pairLift p) k.castSucc hB
    apply pair_ext
    · exact h3.trans h1.symm
    · exact h4.trans h2.symm
  · by_cases hA:p.a.val≤ k.val
    · have h:pairCross p k:=⟨hA,lt_of_not_ge hB⟩
      obtain ⟨h1,h2⟩:=pairFlip_cross p k h
      obtain ⟨h3,h4⟩:=pairFlip_cross (pairLift p) k.castSucc h
      apply pair_ext
      · exact h3.trans h1.symm
      · exact h4.trans h2.symm
    · rw [pairFlip_neither p k (lt_of_not_ge hA),pairFlip_neither (pairLift p) k.castSucc (lt_of_not_ge hA)]

theorem pairLift_weight {n:ℕ}(p:PairState n)(k:Fin n)(c:ℝ):
    pairWeight c (pairLift p) k.castSucc=pairWeight c p k:=by
  unfold pairWeight
  rfl

theorem pairBottom_flip {n:ℕ}(i k:Fin n):
    pairFlip (pairBottom i) k.castSucc=pairBottom (reverseAt k i):=by
  by_cases h:i.val≤ k.val
  · have hc:pairCross (pairBottom i) k.castSucc:=⟨h,k.isLt⟩
    obtain ⟨h1,h2⟩:=pairFlip_cross (pairBottom i) k.castSucc hc
    apply pair_ext
    · exact h1.trans (reverseAt_val_le _ _ h).symm
    · exact h2
  · have hh:k.val< i.val:=lt_of_not_ge h
    rw [pairFlip_neither (pairBottom i) k.castSucc hh]
    congr 1
    exact Fin.ext (reverseAt_val_gt _ _ hh).symm

theorem pairBottom_weight {n:ℕ}(i k:Fin n)(c:ℝ):
    pairWeight c (pairBottom i) k.castSucc=if i.val≤ k.val then c else 1:=by
  unfold pairWeight
  by_cases h:i.val≤ k.val
  · rw [ite_eq_left (show pairCross (pairBottom i) k.castSucc from ⟨h,k.isLt⟩),ite_eq_left h]
  · rw [ite_eq_right (fun he:pairCross (pairBottom i) k.castSucc=>h he.1),ite_eq_right h]

theorem pairLast_nonneg {n:ℕ}(c:ℝ)(_hc:0≤ c)(_hc1:c≤ 1)(v:PairState (n+1)→ℝ):
    0≤∑p:PairState (n+1),(v p^2-pairWeight c p (Fin.last n)*v p*v (pairFlip p (Fin.last n))):=by
  have hC(p:PairState (n+1)):pairWeight c p (Fin.last n)=1:=by
    unfold pairWeight
    rw [ite_eq_right (by intro h;have :=p.b.isLt;have :=h.2;change n< p.b.val at this;omega)]
  simp_rw [hC,one_mul]
  let e:Equiv.Perm (PairState (n+1)):=(pairFlip_involutive (Fin.last n)).toPerm _
  have hN:(∑p:PairState (n+1),v (pairFlip p (Fin.last n))^2)=∑p:PairState (n+1),v p^2:=
    Equiv.sum_comp e (fun p=>v p^2)
  have hSq:0≤∑p:PairState (n+1),(v p-v (pairFlip p (Fin.last n)))^2:=sum_nonneg (fun _ _=>sq_nonneg _)
  have hEq:(∑p:PairState (n+1),(v p-v (pairFlip p (Fin.last n)))^2)=
      (∑p:PairState (n+1),v p^2)+(∑p:PairState (n+1),v (pairFlip p (Fin.last n))^2)-2*∑p:PairState (n+1),v p*v (pairFlip p (Fin.last n)):=by
    rw [mul_sum,←sum_add_distrib,←sum_sub_distrib]
    apply sum_congr rfl
    intro p hp
    ring
  rw [hEq,hN] at hSq
  rw [sum_sub_distrib]
  linarith

theorem pair_lower_step {n:ℕ}(hn:2≤ n)(c t:ℝ)(hc:0< c)(hc1:c< 1)
    (h:∀v:PairState n→ℝ,t*pairNorm v≤ pairEnergy c v)(v:PairState (n+1)→ℝ):
    t*pairNorm v≤ pairEnergy c v:=by
  have hB:t≤ naturalBeta n c:=by
    obtain ⟨w,_,hN,hE⟩:=pair_strict_positive_endpoint hn c hc hc1
    have hL:=h w
    by_contra hb
    have hh:=mul_lt_mul_of_pos_right (lt_of_not_ge hb) hN
    linarith
  let v1:PairState n→ℝ:=fun p=>v (pairLift p)
  let v2:Fin n→ℝ:=fun i=>v (pairBottom i)
  have hN:pairNorm v=pairNorm v1+realNorm v2:=pair_sum_split (fun p=>v p^2)
  have h1:=h v1
  have h2:=naturalBeta_lower c (fun i=>(v2 i.rev:ℂ))
  have hNV:naturalNorm (fun i=>(v2 i.rev:ℂ))=realNorm v2:=by
    rw [naturalNorm_real,realNorm,realNorm]
    exact Fintype.sum_equiv Fin.revPerm _ _ (by intro i;rfl)
  rw [hNV] at h2
  have hV:0≤ realNorm v2:=by unfold realNorm;positivity
  have hB2: t*realNorm v2≤ naturalEnergy c (fun i=>(v2 i.rev:ℂ)):=
    (mul_le_mul_of_nonneg_right hB hV).trans h2
  have hE:pairEnergy c v=pairEnergy c v1+naturalEnergy c (fun i=>(v2 i.rev:ℂ))+
      ∑p:PairState (n+1),(v p^2-pairWeight c p (Fin.last n)*v p*v (pairFlip p (Fin.last n))):=by
    unfold pairEnergy
    simp_rw [Fin.sum_univ_castSucc,sum_add_distrib]
    rw [pair_sum_split (fun p:PairState (n+1)=>∑k:Fin n,(v p^2-pairWeight c p k.castSucc*v p*v (pairFlip p k.castSucc)))]
    simp_rw [pairLift_weight,pairLift_flip,pairBottom_weight,pairBottom_flip]
    rw [←onePos_energy_natural c v2]
  rw [hN,hE]
  have hL:=pairLast_nonneg c hc.le hc1.le v
  linarith

theorem pair_lower_tail {n0:ℕ}(hn0:2≤ n0)(c t:ℝ)(hc:0< c)(hc1:c< 1)
    (h:∀v:PairState n0→ℝ,t*pairNorm v≤ pairEnergy c v):
    ∀n:ℕ,n0≤ n→∀v:PairState n→ℝ,t*pairNorm v≤ pairEnergy c v:=by
  intro n hn
  induction n,hn using Nat.le_induction with
  | base=>exact h
  | succ n hn ih=>exact pair_lower_step (by omega) c t hc hc1 ih

#print axioms pair_lower_tail
end
end Pancake
