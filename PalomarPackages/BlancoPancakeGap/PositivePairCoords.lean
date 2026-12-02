module

public import PositivePairStar

@[expose] public section

-- These seven options govern style-only diagnostics, not kernel or axiom checking.
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unnecessarySimpa false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.style.haveILetI false
namespace Pancake
open scoped BigOperators
open Finset
noncomputable section
set_option maxHeartbeats 1500000

def pairVal {n:ℕ}(v:PairState n→ℝ)(a d:ℕ):ℝ :=
  if h:0< d∧a+ d< n then v (mkPair n a (a+ d) (by omega) h.2) else 0

theorem pairVal_pair {n:ℕ}(v:PairState n→ℝ)(p:PairState n):
    pairVal v p.a.val (pairGap p)=v p:=by
  have hp:=pair_lt p
  have hb:=p.b.isLt
  unfold pairGap pairVal
  rw [dite_eq_left (by omega)]
  congr 1
  apply pair_ext
  · rfl
  · change p.a.val+(p.b.val-p.a.val)=p.b.val
    omega

theorem pairVal_center {n:ℕ}(v:PairState n→ℝ)(p:PairState n):
    pairVal v 0 (pairGap p)=v (gapCenter p):=by
  have hp:=pair_lt p
  have hb:=p.b.isLt
  unfold pairVal
  rw [dite_eq_left (by unfold pairGap;omega)]
  congr 1
  apply pair_ext
  · rfl
  · simp [gapCenter,mkPair,PairState.b]

theorem pairVal_cross {n:ℕ}(v:PairState n→ℝ)(p:PairState n):
    pairVal v 0 (p.a.val+ pairGap p)=v (crossCenter p):=by
  have hp:=pair_lt p
  have hb:=p.b.isLt
  unfold pairGap pairVal
  rw [dite_eq_left (by omega)]
  congr 1
  apply pair_ext
  · rfl
  · change 0+(p.a.val+(p.b.val-p.a.val))=p.b.val
    omega

theorem sum_pair_coords {n:ℕ}{R:Type*}[AddCommMonoid R](F:ℕ→ℕ→R):
    ∑p:PairState n,F p.a.val (pairGap p)=∑d∈Ico 1 n,∑a∈range (n-d),F a d:=by
  rw [sum_sigma']
  apply Finset.sum_bij (fun p _=>(⟨pairGap p,p.a.val⟩:Sigma (fun _:ℕ=>ℕ)))
  · intro p _
    apply mem_sigma.mpr
    change pairGap p ∈ Ico 1 n ∧ p.a.val ∈ range (n-pairGap p)
    have hp:=pair_lt p
    have hb:=p.b.isLt
    unfold pairGap
    exact ⟨mem_Ico.mpr (by constructor<;>omega),mem_range.mpr (by omega)⟩
  · intro p _ q _ h
    have hd:=congrArg Sigma.fst h
    have ha:=congrArg (fun x:Sigma (fun _:ℕ=>ℕ)=>x.snd) h
    apply pair_ext
    · exact ha
    · change pairGap p=pairGap q at hd
      change p.a.val=q.a.val at ha
      have hp:=pair_lt p
      have hq:=pair_lt q
      unfold pairGap at hd
      omega
  · intro x hx
    obtain ⟨hd,ha⟩:=mem_sigma.mp hx
    obtain ⟨hd1,hdn⟩:=mem_Ico.mp hd
    have ha':=mem_range.mp ha
    let p:=mkPair n x.snd (x.snd+ x.fst) (by omega) (by omega)
    refine ⟨p,mem_univ _,?_⟩
    have hgap:pairGap p=x.fst:=by unfold p pairGap mkPair PairState.a PairState.b;dsimp;omega
    have haeq:p.a.val=x.snd:=rfl
    cases x
    simp [hgap,haeq]
  · intro p _
    rfl

theorem pairNorm_coords {n:ℕ}(v:PairState n→ℝ):
    pairNorm v=∑d∈Ico 1 n,∑a∈range (n-d),(pairVal v a d)^2:=by
  unfold pairNorm
  simp_rw [←pairVal_pair v]
  exact sum_pair_coords (fun a d=>(pairVal v a d)^2)

def boundaryBonus {n:ℕ}(v:PairState n→ℝ):ℝ :=
  ∑p:PairState n,if p.a.val=0 then (v p)^2 else 0

theorem bonus_coords {n:ℕ}(v:PairState n→ℝ):
    boundaryBonus v=∑d∈Ico 1 n,(pairVal v 0 d)^2:=by
  unfold boundaryBonus
  simp_rw [←pairVal_pair v]
  rw [sum_pair_coords (fun a d=>if a=0 then (pairVal v a d)^2 else 0)]
  apply sum_congr rfl
  intro d hd
  have hdn: d< n:=(mem_Ico.mp hd).2
  rw [sum_eq_single 0]
  · simp
  · intro a _ ha;simp [ha]
  · intro hh
    exfalso
    exact hh (mem_range.mpr (by omega))

theorem potential_coords {n:ℕ}(c:ℝ)(v:PairState n→ℝ):
    ∑p:PairState n,(1-c)*(pairGap p:ℝ)*(v p)^2=
      ∑d∈Ico 1 n,∑a∈range (n-d),(1-c)*(d:ℝ)*(pairVal v a d)^2:=by
  simp_rw [←pairVal_pair v]
  exact sum_pair_coords (fun a d=>(1-c)*(d:ℝ)*(pairVal v a d)^2)

theorem starSame_coords {n:ℕ}(v:PairState n→ℝ):
    starSame v=∑d∈Ico 1 n,∑a∈range (n-d),if 0< a then (pairVal v a d-pairVal v 0 d)^2 else 0:=by
  unfold starSame
  simp_rw [←pairVal_center v,←pairVal_pair v]
  exact sum_pair_coords (fun a d=>if 0< a then (pairVal v a d-pairVal v 0 d)^2 else 0)

theorem adjCross_coords {n:ℕ}(c:ℝ)(v:PairState n→ℝ):
    adjCross c v=∑d∈Ico 1 n,∑a∈range (n-d),if 0< a∧d=1 then
      c*(pairVal v a d-pairVal v 0 (a+ d))^2 else 0:=by
  unfold adjCross
  simp_rw [←pairVal_cross v,←pairVal_pair v]
  exact sum_pair_coords (fun a d=>if 0< a∧d=1 then c*(pairVal v a d-pairVal v 0 (a+ d))^2 else 0)

theorem starCross_coords {n:ℕ}(c:ℝ)(v:PairState n→ℝ):
    starCross c v=∑d∈Ico 1 n,∑a∈range (n-d),if 0< a then
      c*(pairVal v a d-pairVal v 0 (a+ d))^2 else 0:=by
  unfold starCross
  simp_rw [←pairVal_cross v,←pairVal_pair v]
  exact sum_pair_coords (fun a d=>if 0< a then c*(pairVal v a d-pairVal v 0 (a+ d))^2 else 0)

theorem sum_gap_split {R:Type*}[AddCommMonoid R](n:ℕ)(hn:2≤ n)(f:ℕ→R):
    ∑d∈Ico 1 n,f d=f 1+∑d∈Ico 2 n,f d:=by
  have he:Ico 1 n=insert 1 (Ico 2 n):=by ext d;simp;omega
  rw [he,sum_insert (by simp)]

theorem sum_row_split {R:Type*}[AddCommMonoid R](N:ℕ)(hN:0< N)(f:ℕ→R):
    ∑a∈range N,f a=f 0+∑a∈Ico 1 N,f a:=by
  have he:range N=insert 0 (Ico 1 N):=by ext a;simp;omega
  rw [he,sum_insert (by simp)]

theorem adjCross_reduce {n:ℕ}(hn:2≤ n)(c:ℝ)(v:PairState n→ℝ):
    adjCross c v=∑d∈Ico 2 n,c*(pairVal v (d-1) 1-pairVal v 0 d)^2:=by
  rw [adjCross_coords,sum_gap_split n hn]
  have hz:(∑d∈Ico 2 n,∑a∈range (n-d),if 0< a∧d=1 then
      c*(pairVal v a d-pairVal v 0 (a+ d))^2 else 0)=0:=by
    apply sum_eq_zero
    intro d hd
    have hd':2≤ d:=(mem_Ico.mp hd).1
    apply sum_eq_zero
    intro a _
    rw [ite_eq_right (by omega)]
  rw [hz,add_zero]
  have hsplit:=sum_row_split (n-1) (by omega) (fun a=>if 0< a∧1=1 then
      c*(pairVal v a 1-pairVal v 0 (a+ 1))^2 else 0)
  rw [hsplit]
  simp only [lt_irrefl, ite_false,zero_add,and_true]
  apply Finset.sum_bij (fun a _=>a+ 1)
  · intro a ha
    have h:=mem_Ico.mp ha
    exact mem_Ico.mpr (by constructor<;>omega)
  · intro a ha b hb he
    omega
  · intro d hd
    have h:=mem_Ico.mp hd
    exact ⟨d-1,mem_Ico.mpr (by constructor<;>omega),by omega⟩
  · intro a ha
    have h:=mem_Ico.mp ha
    rw [ite_eq_left (by omega),Nat.add_sub_cancel]

#print axioms sum_pair_coords
#print axioms adjCross_reduce
end
end Pancake
