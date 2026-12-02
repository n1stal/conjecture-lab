module
public import MomentStationaryData
public import MomentSupport

@[expose] public section
open Polynomial Finset
open scoped BigOperators
namespace WangMomentSharp
noncomputable section
variable {I:Type*}[Fintype I][DecidableEq I]

abbrev SquareIndex (x:I→ℝ) := ↥(nonzeroSquares x)

def squareIndex (x:I→ℝ)(i:I)(hn:x i≠0):SquareIndex x:=
  ⟨x i^2,(nonzeroSquares_mem x _).mpr ⟨i,hn,rfl⟩⟩

def squareRepIndex (x:I→ℝ)(j:SquareIndex x):I:=
  Classical.choose ((nonzeroSquares_mem x j.val).mp j.property)

def squareRep (x:I→ℝ)(j:SquareIndex x):ℝ:=x (squareRepIndex x j)

theorem squareRep_spec (x:I→ℝ)(j:SquareIndex x):
    squareRep x j≠0 ∧ (squareRep x j)^2=j.val:=
  Classical.choose_spec ((nonzeroSquares_mem x j.val).mp j.property)

def squareMult (x:I→ℝ)(j:SquareIndex x):ℕ:=(univ.filter fun i=>x i^2=j.val).card

theorem squareMult_pos (x:I→ℝ)(j:SquareIndex x):0<squareMult x j:=by
  apply card_pos.mpr
  exact ⟨squareRepIndex x j,by simp [show x (squareRepIndex x j)^2=j.val from (squareRep_spec x j).2]⟩

theorem squareIndex_value (x:I→ℝ)(heq:∀i j,x i≠0 → x j≠0 → x i^2=x j^2 → x i=x j)
    (i:I)(hn:x i≠0):squareRep x (squareIndex x i hn)=x i:=by
  let j:=squareIndex x i hn
  exact heq _ i (squareRep_spec x j).1 hn (squareRep_spec x j).2

/-- Exact finite fiber decomposition of any support-indexed sum. -/
theorem square_group_sum (x:I→ℝ)(F:SquareIndex x→ℝ):
    (∑i,if hn:x i≠0 then F (squareIndex x i hn) else 0)=
      ∑j,(squareMult x j:ℝ)*F j:=by
  classical
  have he(i:I):(if hn:x i≠0 then F (squareIndex x i hn) else 0)=
      ∑j:SquareIndex x,if x i^2=j.val then F j else 0:=by
    by_cases hn:x i≠0
    · rw [dite_eq_left hn,Finset.sum_eq_single (squareIndex x i hn)]
      · rw [ite_eq_left (show x i^2=(squareIndex x i hn).val from rfl)]
      · intro j hj hne
        rw [ite_eq_right (fun h=>hne (Subtype.ext h.symm))]
      · simp
    · have hh:x i=0:=not_not.mp hn
      rw [dite_eq_right hn]
      symm
      apply Finset.sum_eq_zero
      intro j hj
      rw [ite_eq_right]
      intro h
      rw [hh,zero_pow (by decide:2≠0),←(squareRep_spec x j).2] at h
      exact (squareRep_spec x j).1 (by nlinarith)
  simp_rw [he]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j hj
  rw [←Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,squareMult]

theorem square_group_fun (x:I→ℝ)(heq:∀i j,x i≠0 → x j≠0 → x i^2=x j^2 → x i=x j)
    (F:ℝ→ℝ)(hF:F 0=0):
    ∑i,F (x i)=∑j,(squareMult x j:ℝ)*F (squareRep x j):=by
  have hh(i:I):F (x i)=(if hn:x i≠0 then F (squareRep x (squareIndex x i hn)) else 0):=by
    split
    · rename_i hn
      rw [squareIndex_value x heq i hn]
    · rename_i hn
      rw [not_not.mp hn,hF]
  simp_rw [hh]
  exact square_group_sum x (fun j=>F (squareRep x j))

theorem squareMult_at_top {k:ℕ}{τ:I}{x:I→ℝ}{h:ℝ[X]}
    (D:MomentStationaryData k τ x h):
    squareMult x (squareIndex x τ (by linarith [D.top]))=1:=by
  classical
  unfold squareMult
  have hS:univ.filter (fun i:I=>x i^2=(squareIndex x τ (by linarith [D.top])).val)={τ}:=by
    apply Finset.ext
    intro i
    constructor
    · intro hi
      have he:x i^2=x τ^2:=(Finset.mem_filter.mp hi).2
      have hn:x i≠0:=by intro hz;rw[hz] at he;nlinarith [D.top]
      have hh:=D.distinctSquares i τ hn (by linarith [D.top]) he
      apply Finset.mem_singleton.mpr
      by_contra hne
      linarith [D.uniqueTop i hne]
    · intro hi
      have he:=Finset.mem_singleton.mp hi
      subst i
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,rfl⟩
  rw [hS,card_singleton]

theorem squareMult_at_min {k:ℕ}{τ:I}{x:I→ℝ}{h:ℝ[X]}
    (D:MomentStationaryData k τ x h)(σ:I)(hσ:x σ= -1):
    squareMult x (squareIndex x σ (by linarith))=minimumCount x:=by
  classical
  unfold squareMult minimumCount
  congr 1
  apply Finset.ext
  intro i
  constructor
  · intro hi
    have he:x i^2=x σ^2:=(Finset.mem_filter.mp hi).2
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _,?_⟩
    have hn:x i≠0:=by intro hz;rw[hz,hσ] at he;norm_num at he
    rw [D.distinctSquares i σ hn (by linarith) he,hσ]
  · intro hi
    have he:x i= -1:=(Finset.mem_filter.mp hi).2
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _,?_⟩
    change x i^2=x σ^2
    rw [he,hσ]

#print axioms square_group_sum
#print axioms square_group_fun
end
end WangMomentSharp
