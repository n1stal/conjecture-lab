module
public import FaceWeighted
@[expose] public section
namespace LWWReal
open Finset Submodule Module Classical
open scoped BigOperators
noncomputable section
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
variable {E:Type*} [Fintype E] [DecidableEq E]

/-- Literal weakly nested subset expansion, with stage functions listed in reverse chronological order. -/
def literalWeights (A:Finset E)(bs:List (Finset E→ℤ)):ℤ :=
  ∑ C:ChainsWithin A bs.length,(-1:ℤ)^(∑ i:Fin bs.length,(C.val i).card)*
    ∏ i:Fin bs.length,bs.get i.rev (C.val i)

theorem literalWeights_cons (A:Finset E)(b:Finset E→ℤ)(bs:List (Finset E→ℤ)) :
    literalWeights A (b::bs) = ∑ B∈A.powerset,(-1:ℤ)^B.card*b B*literalWeights B bs := by
  unfold literalWeights
  change (∑ C:ChainsWithin A (bs.length+1),_) = _
  calc
    _ = ∑ p:Σ B:↥A.powerset,ChainsWithin B.val bs.length,
        (-1:ℤ)^(p.1.val.card)*b p.1.val*((-1:ℤ)^(∑ i:Fin bs.length,(p.2.val i).card)*∏ i:Fin bs.length,bs.get i.rev (p.2.val i)) := by
      apply Fintype.sum_equiv (chainLastEquiv A bs.length)
      intro C
      change (-1:ℤ)^(∑ i:Fin (bs.length+1),(C.val i).card)*(∏ i:Fin (bs.length+1),(b::bs).get i.rev (C.val i)) =
        (-1:ℤ)^((C.val (Fin.last bs.length)).card)*b (C.val (Fin.last bs.length))*
        ((-1:ℤ)^(∑ i:Fin bs.length,(C.val i.castSucc).card)*∏ i:Fin bs.length,bs.get i.rev (C.val i.castSucc))
      rw [Fin.sum_univ_castSucc,Fin.prod_univ_castSucc,pow_add,Fin.rev_last,List.get_cons_zero]
      have hg (i:Fin bs.length) : (b::bs).get i.castSucc.rev=bs.get i.rev := by
        rw [Fin.rev_castSucc]
        exact List.get_cons_succ
      simp_rw [hg]
      ring
    _ = _ := by
      rw [Fintype.sum_sigma]
      simp_rw [←mul_sum]
      change (∑ B ∈ A.powerset.attach,_) = _
      exact sum_attach A.powerset (fun B=> (-1:ℤ)^B.card*b B*∑ C:ChainsWithin B bs.length,(-1:ℤ)^(∑ i:Fin bs.length,(C.val i).card)*∏i:Fin bs.length,bs.get i.rev (C.val i))

theorem literalWeights_eq (A:Finset E)(bs:List (Finset E→ℤ)) :
    literalWeights A bs=evalWeights A bs := by
  induction bs generalizing A with
  | nil =>
    change literalChain (fun _=>1) A 0=1
    exact literalChain_zero _ _
  | cons b bs ih =>
    rw [literalWeights_cons,evalWeights,chainStage]
    simp_rw [ih]

def pairedRankWeights (M:Matroid E):List ℤ→List (Finset E→ℤ)
  | []=>[]
  | t::ts=>(fun B=>(-1:ℤ)^((M.eRk Set.univ).toNat-(M.eRk (B:Set E)).toNat))::
      (fun B=>(-t)^((M.eRk Set.univ).toNat-(M.eRk (B:Set E)).toNat))::
      pairedRankWeights M ts

def pairedLiteral (M:Matroid E)(ts:List ℤ):ℤ := literalWeights (univ:Finset E) (pairedRankWeights M ts)

variable {V:Type*} [AddCommGroup V] [Module ℝ V] [Module.Finite ℝ V]

theorem pairedRank_eq (M:Matroid E)(v:E→V)(h:Represents (F:=ℝ) M v)(ts:List ℤ) :
    pairedRankWeights M ts=pairedWeights (forms v) ⊤ ts := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    simp only [pairedRankWeights,pairedWeights,ih]
    congr 1
    · funext B
      exact (weight_rank M v h B).symm
    · congr 1
      funext B
      rw [dimWeight,zeroSpace_rank M v h B]

/-- Multivariate paired specialization of the actual nested subset expression. -/
theorem paired_characteristic_face_towers
    (M:Matroid E)(v:E→V)(h:Represents (F:=ℝ) M v)(ts:List ℤ) :
    pairedLiteral M ts = weightedTower (forms v) ⊤ (univ:Finset E) ts := by
  rw [pairedLiteral,pairedRank_eq M v h,literalWeights_eq,paired_eval]

#print axioms paired_characteristic_face_towers
end
end LWWReal
