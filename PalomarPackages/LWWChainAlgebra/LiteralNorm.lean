module
public import LiteralChains
@[expose] public section
namespace LWWAlgebra
open Finset Classical
open scoped BigOperators
noncomputable section
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
variable {E:Type*} [Fintype E] [DecidableEq E] [LinearOrder E]

def termR {R:Type*}[CommRing R](M:Matroid E)(B:Finset E)(t:R):R := (-1:R)^(B.card+rk M B)*t^rk M B

def evalR {R:Type*}[CommRing R](M:Matroid E)(A:Finset E):List R→R
  | []=>1
  | t::ts=>∑ B∈A.powerset,termR M B t*evalR M B ts

def literalNorm {R:Type*}[CommRing R](M:Matroid E)(A:Finset E)(ts:List R):R :=
  ∑ C:ChainsWithin A ts.length,∏ i:Fin ts.length,termR M (C.val i) (ts.get i.rev)

theorem literalNorm_nil {R:Type*}[CommRing R](M:Matroid E)(A:Finset E):
    literalNorm M A ([]:List R)=1 := by
  let C : ChainsWithin A 0 := ⟨fun i=>Fin.elim0 i,⟨fun i=>Fin.elim0 i,fun i=>Fin.elim0 i⟩⟩
  have h : Subsingleton (ChainsWithin A 0) := ⟨fun x y=>Subtype.ext (funext fun i=>Fin.elim0 i)⟩
  let := h
  unfold literalNorm
  simp only [List.length_nil,Fin.prod_univ_zero]
  rw [Finset.sum_eq_single C]
  · intro b _ hn; exact False.elim (hn (Subsingleton.elim _ _))
  · intro hn; exact False.elim (hn (mem_univ _))

theorem literalNorm_cons {R:Type*}[CommRing R](M:Matroid E)(A:Finset E)(t:R)(ts:List R):
    literalNorm M A (t::ts)=∑ B∈A.powerset,termR M B t*literalNorm M B ts := by
  unfold literalNorm
  change (∑ C:ChainsWithin A (ts.length+1),_) = _
  calc
    _ = ∑ p:Σ B:↥A.powerset,ChainsWithin B.val ts.length,
      termR M p.1.val t * ∏ i:Fin ts.length,termR M (p.2.val i) (ts.get i.rev) := by
      apply Fintype.sum_equiv (chainLastEquiv A ts.length)
      intro C
      change (∏ i:Fin (ts.length+1),termR M (C.val i) ((t::ts).get i.rev)) =
        termR M (C.val (Fin.last ts.length)) t * ∏ i:Fin ts.length,termR M (C.val i.castSucc) (ts.get i.rev)
      rw [Fin.prod_univ_castSucc,Fin.rev_last,List.get_cons_zero]
      have hg (i:Fin ts.length):(t::ts).get i.castSucc.rev=ts.get i.rev := by
        rw [Fin.rev_castSucc]
        exact List.get_cons_succ
      simp_rw [hg]
      exact mul_comm _ _
    _ = _ := by
      rw [Fintype.sum_sigma]
      simp_rw [←mul_sum]
      change (∑ B∈A.powerset.attach,_) = _
      exact sum_attach A.powerset (fun B=>termR M B t*∑ C:ChainsWithin B ts.length,∏ i:Fin ts.length,termR M (C.val i) (ts.get i.rev))

theorem literalNorm_eq_eval {R:Type*}[CommRing R](M:Matroid E)(A:Finset E)(ts:List R):
    literalNorm M A ts=evalR M A ts := by
  induction ts generalizing A with
  | nil=>rw [literalNorm_nil,evalR]
  | cons t ts ih=>rw [literalNorm_cons,evalR];simp_rw [ih]

theorem evalR_int (M:Matroid E)(A:Finset E)(ts:List ℤ):
    evalR M A ts=normEval M A ts := by
  induction ts generalizing A with
  | nil=>rfl
  | cons t ts ih=>
    simp only [evalR,normEval,ih,termR,term]

theorem map_evalR {R S:Type*}[CommRing R][CommRing S](f:R→+*S)
    (M:Matroid E)(A:Finset E)(ts:List R):
    f (evalR M A ts)=evalR M A (ts.map f) := by
  induction ts generalizing A with
  | nil=>simp [evalR]
  | cons t ts ih=>simp [evalR,termR,map_sum,map_mul,map_pow,ih]

theorem varList_map {R S:Type*}(f:R→S)(m:ℕ)(p q:Fin m→R)(odd:Bool)(t:R):
    (varList m p q odd t).map f = varList m (fun i=>f (p i)) (fun i=>f (q i)) odd (f t) := by
  induction m with
  | zero=>cases odd <;> rfl
  | succ m ih=>simp only [varList,List.map_cons,ih]

theorem hilbert_exact_literal (M:Matroid E)(U:Finset E)(m:ℕ)(odd:Bool)(hG:M.E=Set.univ)(hU:flat M U)
    (p q:Fin m→ℤ)(t:ℤ):
    hilbertEval M U m odd hG hU p q t=literalNorm M U (varList m p q odd t) := by
  rw [hilbert_eq_normalized,literalNorm_eq_eval,evalR_int]

#print axioms hilbert_exact_literal
end
end LWWAlgebra
