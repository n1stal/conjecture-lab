import DenseFCRelative

/-! Source-only exact sharp uniform-weight FC threshold. The known BBE
two-thirds ambient theorem pays large fibres; actual relative Harris
pays every smaller fibre. No assumption on exterior cardinality. -/
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
namespace UCSizeStability.DenseFC
open Finset FalgasRavry Hered
open EcclesDimensionFree (weight IsLower)
open EcclesDimensionFree.Elem (W W_pow W_eq_colex)
open scoped BigOperators
noncomputable section
variable {α:Type*}[DecidableEq α][Fintype α]

theorem bbe_density_weight (J:Finset α) (D:Family α)
    (hD:UnionClosed D)(hS:support D J)
    (hhigh:2*2^J.card≤3*D.card) :
    J.card*D.card≤2*weight D := by
  classical
  let n:=J.card
  let M:=2^n
  let m:=D.card
  let b:=M-m
  let B:=J.powerset\D
  change 2*M≤3*m at hhigh
  change n*m≤2*weight D
  obtain ⟨hbcard,hbw⟩:=relative_complement_card_weight hS
  change B.card+m=M at hbcard
  change weight B+weight D=W M at hbw
  have hb:B.card=b:=by dsimp [b];omega
  have hW:2*W M=n*M:=W_pow n
  have hsplit:n*b+n*m=n*M:=by rw [←Nat.mul_add,show b+m=M by dsimp [b];omega]
  have hb3:3*b≤M:=by dsimp [b];omega
  have hroot:=UCSizeStability.complement_simplyRooted J hD
  have hrootB:weight B≤W B.card+B.card:=by
    have hL:=rootLoss_add hroot
    rw [←W_eq_colex] at hL
    change weight B+rootLoss B=W B.card+B.card at hL
    omega
  by_cases hn:2≤n
  · have hpow:2^(n-2+2)=M:=by rw [show n-2+2=n by omega]
    have hBth:=W_third_bound (n-2) b (by rw [hpow];exact hb3)
    rw [hb] at hrootB
    have hB:2*weight B≤n*b:=by
      have hnB:n*b=(n-2)*b+2*b:=by rw [←Nat.add_mul,show n-2+2=n by omega]
      omega
    omega
  · have hn01:n=0∨n=1:=by omega
    have hb0:b=0:=by
      rcases hn01 with h0|h1
      · have hM:M=1:=by dsimp [M];rw [h0,pow_zero]
        omega
      · have hM:M=2:=by dsimp [M];rw [h1,pow_one]
        omega
    have hBcard:B.card=0:=hb.trans hb0
    have hBe:B=∅:=Finset.card_eq_zero.mp hBcard
    have hB0:weight B=0:=by simp [hBe,weight]
    omega

/-- Every genuine absorbing fibre of a two-thirds dense UC pure core
has mean projected set size at least half the marked ground. -/
theorem stable_fibre_two_thirds (J:Finset α) (D C:Family α)
    (hD:UnionClosed D)(hS:support D J)(hC:UnionClosed C)(hCS:support C J)
    (hab:unionsInto D C D)(hden:2*2^J.card≤3*C.card) :
    J.card*D.card≤2*weight D := by
  classical
  by_cases hhi:2*2^J.card≤3*D.card
  · exact bbe_density_weight J D hD hS hhi
  by_cases hJ0:J.card=0
  · simp [hJ0]
  have hn:1≤J.card:=by omega
  let G:=D∪C
  have hG:UnionClosed G := by
    intro A hA B hB
    rcases Finset.mem_union.mp hA with ha|ha <;> rcases Finset.mem_union.mp hB with hb|hb
    · exact Finset.mem_union_left _ (hD _ ha _ hb)
    · exact Finset.mem_union_left _ (hab _ ha _ hb)
    · exact Finset.mem_union_left _ (by simpa [Finset.union_comm] using hab _ hb _ ha)
    · exact Finset.mem_union_right _ (hC _ ha _ hb)
  have hGS:support G J := by
    intro A hA
    rcases Finset.mem_union.mp hA with hh|hh
    · exact hS _ hh
    · exact hCS _ hh
  have hUp:upperIn G D := by
    refine ⟨Finset.subset_union_left,?_⟩
    intro A ha B hb hAB
    rcases Finset.mem_union.mp hb with hb|hb
    · exact hb
    · simpa only [Finset.union_eq_right.mpr hAB] using hab A ha B hb
  have hGden:2*2^J.card≤3*G.card :=
    hden.trans (Nat.mul_le_mul_left 3 (Finset.card_le_card Finset.subset_union_right))
  have hgap:=dense_relative_displacement hG hGS hUp hGden
  have hRise: J.card*D.card≤weight D+W D.card+(∑A∈D,relativeWidth G J A) :=
    (relative_rise_ledger hG hGS hUp).2
  have hW:2*W D.card≤(J.card-1)*D.card:=by
    apply W_third_bound (J.card-1) D.card
    have he:J.card-1+2=J.card+1:=by omega
    rw [he,pow_succ,Nat.mul_comm (2^J.card) 2]
    omega
  have hprod:(J.card-1)*D.card+D.card=J.card*D.card:=by
    calc
      _=(J.card-1)*D.card+1*D.card:=by simp
      _=(J.card-1+1)*D.card:=(Nat.add_mul _ _ _).symm
      _=_:=by rw [show J.card-1+1=J.card by omega]
  omega

/-- Literal sharp density criterion on a marked pure subcube. -/
theorem dense_two_thirds_weight (F:Family α) (J:Finset α) (hF:UnionClosed F)
    (hden:2*2^J.card≤3*(F∩J.powerset).card) :
    J.card*F.card≤2*(∑A∈F,(A∩J).card) := by
  let T:=traces F J
  have hCS:support (pureCore F J) J := fun A hA =>
    Finset.mem_powerset.mp (Finset.mem_inter.mp hA).2
  have h:=Finset.sum_le_sum (fun E (_:E∈T)=>stable_fibre_two_thirds J
    (fibre F J E) (pureCore F J) (fibre_uc hF J E) (fibre_support F J E)
    (pureCore_uc hF J) hCS (fibre_absorb hF J E) hden)
  rw [←Finset.mul_sum,←Finset.mul_sum] at h
  change J.card*(∑E∈traces F J,(fibre F J E).card)≤
    2*(∑E∈traces F J,weight (fibre F J E)) at h
  rwa [fibre_card_sum,fibre_weight_sum] at h

theorem dense_two_thirds_frankl (F:Family α)(J:Finset α)(hF:UnionClosed F)
    (hJ:J.Nonempty)(hden:2*2^J.card≤3*(F∩J.powerset).card) :
    ∃i∈J,F.card≤2*(F.filter (fun A=>i∈A)).card := by
  classical
  by_contra hn
  have hbad:∀i∈J,2*degree F i<F.card:=by
    intro i hi
    by_contra hh
    apply hn
    refine ⟨i,hi,?_⟩
    change F.card≤2*degree F i
    omega
  have hs:∑i∈J,2*degree F i < ∑_i∈J,F.card :=
    Finset.sum_lt_sum_of_nonempty hJ hbad
  rw [←Finset.mul_sum,projected_degree_sum] at hs
  have hconst:(∑_i∈J,F.card)=J.card*F.card:=by simp [Nat.nsmul_eq_mul]
  rw [hconst] at hs
  exact (Nat.not_lt_of_ge (dense_two_thirds_weight F J hF hden)) hs

#print axioms bbe_density_weight
#print axioms stable_fibre_two_thirds
#print axioms dense_two_thirds_weight
#print axioms dense_two_thirds_frankl
end
end UCSizeStability.DenseFC
