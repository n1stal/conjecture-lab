import DenseFCRising
import UCSizeRootMajority

/-! Actual uniform-weight Frankl-complete dense configurations and their
arbitrary external fibres. Source-only until the authorized strict replay. -/
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
namespace UCSizeStability.DenseFC
open Finset FalgasRavry Hered
open EcclesDimensionFree (weight IsLower)
open EcclesDimensionFree.Elem (W W_pow W_top W_eq_colex)
open scoped BigOperators
noncomputable section
variable {α : Type*} [DecidableEq α] [Fintype α]

/-- Every UC family in J stable under unions with the dense pure core C
has average size at least |J|/2. This includes low and high-density fibres. -/
theorem stable_fibre_weight (J:Finset α) (D C:Family α)
    (hD:UnionClosed D) (hS:support D J) (hC:UnionClosed C)
    (hab:unionsInto D C D) (hden:4*miss J.powerset C≤2^J.card) :
    J.card*D.card≤2*weight D := by
  classical
  let n:=J.card
  let M:=2^n
  let m:=D.card
  let U:=imageAt D J.toList
  let b:=M-m
  let d:=∑A∈D,relativeWidth D J A
  let H:=∑A∈D,(2^(relativeWidth D J A)-1)
  change n*m≤2*weight D
  by_cases hm:m=0
  · simp [hm]
  have hmp:0<m:=by omega
  have hmM:m≤M:=support_card_le hS
  have hU:=relative_up hS
  have hc:U.card=m:=Finset.card_image_of_injOn (tracked_injOn hD _)
  have hw:weight U=weight D+d:=rising_weight hD J
  have hHB:4*H≤M:=(Nat.mul_le_mul_left _ (box_budget hD hS hab)).trans hden
  have hds:d≤H:=Finset.sum_le_sum (fun A _=>width_ge (relativeWidth D J A))
  have hs:2*(shifted D J).card≤m:=shifted_budget hD hS hC hab hden
  by_cases hlow:2*m≤M
  · have hp:=low_payment D (relativeWidth D J) n hmp hlow hHB hs
    have hR:=reflected_weight_bound hD hS
    change n*m≤weight U+W m at hR
    change 2*W m+2*d≤n*m at hp
    omega
  by_cases hhigh:2*M≤3*m
  · let B:=J.powerset\D
    obtain ⟨hbcard,hbw⟩:=relative_complement_card_weight hS
    change B.card+m=M at hbcard
    change weight B+weight D=W M at hbw
    have hb:B.card=b:=by dsimp [b];omega
    have hW : 2*W M=n*M:=W_pow n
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
  -- Middle band: the complement of the risen family is hereditary.
  have hn:2≤n:=by
    by_contra hn'
    have h01:n=0∨n=1:=by omega
    rcases h01 with h0|h1
    · have hM:M=1:=by dsimp [M];rw [h0,pow_zero]
      omega
    · have hM:M=2:=by dsimp [M];rw [h1,pow_one]
      omega
  let P:=2^(n-2)
  have hM:M=4*P:=pow_quarter n hn
  have hbP:P≤b:=by dsimp [b];omega
  have hb2:b≤2*P:=by dsimp [b];omega
  let B:=J.powerset\U
  obtain ⟨hbcard,hbw⟩:=relative_complement_card_weight hU.1
  change B.card+U.card=M at hbcard
  rw [hc] at hbcard
  change weight B+weight U=W M at hbw
  have hb:B.card=b:=by dsimp [b];omega
  have hB:=lower_weight_bound (relative_complement_lower hU)
  change weight B≤W B.card at hB
  rw [hb] at hB
  have hmid:=middle_margin n b hn hbP hb2
  change 2*W b+2*P≤n*b at hmid
  have hsplit:n*b+n*m=n*M:=by rw [←Nat.mul_add,show b+m=M by dsimp [b];omega]
  have hW:2*W M=n*M:=W_pow n
  have hpay:2*d≤2*P:=by omega
  have hBpay : 2*weight B+2*P≤n*b :=
    (Nat.add_le_add_right (Nat.mul_le_mul_left 2 hB) _).trans hmid
  have hledger : 2*weight B+2*weight D+2*d=n*b+n*m := by
    rw [hsplit,←hW,←hbw,hw]
    ring
  omega

def pureCore (F:Family α) (J:Finset α) : Family α := F∩J.powerset

def exteriorRows (F:Family α) (J E:Finset α) : Family α :=
  F.filter (fun A=>A\J=E)

def fibre (F:Family α) (J E:Finset α) : Family α :=
  (exteriorRows F J E).image (fun A=>A∩J)

def traces (F:Family α) (J:Finset α) : Family α :=
  F.image (fun A=>A\J)

theorem pureCore_uc {F:Family α} (hF:UnionClosed F) (J:Finset α) :
    UnionClosed (pureCore F J) := by
  intro A hA B hB
  obtain ⟨hAF,hAs⟩:=Finset.mem_inter.mp hA
  obtain ⟨hBF,hBs⟩:=Finset.mem_inter.mp hB
  exact Finset.mem_inter.mpr ⟨hF _ hAF _ hBF,
    Finset.mem_powerset.mpr (Finset.union_subset (Finset.mem_powerset.mp hAs) (Finset.mem_powerset.mp hBs))⟩

theorem fibre_support (F:Family α) (J E:Finset α) : support (fibre F J E) J := by
  intro A hA
  obtain ⟨X,hX,rfl⟩:=Finset.mem_image.mp hA
  exact Finset.inter_subset_right

private theorem exterior_union (A B J:Finset α) :
    (A∪B)\J=(A\J)∪(B\J) := by
  ext x
  simp only [Finset.mem_sdiff,Finset.mem_union]
  tauto

private theorem projected_union (A B J:Finset α) :
    (A∪B)∩J=(A∩J)∪(B∩J) := by
  ext x
  simp only [Finset.mem_inter,Finset.mem_union]
  tauto

theorem fibre_uc {F:Family α} (hF:UnionClosed F) (J E:Finset α) :
    UnionClosed (fibre F J E) := by
  intro A hA B hB
  obtain ⟨X,hX,rfl⟩:=Finset.mem_image.mp hA
  obtain ⟨Y,hY,rfl⟩:=Finset.mem_image.mp hB
  obtain ⟨hXF,hXE⟩:=Finset.mem_filter.mp hX
  obtain ⟨hYF,hYE⟩:=Finset.mem_filter.mp hY
  refine Finset.mem_image.mpr ⟨X∪Y,Finset.mem_filter.mpr ⟨hF _ hXF _ hYF,?_⟩,projected_union X Y J⟩
  rw [exterior_union,hXE,hYE,Finset.union_self]

theorem fibre_absorb {F:Family α} (hF:UnionClosed F) (J E:Finset α) :
    unionsInto (fibre F J E) (pureCore F J) (fibre F J E) := by
  intro X hX A hA
  obtain ⟨B,hB,rfl⟩:=Finset.mem_image.mp hX
  obtain ⟨hBF,hBE⟩:=Finset.mem_filter.mp hB
  obtain ⟨hAF,hAs⟩:=Finset.mem_inter.mp hA
  have hAJ:A⊆J:=Finset.mem_powerset.mp hAs
  refine Finset.mem_image.mpr ⟨B∪A,Finset.mem_filter.mpr ⟨hF _ hBF _ hAF,?_⟩,?_⟩
  · rw [exterior_union,hBE,Finset.sdiff_eq_empty_iff_subset.mpr hAJ,Finset.union_empty]
  · rw [projected_union,Finset.inter_eq_left.mpr hAJ]

theorem exterior_injective (F:Family α) (J E:Finset α) :
    Set.InjOn (fun A:Finset α=>A∩J) (↑(exteriorRows F J E):Set (Finset α)) := by
  intro X hX Y hY he
  change X∩J=Y∩J at he
  have hXE: X\J=E:=(Finset.mem_filter.mp hX).2
  have hYE: Y\J=E:=(Finset.mem_filter.mp hY).2
  ext x
  by_cases hj:x∈J
  · constructor
    · intro hx
      have hxJ:x∈X∩J:=Finset.mem_inter.mpr ⟨hx,hj⟩
      rw [he] at hxJ
      exact (Finset.mem_inter.mp hxJ).1
    · intro hy
      have hyJ:x∈Y∩J:=Finset.mem_inter.mpr ⟨hy,hj⟩
      rw [←he] at hyJ
      exact (Finset.mem_inter.mp hyJ).1
  · constructor
    · intro hx
      have hxE:x∈X\J:=Finset.mem_sdiff.mpr ⟨hx,hj⟩
      rw [hXE,←hYE] at hxE
      exact (Finset.mem_sdiff.mp hxE).1
    · intro hy
      have hyE:x∈Y\J:=Finset.mem_sdiff.mpr ⟨hy,hj⟩
      rw [hYE,←hXE] at hyE
      exact (Finset.mem_sdiff.mp hyE).1

theorem fibre_card (F:Family α) (J E:Finset α) :
    (fibre F J E).card=(exteriorRows F J E).card :=
  Finset.card_image_of_injOn (exterior_injective F J E)

theorem fibre_weight (F:Family α) (J E:Finset α) :
    weight (fibre F J E)=∑A∈exteriorRows F J E,(A∩J).card := by
  unfold fibre weight
  rw [Finset.sum_image (fun A hA B hB he=>exterior_injective F J E hA hB he)]

theorem traces_partition (F:Family α) (J:Finset α) :
    (traces F J).biUnion (exteriorRows F J)=F := by
  ext X
  constructor
  · intro h
    obtain ⟨E,_,hX⟩:=Finset.mem_biUnion.mp h
    exact (Finset.mem_filter.mp hX).1
  · intro h
    exact Finset.mem_biUnion.mpr ⟨X\J,Finset.mem_image.mpr ⟨X,h,rfl⟩,Finset.mem_filter.mpr ⟨h,rfl⟩⟩

theorem traces_disjoint (F:Family α) (J:Finset α) :
    (↑(traces F J):Set (Finset α)).PairwiseDisjoint (exteriorRows F J) := by
  intro E hE K hK hne
  apply Finset.disjoint_left.mpr
  intro A hA hB
  exact hne ((Finset.mem_filter.mp hA).2.symm.trans (Finset.mem_filter.mp hB).2)

theorem fibre_card_sum (F:Family α) (J:Finset α) :
    (∑E∈traces F J,(fibre F J E).card)=F.card := by
  have h:=Finset.card_biUnion (traces_disjoint F J)
  rw [traces_partition] at h
  rw [h]
  apply Finset.sum_congr rfl
  intro E _
  exact fibre_card F J E

theorem fibre_weight_sum (F:Family α) (J:Finset α) :
    (∑E∈traces F J,weight (fibre F J E))=∑A∈F,(A∩J).card := by
  calc
    _=∑E∈traces F J,∑A∈exteriorRows F J E,(A∩J).card:=by
      apply Finset.sum_congr rfl
      intro E _
      exact fibre_weight F J E
    _=∑A∈(traces F J).biUnion (exteriorRows F J),(A∩J).card:=
      (Finset.sum_biUnion (traces_disjoint F J)).symm
    _=_:=by rw [traces_partition]

/-- Dense pure-cube configuration, with arbitrary exterior coordinates.
The conclusion is exactly the uniform weighted Poonen condition. -/
theorem dense_pure_cube_weight (F:Family α) (J:Finset α) (hF:UnionClosed F)
    (hden:4*miss J.powerset (pureCore F J)≤2^J.card) :
    J.card*F.card≤2*(∑A∈F,(A∩J).card) := by
  let T:=traces F J
  have h:=Finset.sum_le_sum (fun E (_:E∈T)=>stable_fibre_weight J
    (fibre F J E) (pureCore F J) (fibre_uc hF J E) (fibre_support F J E)
    (pureCore_uc hF J) (fibre_absorb hF J E) hden)
  rw [←Finset.mul_sum,←Finset.mul_sum] at h
  change J.card*(∑E∈traces F J,(fibre F J E).card)≤
    2*(∑E∈traces F J,weight (fibre F J E)) at h
  rwa [fibre_card_sum,fibre_weight_sum] at h

theorem projected_degree_sum (F:Family α) (J:Finset α) :
    (∑i∈J,degree F i)=∑A∈F,(A∩J).card := by
  classical
  unfold degree
  simp only [Finset.card_filter]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro A _
  rw [←Finset.card_filter]
  have he:J.filter (fun i=>i∈A)=A∩J:=by ext i;simp [and_comm]
  rw [he]

/-- Exact half-frequency on the marked support: no restriction on outside
trace multiplicities and no replacement of the family by its projection. -/
theorem dense_pure_cube_frankl (F:Family α) (J:Finset α) (hF:UnionClosed F)
    (hJ:J.Nonempty) (hden:4*miss J.powerset (pureCore F J)≤2^J.card) :
    ∃i∈J,F.card≤2*degree F i := by
  classical
  by_contra hn
  have hbad:∀i∈J,2*degree F i<F.card:=by
    intro i hi
    by_contra hh
    exact hn ⟨i,hi,by omega⟩
  have hs:∑i∈J,2*degree F i < ∑_i∈J,F.card :=
    Finset.sum_lt_sum_of_nonempty hJ hbad
  rw [←Finset.mul_sum,projected_degree_sum] at hs
  have hconst:(∑_i∈J,F.card)=J.card*F.card:=by simp [Nat.nsmul_eq_mul]
  rw [hconst] at hs
  exact (Nat.not_lt_of_ge (dense_pure_cube_weight F J hF hden)) hs

#print axioms stable_fibre_weight
#print axioms dense_pure_cube_weight
#print axioms dense_pure_cube_frankl
end
end UCSizeStability.DenseFC
