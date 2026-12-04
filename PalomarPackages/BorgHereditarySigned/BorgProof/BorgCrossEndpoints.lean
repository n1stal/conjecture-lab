module

public import BorgProof.BorgCrossPair
public import BorgProof.BorgCrossTensor
public import Mathlib.Tactic.Ring.Basic
public import Mathlib.Tactic.Push

@[expose] public section

/-! Source-only grouped literal Borg endpoints. The all-k sum dichotomy uses
Chvátal's bound on the actual hereditary square D×D. The all-k product uses
the two-family spectral theorem. No numerical case or rank restriction. -/
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
namespace BorgCross
open Finset
open scoped BigOperators
noncomputable section
variable {α β : Type*} [DecidableEq α] [Fintype α] [DecidableEq β] [Fintype β]

def Crosswise (A:β→Family α) : Prop := ∀ i j, i≠j → Cross (A i) (A j)

private theorem prod_le_pow (S:Finset β) (f:β→ℕ) (m:ℕ) (h:∀i∈S,f i≤m) :
    (∏i∈S,f i)≤m^S.card := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S hi ih =>
    rw [Finset.prod_insert hi,Finset.card_insert_of_notMem hi,pow_succ]
    have hS : ∀j∈S,f j≤m := fun j hj=>h _ (Finset.mem_insert_of_mem hj)
    rw [Nat.mul_comm (m^S.card) m]
    exact Nat.mul_le_mul (h i (Finset.mem_insert_self _ _)) (ih hS)

/-- Borg Conjecture 3.5 for every number of cross-intersecting subfamilies
at least two. No distinctness or nonemptiness of the subfamilies is assumed. -/
theorem product_bound (D:Family α) (hD:Hereditary D) (A:β→Family α)
    (hA:∀i,A i⊆D) (hC:Crosswise A) (hk:2≤Fintype.card β) :
    (∏i:β,(A i).card)≤(M D)^Fintype.card β := by
  classical
  by_cases hall : ∀ i:β,(A i).card≤M D
  · simpa only [Finset.card_univ] using prod_le_pow (univ:Finset β) (fun i=>(A i).card) (M D) (fun i _=>hall i)
  · push Not at hall
    obtain ⟨i,hi⟩:=hall
    have hc (j:β) (hj:j≠i) : (A j).card≤M D := by
      by_contra! hbad
      have hpair:=pair_product D (A i) (A j) hD (hA i) (hA j) (hC i j hj.symm)
      have hs: (M D+1)*(M D+1)≤(A i).card*(A j).card :=
        Nat.mul_le_mul (by omega) (by omega)
      have he : (M D+1)*(M D+1)=(M D)^2+2*M D+1 := by ring
      omega
    let S:Finset β:=univ.erase i
    have hSc:S.card=Fintype.card β-1 := by
      change (univ.erase i).card=Fintype.card β-1
      rw [Finset.card_erase_of_mem (Finset.mem_univ i),Finset.card_univ]
    obtain ⟨j,hj⟩:=Finset.card_pos.mp (by omega : 0<S.card)
    have hji:j≠i := (Finset.mem_erase.mp hj).1
    let R:=S.erase j
    have hRc:R.card+2=Fintype.card β := by
      change (S.erase j).card+2=Fintype.card β
      rw [Finset.card_erase_of_mem hj]
      omega
    have hpow:=prod_le_pow R (fun q=>(A q).card) (M D)
      (fun q hq=>hc q (Finset.mem_erase.mp ((Finset.mem_erase.mp hq).2)).1)
    have hp:=pair_product D (A i) (A j) hD (hA i) (hA j) (hC i j hji.symm)
    have hsplit1 :
        (A i).card*(∏q∈S,(A q).card)=(∏q:β,(A q).card) :=
      Finset.mul_prod_erase (univ:Finset β) (fun q=>(A q).card) (Finset.mem_univ i)
    have hsplit2 : (A j).card*(∏q∈R,(A q).card)=(∏q∈S,(A q).card) :=
      Finset.mul_prod_erase S (fun q=>(A q).card) hj
    calc
      (∏q:β,(A q).card)=(A i).card*((A j).card*(∏q∈R,(A q).card)) := by rw [hsplit2,hsplit1]
      _=((A i).card*(A j).card)*(∏q∈R,(A q).card) := (Nat.mul_assoc _ _ _).symm
      _≤(M D)^2*(M D)^R.card := Nat.mul_le_mul hp hpow
      _=(M D)^Fintype.card β := by rw [←pow_add,show 2+R.card=Fintype.card β by omega]

def usedRows (A:β→Family α) : Family α := univ.biUnion A

def commonCore (U:Family α) : Family α := by
  classical
  exact U.filter (fun X=>∀Y∈U,(X∩Y).Nonempty)

def otherCore (U:Family α) : Family α := U\commonCore U

def multiplicity (A:β→Family α) (X:Finset α) : ℕ :=
  (univ.filter (fun i:β=>X∈A i)).card

theorem used_subset {A:β→Family α} (D:Family α) (hA:∀i,A i⊆D) :
    usedRows A⊆D := by
  intro X hX
  obtain ⟨i,_,hi⟩:=Finset.mem_biUnion.mp hX
  exact hA i hi

theorem into_used (A:β→Family α) (i:β) : A i⊆usedRows A := by
  intro X hX
  exact Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,hX⟩

theorem core_subset (U:Family α) : commonCore U⊆U := by
  classical
  exact Finset.filter_subset _ _
theorem other_subset (U:Family α) : otherCore U⊆U := Finset.sdiff_subset

theorem core_cross {U V:Family α} (hV:V⊆U) : Cross (commonCore U) V := by
  classical
  intro X hX Y hY
  exact (Finset.mem_filter.mp hX).2 _ (hV hY)

theorem sum_card_eq_multiplicity (A:β→Family α) :
    (∑i:β,(A i).card)=∑X∈usedRows A,multiplicity A X := by
  unfold multiplicity
  have he (i:β) : (usedRows A).filter (fun X=>X∈A i)=A i := by
    ext X
    exact ⟨fun h=>(Finset.mem_filter.mp h).2,fun h=>Finset.mem_filter.mpr ⟨into_used A i h,h⟩⟩
  calc
    (∑i:β,(A i).card)=∑ i:β,((usedRows A).filter (fun X=>X∈A i)).card := by
      apply Finset.sum_congr rfl
      intro i _
      rw [he]
    _=∑i:β,∑X∈usedRows A,if X∈A i then 1 else 0 := by
      simp only [Finset.card_filter]
    _=∑X∈usedRows A,∑i:β,if X∈A i then 1 else 0 := Finset.sum_comm
    _=∑X∈usedRows A,(univ.filter (fun i:β=>X∈A i)).card := by
      simp only [Finset.card_filter]

theorem multiplicity_le_k (A:β→Family α) (X:Finset α) :
    multiplicity A X≤Fintype.card β := by
  unfold multiplicity
  exact (Finset.card_filter_le _ _).trans_eq Finset.card_univ

theorem other_multiplicity_le_one (A:β→Family α) (hC:Crosswise A)
    {X:Finset α} (hX:X∈otherCore (usedRows A)) : multiplicity A X≤1 := by
  classical
  obtain ⟨hXu,hXi⟩:=Finset.mem_sdiff.mp hX
  have hex : ∃Y∈usedRows A, ¬(X∩Y).Nonempty := by
    by_contra hn
    apply hXi
    refine Finset.mem_filter.mpr ⟨hXu,?_⟩
    intro Y hY
    by_contra hy
    exact hn ⟨Y,hY,hy⟩
  obtain ⟨Y,hYu,hdis⟩:=hex
  obtain ⟨j,_,hYj⟩:=Finset.mem_biUnion.mp hYu
  have hsub : (univ.filter (fun i:β=>X∈A i))⊆({j}:Finset β) := by
    intro i hi
    have hXi':X∈A i := (Finset.mem_filter.mp hi).2
    have he : i=j := by by_contra hn;exact hdis (hC i j hn X hXi' Y hYj)
    exact Finset.mem_singleton.mpr he
  simpa only [multiplicity,Finset.card_singleton] using Finset.card_le_card hsub

theorem multiplicity_bound (A:β→Family α) (hC:Crosswise A) :
    (∑i:β,(A i).card)≤Fintype.card β*(commonCore (usedRows A)).card+
      (otherCore (usedRows A)).card := by
  classical
  let U:=usedRows A
  let I:=commonCore U
  let B:=otherCore U
  rw [sum_card_eq_multiplicity]
  have hsum : (∑X∈B,multiplicity A X)+(∑X∈I,multiplicity A X)=
      ∑X∈U,multiplicity A X := Finset.sum_sdiff (core_subset U)
  have hi : (∑X∈I,multiplicity A X)≤Fintype.card β*I.card := by
    calc
      _≤∑ _X∈I,Fintype.card β := Finset.sum_le_sum (fun X _=>multiplicity_le_k A X)
      _=_ := by simp [Nat.mul_comm]
  have hb : (∑X∈B,multiplicity A X)≤B.card := by
    calc
      _≤∑ _X∈B,1 := Finset.sum_le_sum (fun _ hX=>other_multiplicity_le_one A hC hX)
      _=_ := by simp
  change (∑X∈U,multiplicity A X)≤Fintype.card β*I.card+B.card
  omega

/-- The complete core-versus-other tradeoff, via an actual auxiliary copy of
the same downset. This eliminates any rational approximation/tensor limit. -/
theorem core_tradeoff (D U:Family α) (hD:Hereditary D) (hU:U⊆D) :
    D.card*(commonCore U).card+M D*(otherCore U).card≤D.card*M D := by
  classical
  let I:=commonCore U
  let B:=otherCore U
  by_cases ha:Nonempty α
  · obtain ⟨x,hx⟩:=exists_largest_star D ha
    let S:=star D x
    let X:=tensor I D
    let Y:=tensor B S
    let Z:=X∪Y
    have hsubI:I⊆D := (core_subset U).trans hU
    have hsubB:B⊆D := (other_subset U).trans hU
    have hZ : Z⊆tensor D D := Finset.union_subset
      (tensor_mono hsubI Subset.rfl) (tensor_mono hsubB (star_subset D x))
    have hXY : Disjoint X Y := by
      apply Finset.disjoint_left.mpr
      intro T hT hT'
      have hi: leftPart T∈I := (mem_tensor.mp hT).1
      have hb:leftPart T∈B := (mem_tensor.mp hT').1
      exact (Finset.mem_sdiff.mp hb).2 hi
    have hII : Cross I I := core_cross (core_subset U)
    have hIB : Cross I B := core_cross (other_subset U)
    have hXX:Cross X X := cross_tensor_left hII
    have hYY:Cross Y Y := cross_tensor_right (cross_star D x)
    have hXYcross:Cross X Y := cross_tensor_left hIB
    have hZZ:Cross Z Z := by
      intro T hT V hV
      rcases Finset.mem_union.mp hT with ht|ht <;> rcases Finset.mem_union.mp hV with hv|hv
      · exact hXX _ ht _ hv
      · exact hXYcross _ ht _ hv
      · exact cross_symm hXYcross _ ht _ hv
      · exact hYY _ ht _ hv
    have hZbound:Z.card≤M D*D.card :=
      (intersecting_card_le (tensor D D) Z (tensor_hereditary hD hD) hZ hZZ).trans (M_tensor_self_le D)
    have hcard:Z.card=I.card*D.card+B.card*(M D) := by
      change (X∪Y).card=_
      rw [Finset.card_union_of_disjoint hXY]
      change (tensor I D).card+(tensor B S).card=_
      rw [tensor_card,tensor_card]
      change I.card*D.card+B.card*(star D x).card=_
      rw [hx]
    rw [hcard] at hZbound
    simpa only [Nat.mul_comm] using hZbound
  · have hI:I=∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro T ht
      have htU: T∈U := core_subset U ht
      obtain ⟨x,_⟩:=(Finset.mem_filter.mp ht).2 T htU
      exact ha ⟨x⟩
    have hM:M D=0 := by
      apply Nat.eq_zero_of_le_zero
      unfold M
      apply Finset.sup_le_iff.mpr
      intro x _
      exact (ha ⟨x⟩).elim
    change D.card*I.card+M D*B.card≤D.card*M D
    simp [hI,hM]

private theorem sum_max_arith (m M a b k:ℕ) (hm:0<m) (hb:b≤m)
    (h:m*a+M*b≤m*M) : k*a+b≤max (k*M) m := by
  by_cases hM:M=0
  · have ha:m*a≤m*0 := by simpa [hM] using h
    have h0:a=0 := Nat.eq_zero_of_le_zero (Nat.le_of_mul_le_mul_left ha (by omega))
    simp [h0,hM,hb]
  by_cases hp:m≤k*M
  · have hh: m*(k*a+b)≤m*(k*M) := by
      calc
        m*(k*a+b)=k*(m*a)+m*b := by ring
        _≤k*(m*a)+(k*M)*b := Nat.add_le_add_left (Nat.mul_le_mul_right b hp) _
        _=k*(m*a+M*b) := by ring
        _≤k*(m*M) := Nat.mul_le_mul_left _ h
        _=m*(k*M) := by ring
    exact (Nat.le_of_mul_le_mul_left hh (by omega)).trans (le_max_left _ _)
  · have hp':k*M≤m := by omega
    have hh:M*(k*a+b)≤M*m := by
      calc
        M*(k*a+b)=(k*M)*a+M*b := by ring
        _≤m*a+M*b := Nat.add_le_add_right (Nat.mul_le_mul_right a hp') _
        _≤m*M := h
        _=M*m := Nat.mul_comm _ _
    exact (Nat.le_of_mul_le_mul_left hh (by omega)).trans (le_max_right _ _)

/-- Borg Conjecture 3.2: exact maximum-sum dichotomy, for every finite number
of families. For an empty index type the inequality is still true. -/
theorem sum_bound (D:Family α) (hD:Hereditary D) (A:β→Family α)
    (hA:∀i,A i⊆D) (hC:Crosswise A) :
    (∑i:β,(A i).card)≤max (Fintype.card β*M D) D.card := by
  classical
  let U:=usedRows A
  let I:=commonCore U
  let B:=otherCore U
  have hU:U⊆D := used_subset D hA
  have hI:I.card≤D.card := Finset.card_le_card ((core_subset U).trans hU)
  have hB:B.card≤D.card := Finset.card_le_card ((other_subset U).trans hU)
  have htrade:=core_tradeoff D U hD hU
  have hmult:=multiplicity_bound A hC
  change D.card*I.card+M D*B.card≤D.card*M D at htrade
  change (∑i:β,(A i).card)≤Fintype.card β*I.card+B.card at hmult
  by_cases hm:D.card=0
  · have hi:I.card=0 := by omega
    have hb:B.card=0 := by omega
    simp only [hi,hb,Nat.mul_zero,Nat.add_zero] at hmult
    exact hmult.trans (Nat.zero_le _)
  · exact hmult.trans (sum_max_arith D.card (M D) I.card B.card (Fintype.card β) (by omega) hB htrade)


theorem nonempty_row_largest_star_pos (D:Family α) (hn:∃A∈D,A.Nonempty) :
    0<M D := by
  obtain ⟨A,hA,x,hx⟩:=hn
  have hs: (star D x).Nonempty := ⟨A,Finset.mem_filter.mpr ⟨hA,hx⟩⟩
  exact (Finset.card_pos.mpr hs).trans_le (star_card_le D x)

theorem card_le_stars (D:Family α) :
    D.card≤1+Fintype.card α*M D := by
  classical
  have hsub : D\({∅}:Family α)⊆univ.biUnion (star D) := by
    intro A hA
    obtain ⟨hm,hn⟩:=Finset.mem_sdiff.mp hA
    have hne:A.Nonempty := Finset.nonempty_iff_ne_empty.mpr
      (fun e=>hn (Finset.mem_singleton.mpr e))
    obtain ⟨x,hx⟩:=hne
    exact Finset.mem_biUnion.mpr ⟨x,Finset.mem_univ _,Finset.mem_filter.mpr ⟨hm,hx⟩⟩
  have hsum : (univ.biUnion (star D)).card≤Fintype.card α*M D := by
    calc
      _≤∑x:α,(star D x).card := Finset.card_biUnion_le
      _≤∑_x:α,M D := Finset.sum_le_sum (fun x _=>star_card_le D x)
      _=_ := by simp [Nat.nsmul_eq_mul]
  have hcard := (Finset.card_le_card hsub).trans hsum
  have hrest := Finset.card_sdiff_add_card_inter D ({∅}:Family α)
  have hi : (D∩({∅}:Family α)).card≤1 := by
    simpa only [Finset.card_singleton] using
      Finset.card_le_card (show D∩({∅}:Family α)⊆{∅} from Finset.inter_subset_right)
  omega

/-- Borg Conjecture 3.1 (the stated threshold k≥n+1). -/
theorem sum_large_k (D:Family α) (hD:Hereditary D)
    (hn:∃A∈D,A.Nonempty) (A:β→Family α) (hA:∀i,A i⊆D)
    (hC:Crosswise A) (hk:Fintype.card α+1≤Fintype.card β) :
    (∑i:β,(A i).card)≤Fintype.card β*M D := by
  have hm:=nonempty_row_largest_star_pos D hn
  have hcard:=card_le_stars D
  have hp:=Nat.mul_le_mul_right (M D) hk
  rw [Nat.add_mul,Nat.one_mul] at hp
  have hle:D.card≤Fintype.card β*M D := by omega
  simpa only [max_eq_left hle] using sum_bound D hD A hA hC

theorem nontrivial_row {D:Family α} (hn:D.Nonempty) (hn':D≠{∅}) :
    ∃A∈D,A.Nonempty := by
  by_contra h
  have hs : D⊆({∅}:Family α) := by
    intro A hA
    have hA0 : ¬A.Nonempty := fun hh=>h ⟨A,hA,hh⟩
    exact Finset.mem_singleton.mpr (Finset.not_nonempty_iff_eq_empty.mp hA0)
  obtain ⟨A,hA⟩:=hn
  have he:A=∅ := Finset.mem_singleton.mp (hs hA)
  have ht:({∅}:Family α)⊆D := by
    intro X hX
    have he':X=∅:=Finset.mem_singleton.mp hX
    exact he'.symm ▸ (he ▸ hA)
  exact hn' (Finset.Subset.antisymm hs ht)

theorem sum_large_k_original (D:Family α) (hD:Hereditary D)
    (hn:D.Nonempty) (hn':D≠{∅}) (A:β→Family α) (hA:∀i,A i⊆D)
    (hC:Crosswise A) (hk:Fintype.card α+1≤Fintype.card β) :
    (∑i:β,(A i).card)≤Fintype.card β*M D :=
  sum_large_k D hD (nontrivial_row hn hn') A hA hC hk

/-- The largest star gives an actual extremizing collection, not only
a numerical upper bound. -/
theorem star_attains (D:Family α) (hn:Nonempty α) :
    ∃ A:β→Family α, (∀i,A i⊆D) ∧ Crosswise A ∧
      (∏i:β,(A i).card)=(M D)^Fintype.card β ∧
      (∑i:β,(A i).card)=Fintype.card β*M D := by
  classical
  obtain ⟨x,hx⟩:=exists_largest_star D hn
  refine ⟨fun _=>star D x,fun _=>star_subset D x,fun _ _ _=>cross_star D x,?_,?_⟩
  · simp [hx]
  · simp [hx,Nat.nsmul_eq_mul]

theorem full_and_empty_attains (D:Family α) (hn:Nonempty β) :
    ∃ A:β→Family α, (∀i,A i⊆D) ∧ Crosswise A ∧
      (∑i:β,(A i).card)=D.card := by
  classical
  obtain ⟨i⟩:=hn
  let A:β→Family α:=fun j=>if j=i then D else ∅
  have hsub : ∀j,A j⊆D := by
    intro j
    by_cases h:j=i <;> simp [A,h]
  have hC : Crosswise A := by
    intro j k hjk
    by_cases hj:j=i
    · have hk:k≠i:=fun h=>hjk (hj.trans h.symm)
      simp [A,hj,hk,Cross]
    · simp [A,hj,Cross]
  refine ⟨A,hsub,hC,?_⟩
  calc
    (∑j:β,(A j).card)=(A i).card := by
      apply Finset.sum_eq_single i
      · intro j _ hj
        simp [A,hj]
      · simp
    _=D.card := by simp [A]

theorem sum_attains (D:Family α) (ha:Nonempty α) (hb:Nonempty β) :
    ∃ A:β→Family α, (∀i,A i⊆D) ∧ Crosswise A ∧
      (∑i:β,(A i).card)=max (Fintype.card β*M D) D.card := by
  by_cases h:D.card≤Fintype.card β*M D
  · obtain ⟨A,hA,hC,_,hs⟩:=star_attains (β:=β) D ha
    exact ⟨A,hA,hC,by rw [max_eq_left h];exact hs⟩
  · obtain ⟨A,hA,hC,hs⟩:=full_and_empty_attains D hb
    exact ⟨A,hA,hC,by rw [max_eq_right (by omega : Fintype.card β*M D≤D.card)];exact hs⟩

/-- Grouped resolution of the exact three conjectures from Borg (2012)
on a nontrivial hereditary family, with genuine attainers. -/
theorem borg_conjectures (D:Family α) (hD:Hereditary D)
    (hn:D.Nonempty) (hn':D≠{∅}) (hb:Nonempty β) :
    (∀ A:β→Family α,(∀i,A i⊆D)→Crosswise A→
      (∑i:β,(A i).card)≤max (Fintype.card β*M D) D.card) ∧
    (∃ A:β→Family α,(∀i,A i⊆D)∧Crosswise A∧
      (∑i:β,(A i).card)=max (Fintype.card β*M D) D.card) ∧
    (Fintype.card α+1≤Fintype.card β→
      ∀ A:β→Family α,(∀i,A i⊆D)→Crosswise A→
        (∑i:β,(A i).card)≤Fintype.card β*M D) ∧
    (2≤Fintype.card β→∀ A:β→Family α,(∀i,A i⊆D)→Crosswise A→
      (∏i:β,(A i).card)≤(M D)^Fintype.card β) ∧
    (∃ A:β→Family α,(∀i,A i⊆D)∧Crosswise A∧
      (∏i:β,(A i).card)=(M D)^Fintype.card β) := by
  obtain ⟨T,_,x,_⟩:=nontrivial_row hn hn'
  have ha:Nonempty α:=⟨x⟩
  refine ⟨fun A hA hC=>sum_bound D hD A hA hC,
    sum_attains D ha hb,
    fun hk A hA hC=>sum_large_k_original D hD hn hn' A hA hC hk,
    fun hk A hA hC=>product_bound D hD A hA hC hk,?_⟩
  obtain ⟨A,hA,hC,hp,_⟩:=star_attains (β:=β) D ha
  exact ⟨A,hA,hC,hp⟩

#print axioms product_bound
#print axioms core_tradeoff
#print axioms sum_bound
#print axioms borg_conjectures
end
end BorgCross
