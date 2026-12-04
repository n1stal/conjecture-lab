module
public import BaxterBankPoly
public import BaxterSignMoments
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

@[expose] public section
noncomputable section
namespace BaxterNLFT
open scoped BigOperators
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 5000000
set_option maxRecDepth 4096
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySimpa false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedSectionVars false

abbrev BiWord (k m:ℕ) := (Fin k→Fin m) × (Fin k→Fin m)
def countsWord {k m:ℕ}(w:BiWord k m):IntWord m :=
  fun i=>(multiplicity w.1 i:ℤ)-(multiplicity w.2 i:ℤ)
def pairFreq {k m:ℕ}(a:Fin m→ℕ)(w:BiWord k m):ℤ :=
  (∑ i,(a (w.1 i):ℤ))-(∑ i,(a (w.2 i):ℤ))
def PairCollision {k m:ℕ}(w:BiWord k m):Prop :=
  ∃ i j:Fin k,w.1 i=w.2 j

lemma multiplicity_weight {k m:ℕ}(u:Fin k→Fin m)(a:Fin m→ℕ):
    (∑ i:Fin m,(multiplicity u i:ℤ)*(a i:ℤ))=∑ j:Fin k,(a (u j):ℤ) := by
  classical
  have h:=Finset.sum_fiberwise' (Finset.univ:Finset (Fin k)) u (fun i=>(a i:ℤ))
  calc
    _ = ∑ i:Fin m,∑ j∈Finset.univ.filter (fun j=>u j=i),(a i:ℤ) := by
      apply Finset.sum_congr rfl
      intro i hi
      simp [multiplicity,nsmul_eq_mul]
    _ = _:=h

lemma counts_freq {k m:ℕ}(a:Fin m→ℕ)(w:BiWord k m):
    wordFreq a (countsWord w)=pairFreq a w := by
  unfold wordFreq countsWord pairFreq
  simp_rw [sub_mul]
  rw [Finset.sum_sub_distrib,multiplicity_weight,multiplicity_weight]

lemma counts_order {k m:ℕ}(w:BiWord k m):wordOrder (countsWord w)≤2*k := by
  unfold wordOrder countsWord
  calc
    _ ≤ ∑ i:Fin m,(multiplicity w.1 i+ multiplicity w.2 i) := by
      apply Finset.sum_le_sum
      intro i hi
      have h:=Int.natAbs_add_le (multiplicity w.1 i:ℤ) (-(multiplicity w.2 i:ℤ))
      simpa [sub_eq_add_neg] using h
    _ = _:=by rw [Finset.sum_add_distrib,multiplicity_sum,multiplicity_sum];omega

lemma pairFreq_rep {k m:ℕ}(a:Fin m→ℕ)(w:BiWord k m):
    WordRep a (2*k) (pairFreq a w) :=
  ⟨countsWord w,counts_order w,counts_freq a w⟩

lemma counts_order_exact {k m:ℕ}(w:BiWord k m)(hw:¬PairCollision w):
    wordOrder (countsWord w)=2*k := by
  have hzero(i:Fin m):multiplicity w.1 i=0∨multiplicity w.2 i=0 := by
    by_contra h
    push Not at h
    obtain ⟨j,hj⟩:=Finset.card_pos.mp (Nat.pos_of_ne_zero h.1 :
      0<(Finset.univ.filter (fun j=>w.1 j=i)).card)
    obtain ⟨l,hl⟩:=Finset.card_pos.mp (Nat.pos_of_ne_zero h.2 :
      0<(Finset.univ.filter (fun j=>w.2 j=i)).card)
    exact hw ⟨j,l,(Finset.mem_filter.mp hj).2.trans (Finset.mem_filter.mp hl).2.symm⟩
  unfold wordOrder countsWord
  have hterm(i:Fin m):((multiplicity w.1 i:ℤ)-(multiplicity w.2 i:ℤ)).natAbs=
      multiplicity w.1 i+multiplicity w.2 i := by
    rcases hzero i with h|h <;> simp [h]
  simp_rw [hterm]
  rw [Finset.sum_add_distrib,multiplicity_sum,multiplicity_sum]
  omega

lemma short_pair_collision {k m:ℕ}{a:Fin m→ℕ}(hD:Dissociated (4*k) a)
    (hk:0<k)(w:BiWord k m)(h:WordRep a (2*k-1) (pairFreq a w)):
    PairCollision w := by
  by_contra hw
  obtain ⟨c,hc,hf⟩:=h
  have he:countsWord w=c:=word_unique hD _ _
    (by have h:=counts_order w;omega) (by rw [counts_freq,hf])
  have h:=counts_order_exact w hw
  rw [he] at h
  omega

lemma collision_fibre_count {k m:ℕ}(i j:Fin (k+1)):
    (Finset.univ.filter (fun w:BiWord (k+1) m=>w.1 i=w.2 j)).card≤m^(k+1+k) := by
  classical
  let f:BiWord (k+1) m→((Fin (k+1)→Fin m)×(Fin k→Fin m)) :=
    fun w=>(w.1,fun l=>w.2 (j.succAbove l))
  calc
    _ ≤ (Finset.univ:Finset ((Fin (k+1)→Fin m)×(Fin k→Fin m))).card := by
      apply Finset.card_le_card_of_injOn f
      · intro w hw;exact Finset.mem_univ _
      · intro w hw v hv he
        have hfirst:(f w).1=(f v).1:=congrArg Prod.fst he
        change w.1=v.1 at hfirst
        have hsecond:(f w).2=(f v).2:=congrArg Prod.snd he
        have hother:∀ l:Fin k,w.2 (j.succAbove l)=v.2 (j.succAbove l):=fun l=>
          congrFun hsecond l
        have hw':w.1 i=w.2 j:=(Finset.mem_filter.mp hw).2
        have hv':v.1 i=v.2 j:=(Finset.mem_filter.mp hv).2
        apply Prod.ext hfirst
        funext l
        rcases Fin.eq_self_or_eq_succAbove j l with h|⟨l',h⟩
        · subst l
          rw [←hw',←hv',hfirst]
        · rw [h,hother l']
    _ = _:=by simp [Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,pow_add]

/-- Cross collisions, not all same-side repetitions, are the only
bad words. One deleted coordinate identifies a collision fibre. -/
theorem cross_collision_count (k m:ℕ)(hk:0<k):
    (Finset.univ.filter (fun w:BiWord k m=>PairCollision w)).card≤k^2*m^(2*k-1) := by
  classical
  cases k with
  | zero => omega
  | succ k =>
    let C:Fin (k+1)×Fin (k+1)→Finset (BiWord (k+1) m) :=
      fun p=>Finset.univ.filter (fun w=>w.1 p.1=w.2 p.2)
    have hsub:Finset.univ.filter (fun w:BiWord (k+1) m=>PairCollision w)⊆
        Finset.univ.biUnion C := by
      intro w hw
      obtain ⟨i,j,h⟩:=(Finset.mem_filter.mp hw).2
      exact Finset.mem_biUnion.mpr ⟨(i,j),Finset.mem_univ _,Finset.mem_filter.mpr
        ⟨Finset.mem_univ _,h⟩⟩
    calc
      _ ≤ (Finset.univ.biUnion C).card:=Finset.card_le_card hsub
      _ ≤ ∑ p:Fin (k+1)×Fin (k+1),(C p).card:=Finset.card_biUnion_le
      _ ≤ ∑ _p:Fin (k+1)×Fin (k+1),m^(k+1+k) :=
        Finset.sum_le_sum (fun p hp=>collision_fibre_count p.1 p.2)
      _ = _:=by
        rw [show 2*(k+1)-1=k+1+k by omega]
        simp [Fintype.card_prod,Fintype.card_fin,nsmul_eq_mul,pow_two]

lemma mono_product {ι:Type*}(S:Finset ι)(a:ι→ℤ)(c:ι→ℂ):
    (∏ i∈S,mono (a i) (c i))=mono (∑ i∈S,a i) (∏ i∈S,c i) := by
  classical
  induction S using Finset.induction_on with
  | empty => rw [Finset.prod_empty,Finset.sum_empty,Finset.prod_empty];exact scalar_one.symm
  | @insert i S hi ih =>
    rw [Finset.prod_insert hi,Finset.sum_insert hi,Finset.prod_insert hi,ih,mono_mul_mono]

lemma unsignedBank_pow_expand {m:ℕ}(a:Fin m→ℕ)(c:ℝ)(k:ℕ):
    (unsignedBank a c)^k=∑ u:Fin k→Fin m,mono (∑ i,(a (u i):ℤ)) ((c:ℂ)^k) := by
  unfold unsignedBank
  rw [Fintype.sum_pow]
  apply Finset.sum_congr rfl
  intro u hu
  rw [mono_product]
  simp

lemma unsignedSymbol_pow_expand {m:ℕ}(a:Fin m→ℕ)(c:ℝ)(k:ℕ):
    (bankSymbol (unsignedBank a c))^k=
      ∑ w:BiWord k m,mono (pairFreq a w) ((c:ℂ)^(2*k)) := by
  unfold bankSymbol
  rw [mul_pow,←reflect_pow_hom,unsignedBank_pow_expand,reflect_sum,Fintype.sum_prod_type]
  have hs:star (c:ℂ)=(c:ℂ):=by simp
  simp_rw [reflect_mono,star_pow,hs]
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro u hu
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro v hv
  rw [mono_mul_mono,←pow_add,show k+k=2*k by omega]
  simp [pairFreq,sub_eq_add_neg]

lemma unsignedSymbol_pow_coef {m:ℕ}(a:Fin m→ℕ)(c:ℝ)(k:ℕ)(j:ℤ):
    coef ((bankSymbol (unsignedBank a c))^k) j=
      ∑ w:BiWord k m,if pairFreq a w=j then (c:ℂ)^(2*k) else 0 := by
  rw [unsignedSymbol_pow_expand,coef_sum]
  simp_rw [coef_mono]

lemma unsignedSymbol_pow_support {m:ℕ}(a:Fin m→ℕ)(c:ℝ)(k:ℕ):
    supp ((bankSymbol (unsignedBank a c))^k)⊆Finset.univ.image (pairFreq a : BiWord k m→ℤ) := by
  classical
  intro j hj
  by_contra hn
  apply (mem_supp_iff _ _).mp hj
  rw [unsignedSymbol_pow_coef]
  apply Finset.sum_eq_zero
  intro w hw
  rw [ite_eq_right (by intro he;exact hn (Finset.mem_image.mpr ⟨w,hw,he⟩))]

lemma wordShort_mass {m k:ℕ}{a:Fin m→ℕ}(hD:Dissociated (4*k) a)
    (hk:0<k)(c:ℝ)(hc:0≤c)(S:Finset ℤ)(hS:∀j∈S,WordRep a (2*k-1) j):
    (∑ j∈S,(coef ((bankSymbol (unsignedBank a c))^k) j).re)≤
      ((k^2*m^(2*k-1):ℕ):ℝ)*(c^(2*k)) := by
  classical
  have hcoef(j:ℤ):(coef ((bankSymbol (unsignedBank a c))^k) j).re=
      ∑ w:BiWord k m,if pairFreq a w=j then c^(2*k) else 0 := by
    rw [unsignedSymbol_pow_coef]
    have he:(∑ w:BiWord k m,if pairFreq a w=j then (c:ℂ)^(2*k) else 0)=
      ((∑ w:BiWord k m,if pairFreq a w=j then c^(2*k) else 0):ℝ) := by
      rw [Complex.ofReal_sum]
      apply Finset.sum_congr rfl
      intro w hw
      split_ifs <;> simp
    rw [he,Complex.ofReal_re]
  simp_rw [hcoef]
  rw [Finset.sum_comm]
  have hterm(w:BiWord k m):(∑ j∈S,if pairFreq a w=j then c^(2*k) else 0)≤
      if PairCollision w then c^(2*k) else 0 := by
    by_cases hw:pairFreq a w∈S
    · have H:=short_pair_collision hD hk w (hS _ hw)
      rw [ite_eq_left H,Finset.sum_eq_single (pairFreq a w)]
      · simp
      · intro j hj hne;rw [ite_eq_right (Ne.symm hne)]
      · intro hh;exact (hh hw).elim
    · have hz:(∑ j∈S,if pairFreq a w=j then c^(2*k) else 0)=0 := by
        apply Finset.sum_eq_zero
        intro j hj
        rw [ite_eq_right (by intro he;exact hw (he.symm ▸ hj))]
      rw [hz]
      split_ifs <;> positivity
  calc
    _ ≤ ∑ w:BiWord k m,if PairCollision w then c^(2*k) else 0 :=
      Finset.sum_le_sum (fun w hw=>hterm w)
    _ = ((Finset.univ.filter (fun w:BiWord k m=>PairCollision w)).card:ℝ)*c^(2*k) := by
      rw [←Finset.sum_filter,Finset.sum_const,nsmul_eq_mul]
    _ ≤ _:=mul_le_mul_of_nonneg_right (by exact_mod_cast cross_collision_count k m hk)
      (pow_nonneg hc _)

#print axioms counts_freq
#print axioms short_pair_collision
#print axioms cross_collision_count
#print axioms unsignedSymbol_pow_expand
#print axioms wordShort_mass
end BaxterNLFT
end
