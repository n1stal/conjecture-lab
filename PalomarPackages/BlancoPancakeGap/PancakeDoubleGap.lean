module

public import PancakeUnsignedSpectral

@[expose] public section

-- These seven options govern style-only diagnostics, not kernel or axiom checking.
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unnecessarySimpa false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.unreachableTactic false
set_option linter.style.haveILetI false

namespace Pancake
open scoped BigOperators ComplexConjugate
open Finset Complex
noncomputable section
variable {n : ℕ}

def doubleCharge (x y:Fin n) : Fin n→ZMod 2 :=
  singleCharge x (1:ZMod 2)+singleCharge y (1:ZMod 2)

theorem chargeSum_double (x y:Fin n) (p:Perm n) (k:Fin n) :
    chargeSum (doubleCharge x y) p k =
      (if (p x).val≤k.val then 1 else 0)+(if (p y).val≤k.val then 1 else 0) := by
  unfold doubleCharge
  have h : chargeSum (singleCharge x (1:ZMod 2)+singleCharge y (1:ZMod 2)) p k =
      chargeSum (singleCharge x (1:ZMod 2)) p k+chargeSum (singleCharge y (1:ZMod 2)) p k := by
    unfold chargeSum
    rw [←sum_add_distrib]
    apply sum_congr rfl
    intro i hi
    split_ifs <;> simp
  rw [h,chargeSum_single,chargeSum_single]

def pairSign (k p q:Fin n) : ℂ :=
  if p.val≤k.val then (if q.val≤k.val then 1 else -1)
  else if q.val≤k.val then -1 else 1

theorem pairSign_comm (k p q:Fin n) : pairSign k p q=pairSign k q p := by
  unfold pairSign
  split_ifs <;> simp_all

def adjacentVec (p q:Fin n) : ℂ :=
  if p.val+1=q.val ∨ q.val+1=p.val then 1 else 0

def topVec (p q:Fin n) : ℂ := if p.val=0 ∨ q.val=0 then 1 else 0

theorem adjacentVec_comm (p q:Fin n) : adjacentVec p q=adjacentVec q p := by
  simp [adjacentVec,or_comm]

theorem topVec_comm (p q:Fin n) : topVec p q=topVec q p := by
  simp [topVec,or_comm]

def pair2Lap (F:Fin n→Fin n→ℂ) (p q:Fin n) : ℂ :=
  ∑ k:Fin n,(F p q-pairSign k p q*F (reverseAt k p) (reverseAt k q))

theorem pair2Lap_comm (F:Fin n→Fin n→ℂ) (hF:∀ p q,F p q=F q p) (p q:Fin n) :
    pair2Lap F p q=pair2Lap F q p := by
  unfold pair2Lap
  apply sum_congr rfl
  intro k hk
  rw [pairSign_comm k p q,hF p q,hF (reverseAt k p) (reverseAt k q)]

theorem sector_double_intertwine (x y:Fin n) (F:Fin n→Fin n→ℂ) (p:Perm n) :
    sectorLap (doubleCharge x y) (fun q=>F (q x) (q y)) p=pair2Lap F (p x) (p y) := by
  unfold sectorLap pair2Lap
  apply sum_congr rfl
  intro k hk
  rw [chargeSum_double]
  simp only [Equiv.trans_apply,reversePerm_apply,pairSign]
  have h11 : (1:ZMod 2)+1=0 := by decide
  split_ifs <;> simp [*,h11]

theorem adjacent_term_ordered (a b k:Fin n) (hab:a.val<b.val) :
    adjacentVec a b-pairSign k a b*adjacentVec (reverseAt k a) (reverseAt k b)=
      (if k=a then adjacentVec a b else 0)+(if a.val=0 ∧ k.val+1=b.val then 1 else 0) := by
  have ha := a.isLt
  have hb := b.isLt
  have hk := k.isLt
  by_cases hka:k.val<a.val
  · have hkb:k.val<b.val := by omega
    have hpa : reverseAt k a=a := Fin.ext (reverseAt_val_gt k a hka)
    have hpb : reverseAt k b=b := Fin.ext (reverseAt_val_gt k b hkb)
    have hne:k≠a := fun h=>by rw [h] at hka; exact (lt_irrefl _ hka)
    have hbad : ¬(a.val=0 ∧ k.val+1=b.val) := by omega
    rw [hpa,hpb,ite_eq_right hne,ite_eq_right hbad]
    simp [pairSign,Nat.not_le.mpr hka,Nat.not_le.mpr hkb]
  · have hak:a.val≤k.val := Nat.le_of_not_gt hka
    by_cases hkb:k.val<b.val
    · have hpb : reverseAt k b=b := Fin.ext (reverseAt_val_gt k b hkb)
      rw [hpb]
      simp only [pairSign,ite_eq_left hak,ite_eq_right (Nat.not_le.mpr hkb),neg_one_mul,sub_neg_eq_add]
      unfold adjacentVec
      rw [reverseAt_val_le _ _ hak]
      have hA : (a.val+1=b.val ∨ b.val+1=a.val) ↔ a.val+1=b.val := by omega
      have hB : (k.val-a.val+1=b.val ∨ b.val+1=k.val-a.val) ↔
          a.val=0 ∧ k.val+1=b.val := by omega
      simp only [hA,hB]
      by_cases hAdj:a.val+1=b.val
      · have he:k=a := Fin.ext (by omega)
        simp [hAdj,he]
      · simp [hAdj]
    · have hbk:b.val≤k.val := Nat.le_of_not_gt hkb
      have hne:k≠a := fun he=>by rw [he] at hbk; omega
      have hbad : ¬(a.val=0 ∧ k.val+1=b.val) := by omega
      simp only [pairSign,ite_eq_left hak,ite_eq_left hbk,one_mul,ite_eq_right hne,ite_eq_right hbad,zero_add]
      have he : adjacentVec (reverseAt k a) (reverseAt k b)=adjacentVec a b := by
        unfold adjacentVec
        rw [reverseAt_val_le _ _ hak,reverseAt_val_le _ _ hbk]
        congr 1
        apply propext
        omega
      rw [he,sub_self]

theorem top_term_ordered (a b k:Fin n) (hab:a.val<b.val) :
    topVec a b-pairSign k a b*topVec (reverseAt k a) (reverseAt k b)=
      topVec a b+(if k=a then 1 else 0)-(if k=b then 1 else 0) := by
  by_cases hka:k.val<a.val
  · have hkb:k.val<b.val := by omega
    have hpa : reverseAt k a=a := Fin.ext (reverseAt_val_gt k a hka)
    have hpb : reverseAt k b=b := Fin.ext (reverseAt_val_gt k b hkb)
    have hne:k≠a := fun h=>by rw [h] at hka; exact (lt_irrefl _ hka)
    have hne':k≠b := fun h=>by rw [h] at hkb; exact (lt_irrefl _ hkb)
    rw [hpa,hpb,ite_eq_right hne,ite_eq_right hne']
    simp [pairSign,Nat.not_le.mpr hka,Nat.not_le.mpr hkb,topVec]
    omega
  · have hak:a.val≤k.val := Nat.le_of_not_gt hka
    by_cases hkb:k.val<b.val
    · have hp : reverseAt k b=b := Fin.ext (reverseAt_val_gt k b hkb)
      have hne:k≠b := fun h=>by rw [h] at hkb; exact (lt_irrefl _ hkb)
      simp only [pairSign,ite_eq_left hak,ite_eq_right (Nat.not_le.mpr hkb),neg_one_mul,sub_neg_eq_add,ite_eq_right hne,sub_zero]
      rw [hp]
      have he : topVec (reverseAt k a) b=(if k=a then 1 else 0) := by
        unfold topVec
        rw [reverseAt_val_le _ _ hak]
        congr 1
        apply propext
        constructor
        · intro he
          apply Fin.ext
          omega
        · intro he
          subst k
          simp
      rw [he]
    · have hbk:b.val≤k.val := Nat.le_of_not_gt hkb
      have hne:k≠a := fun he=>by rw [he] at hbk; omega
      simp only [pairSign,ite_eq_left hak,ite_eq_left hbk,one_mul,ite_eq_right hne,add_zero]
      have he : topVec (reverseAt k a) (reverseAt k b)=(if k=b then 1 else 0) := by
        unfold topVec
        rw [reverseAt_val_le _ _ hak,reverseAt_val_le _ _ hbk]
        congr 1
        apply propext
        constructor
        · intro he
          apply Fin.ext
          omega
        · intro he
          subst k
          simp
      rw [he]

theorem adjacent_pair2 (a b:Fin n) (hab:a≠b) :
    pair2Lap adjacentVec a b=adjacentVec a b+topVec a b := by
  have hne:a.val≠b.val:=fun he=>hab (Fin.ext he)
  by_cases h:a.val<b.val
  · unfold pair2Lap
    simp_rw [adjacent_term_ordered a b _ h,sum_add_distrib,sum_ite_eq',mem_univ,ite_true]
    have hb : 0<b.val:=by omega
    let b' : Fin n := ⟨b.val-1,by have:=b.isLt;omega⟩
    have he (k:Fin n) : k.val+1=b.val ↔ k=b' := by
      constructor
      · intro he; apply Fin.ext; dsimp[b']; omega
      · intro he; subst k; dsimp[b']; omega
    simp_rw [he]
    by_cases ha:a.val=0
    · simp [ha,topVec]
    · have hb' : b.val≠0 := by omega
      simp [ha,hb',topVec]
  · have h' : b.val<a.val:=by omega
    rw [pair2Lap_comm adjacentVec adjacentVec_comm a b,adjacentVec_comm a b,topVec_comm a b]
    unfold pair2Lap
    simp_rw [adjacent_term_ordered b a _ h',sum_add_distrib,sum_ite_eq',mem_univ,ite_true]
    have ha : 0<a.val:=by omega
    let a' : Fin n := ⟨a.val-1,by have:=a.isLt;omega⟩
    have he (k:Fin n) : k.val+1=a.val ↔ k=a' := by
      constructor
      · intro he; apply Fin.ext; dsimp[a']; omega
      · intro he; subst k; dsimp[a']; omega
    simp_rw [he]
    by_cases hb:b.val=0
    · simp [hb,topVec]
    · have ha' : a.val≠0:=by omega
      simp [hb,ha',topVec]

theorem top_pair2 (a b:Fin n) (hab:a≠b) :
    pair2Lap topVec a b=(n:ℂ)*topVec a b := by
  have hne:a.val≠b.val:=fun he=>hab (Fin.ext he)
  by_cases h:a.val<b.val
  · unfold pair2Lap
    simp_rw [top_term_ordered a b _ h,sum_sub_distrib,sum_add_distrib,sum_ite_eq',mem_univ,ite_true]
    simp [nsmul_eq_mul]
  · have h' : b.val<a.val:=by omega
    rw [pair2Lap_comm topVec topVec_comm a b,topVec_comm a b]
    unfold pair2Lap
    simp_rw [top_term_ordered b a _ h',sum_sub_distrib,sum_add_distrib,sum_ite_eq',mem_univ,ite_true]
    simp [nsmul_eq_mul]

end
end Pancake

namespace Pancake
open scoped BigOperators ComplexConjugate
open Finset Complex
noncomputable section
variable {n : ℕ}

theorem phase_double (x y:Fin n) (c:Fin n→ZMod 2) :
    phase (doubleCharge x y) c=root (c x+c y) := by
  unfold doubleCharge
  rw [phase_symm,phase_add,phase_symm c (singleCharge x 1),phase_symm c (singleCharge y 1),
    phase_single,phase_single,←root_add]

theorem sum_pair_double (x y:Fin n) (a b:ZMod 2) (u:ℂ) :
    (∑ c:Fin n→ZMod 2,if c x=a ∧ c y=b then phase (doubleCharge x y) c*u else 0)=
      pairCount x y a b*(root (a+b)*u) := by
  unfold pairCount
  rw [sum_mul]
  apply sum_congr rfl
  intro c hc
  by_cases h:c x=a ∧ c y=b
  · simp [h,phase_double]
  · simp [h]

def adjPull (x y:Fin n) : Perm n→ℂ := fun p=>adjacentVec (p x) (p y)
def topPull (x y:Fin n) : Perm n→ℂ := fun p=>topVec (p x) (p y)

theorem adjPull_operator (x y:Fin n) (hxy:x≠y) :
    sectorLap (doubleCharge x y) (adjPull x y)=fun p=>adjPull x y p+topPull x y p := by
  funext p
  unfold adjPull topPull
  rw [sector_double_intertwine]
  exact adjacent_pair2 _ _ (fun he=>hxy (p.injective he))

theorem topPull_operator (x y:Fin n) (hxy:x≠y) :
    sectorLap (doubleCharge x y) (topPull x y)=fun p=>(n:ℂ)*topPull x y p := by
  funext p
  unfold topPull
  rw [sector_double_intertwine]
  exact top_pair2 _ _ (fun he=>hxy (p.injective he))

theorem pairBond_mean_double (x y:Fin (n+1)) (hxy:x≠y) (a b:ZMod 2)
    (u:Perm (n+1)→ℂ) :
    fiberMean (pairBond x y a b) (lift (doubleCharge x y) u)=
      pairCount x y a b*root (a+b)*posInner (adjPull x y) u := by
  classical
  rw [fiberMean_lift]
  unfold posInner adjPull adjacentVec
  rw [mul_sum]
  apply sum_congr rfl
  intro p hp
  by_cases hf:(p y).val=(p x).val+1
  · have hr : (p x).val≠(p y).val+1 := by omega
    have hAdj : (p x).val+1=(p y).val ∨ (p y).val+1=(p x).val := Or.inl hf.symm
    rw [ite_eq_left hAdj]
    simp only [map_one,one_mul]
    have he : (∑ c:Fin (n+1)→ZMod 2,
      if pairBond x y a b∈bondSet ⟨p,c⟩ then phase (doubleCharge x y) c*u p else 0)=
      ∑ c:Fin (n+1)→ZMod 2,if c x=a ∧ c y=b then phase (doubleCharge x y) c*u p else 0 := by
      apply sum_congr rfl
      intro c hc
      have hI : pairBond x y a b∈bondSet ⟨p,c⟩ ↔ c x=a ∧ c y=b := by
        rw [pairBond_mem_iff _ x y hxy a b]
        simp [pairFiber,hf,hr] <;> omega
      by_cases h:c x=a ∧ c y=b
      · rw [ite_eq_left (hI.mpr h),ite_eq_left h]
      · rw [ite_eq_right (fun ht=>h (hI.mp ht)),ite_eq_right h]
    rw [he,sum_pair_double]
    ring
  · by_cases hr:(p x).val=(p y).val+1
    · have hAdj : (p x).val+1=(p y).val ∨ (p y).val+1=(p x).val := Or.inr hr.symm
      rw [ite_eq_left hAdj]
      simp only [map_one,one_mul]
      have he : (∑ c:Fin (n+1)→ZMod 2,
        if pairBond x y a b∈bondSet ⟨p,c⟩ then phase (doubleCharge x y) c*u p else 0)=
        ∑ c:Fin (n+1)→ZMod 2,if c x=a+1 ∧ c y=b+1 then phase (doubleCharge x y) c*u p else 0 := by
        apply sum_congr rfl
        intro c hc
        have hI : pairBond x y a b∈bondSet ⟨p,c⟩ ↔ c x=a+1 ∧ c y=b+1 := by
          rw [pairBond_mem_iff _ x y hxy a b]
          simp [pairFiber,hf,hr] <;> omega
        by_cases h:c x=a+1 ∧ c y=b+1
        · rw [ite_eq_left (hI.mpr h),ite_eq_left h]
        · rw [ite_eq_right (fun ht=>h (hI.mp ht)),ite_eq_right h]
      rw [he,sum_pair_double,pairCount_shift x y hxy]
      have h11 : (1:ZMod 2)+1=0 := by decide
      have hab : a+1+(b+1)=a+b := by
        calc
          _ = a+b+(1+1) := by ring
          _ = _ := by rw [h11,add_zero]
      rw [hab]
      ring
    · have hAdj : ¬((p x).val+1=(p y).val ∨ (p y).val+1=(p x).val) := by omega
      rw [ite_eq_right hAdj]
      simp only [map_zero,zero_mul,mul_zero]
      apply sum_eq_zero
      intro c hc
      have he : ¬pairBond x y a b∈bondSet (⟨p,c⟩:Deck 2 (n+1)) := by
        rw [pairBond_mem_iff _ x y hxy a b]
        simp [pairFiber,hf,hr]
      exact ite_eq_right he

@[simp] theorem doubleCharge_left (x y:Fin n) (hxy:x≠y) : doubleCharge x y x=1 := by
  simp [doubleCharge,singleCharge,hxy]
@[simp] theorem doubleCharge_right (x y:Fin n) (hxy:x≠y) : doubleCharge x y y=1 := by
  simp [doubleCharge,singleCharge,Ne.symm hxy]

theorem all_bond_mean_double (x y:Fin (n+1)) (hxy:x≠y) (u:Perm (n+1)→ℂ)
    (h:posInner (adjPull x y) u=0) :
    ∀ B:Bond (n+1),fiberMean B (lift (doubleCharge x y) u)=0 := by
  classical
  intro B
  by_cases hB:Nonempty (BondFiber B)
  · obtain ⟨g⟩:=hB
    rcases bond_has_shape B g.1 g.2 with ⟨a,b,hab,c,d,he⟩|⟨a,c,he⟩
    · subst B
      by_cases hxa:x=a
      · subst a
        by_cases hyb:y=b
        · subst b
          rw [pairBond_mean_double x y hxy,h,mul_zero]
        · exact pairBond_mean_free x b y hab hxy (Ne.symm hyb) c d _ (doubleCharge_right x y hxy) u
      · by_cases hxb:x=b
        · subst b
          by_cases hya:y=a
          · subst a
            rw [pairBond_swap y x,pairBond_mean_double x y hxy,h,mul_zero]
          · exact pairBond_mean_free a x y hab (Ne.symm hya) hxy c d _ (doubleCharge_right x y hxy) u
        · exact pairBond_mean_free a b x hab (Ne.symm hxa) (Ne.symm hxb) c d _ (doubleCharge_left x y hxy) u
    · subst B
      by_cases hxa:x=a
      · subst a
        exact tailBond_mean_free x y hxy c _ (doubleCharge_right x y hxy) u
      · exact tailBond_mean_free a x (Ne.symm hxa) c _ (doubleCharge_left x y hxy) u
  · letI : IsEmpty (BondFiber B):=not_nonempty_iff.mp hB
    simp [fiberMean]

theorem posInner_add_left (u v w:Perm n→ℂ) :
    posInner (fun p=>u p+v p) w=posInner u w+posInner v w := by
  unfold posInner
  simp only [map_add,add_mul,sum_add_distrib]

theorem double_low_orth (x y:Fin n) (hxy:x≠y) (u:Perm n→ℂ) (lam:ℝ)
    (hl:lam<1) (he:sectorLap (doubleCharge x y) u=fun p=>(lam:ℂ)*u p) :
    posInner (adjPull x y) u=0 := by
  have hn : 1<n := by
    have hx:=x.isLt
    have hy:=y.isLt
    have hne:x.val≠y.val:=fun he=>hxy (Fin.ext he)
    omega
  have ht := sectorInner_symm (doubleCharge x y) (topPull x y) u
  rw [topPull_operator x y hxy,he,posInner_real_right] at ht
  have htl : (fun p:Perm n=>(n:ℂ)*topPull x y p)=
      fun p=>((n:ℝ):ℂ)*topPull x y p := by funext p; norm_cast
  rw [htl,posInner_real_left] at ht
  have hc : ((n:ℂ)-(lam:ℂ))≠0 := by
    intro h
    have he' := sub_eq_zero.mp h
    have hr : (n:ℝ)=lam := by exact_mod_cast he'
    have hn' : (1:ℝ)<n := by exact_mod_cast hn
    linarith
  have hG : posInner (topPull x y) u=0 := by
    apply (mul_eq_zero.mp (show ((n:ℂ)-(lam:ℂ))*posInner (topPull x y) u=0 by linear_combination ht)).resolve_left hc
  have hf := sectorInner_symm (doubleCharge x y) (adjPull x y) u
  rw [adjPull_operator x y hxy,he,posInner_add_left,posInner_real_right,hG,add_zero] at hf
  have hc' : (1-(lam:ℂ))≠0 := by
    intro h; have hr:(1:ℝ)=lam:=by exact_mod_cast sub_eq_zero.mp h
    linarith
  exact (mul_eq_zero.mp (show (1-(lam:ℂ))*posInner (adjPull x y) u=0 by linear_combination hf)).resolve_left hc'

end
end Pancake
