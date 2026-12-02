module

public import PancakeSix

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
variable {n m:ℕ} [NeZero m]

theorem perm_two_points (a b c d:Fin n) (hab:a≠b) (hcd:c≠d):
    ∃ e:Perm n,e a=c∧e b=d:=by
  let s:=Equiv.swap a c
  have hsa:s a=c:=Equiv.swap_apply_left _ _
  have hsb:s b≠c:=by intro h;apply hab;exact s.injective (hsa.trans h.symm)
  let t:=Equiv.swap (s b) d
  refine ⟨s.trans t,?_,?_⟩
  · change t (s a)=c
    rw[hsa]
    exact Equiv.swap_apply_of_ne_of_ne hsb.symm hcd
  · exact Equiv.swap_apply_left _ _

theorem pairProject_trans (x y:Fin n) (hxy:x≠y) (p e:Perm n) (A B:PairState n)
    (hA:pairProject x y hxy p=A) (ha:e A.a=B.a) (hb:e A.b=B.b):
    pairProject x y hxy (p.trans e)=B:=by
  have hne:(p x).val≠(p y).val:=fun h=>hxy (p.injective (Fin.ext h))
  rcases lt_or_gt_of_ne hne with hlt|hgt
  · have ⟨h1,h2⟩:=sortPair_lt (p x) (p y) (fun he=>hxy (p.injective he)) hlt
    change (pairProject x y hxy p).a=p x at h1
    change (pairProject x y hxy p).b=p y at h2
    rw[hA] at h1 h2
    have h3:(p.trans e) x=B.a:=by change e (p x)=B.a;rw[←h1,ha]
    have h4:(p.trans e) y=B.b:=by change e (p y)=B.b;rw[←h2,hb]
    have hh:=sortPair_lt _ _ (fun he=>hxy ((p.trans e).injective he)) (show ((p.trans e) x).val<((p.trans e) y).val by rw[h3,h4];exact pair_lt B)
    apply pair_ext
    · exact congrArg Fin.val (hh.1.trans h3)
    · exact congrArg Fin.val (hh.2.trans h4)
  · have ⟨h1,h2⟩:=sortPair_gt (p x) (p y) (fun he=>hxy (p.injective he)) hgt
    change (pairProject x y hxy p).a=p y at h1
    change (pairProject x y hxy p).b=p x at h2
    rw[hA] at h1 h2
    have h3:(p.trans e) y=B.a:=by change e (p y)=B.a;rw[←h1,ha]
    have h4:(p.trans e) x=B.b:=by change e (p x)=B.b;rw[←h2,hb]
    have hh:=sortPair_gt _ _ (fun he=>hxy ((p.trans e).injective he)) (show ((p.trans e) y).val<((p.trans e) x).val by rw[h3,h4];exact pair_lt B)
    apply pair_ext
    · exact congrArg Fin.val (hh.1.trans h3)
    · exact congrArg Fin.val (hh.2.trans h4)

theorem pairFiber_card_eq (x y:Fin n) (hxy:x≠y) (A B:PairState n):
    (aggFiber (pairProject x y hxy) A).card=(aggFiber (pairProject x y hxy) B).card:=by
  have hA:A.a≠A.b:=fun h=>Nat.ne_of_lt (pair_lt A) (congrArg Fin.val h)
  have hB:B.a≠B.b:=fun h=>Nat.ne_of_lt (pair_lt B) (congrArg Fin.val h)
  obtain ⟨e,ha,hb⟩:=perm_two_points A.a A.b B.a B.b hA hB
  apply card_bij (fun p _=>p.trans e)
  · intro p hp
    simp only[aggFiber,mem_filter,mem_univ,true_and] at hp ⊢
    exact pairProject_trans x y hxy p e A B hp ha hb
  · intro p hp q hq h
    ext i
    exact congrArg Fin.val (e.injective (congrFun (congrArg DFunLike.coe h) i))
  · intro q hq
    simp only[aggFiber,mem_filter,mem_univ,true_and] at hq
    refine ⟨q.trans e.symm,?_,?_⟩
    · simp only[aggFiber,mem_filter,mem_univ,true_and]
      exact pairProject_trans x y hxy q e.symm B A hq
        (by rw[←ha,e.symm_apply_apply]) (by rw[←hb,e.symm_apply_apply])
    · ext i
      simp

def pairFiberSize (x y:Fin n) (hxy:x≠y):ℕ:=
  (aggFiber (pairProject x y hxy) (pairProject x y hxy 1)).card

theorem pairFiberSize_pos (x y:Fin n) (hxy:x≠y):0<pairFiberSize x y hxy:=by
  apply card_pos.mpr
  exact ⟨1,by simp[aggFiber]⟩

theorem sum_pairProject {R:Type*} [AddCommMonoid R] (x y:Fin n) (hxy:x≠y) (F:PairState n→R):
    (∑p:Perm n,F (pairProject x y hxy p))=pairFiberSize x y hxy •∑q:PairState n,F q:=by
  rw[←sum_aggFiber (pairProject x y hxy)]
  rw[←Finset.sum_nsmul]
  apply sum_congr rfl
  intro q hq
  have he:(∑p∈aggFiber (pairProject x y hxy) q,F (pairProject x y hxy p))=
      ∑p∈aggFiber (pairProject x y hxy) q,F q:=by
    apply sum_congr rfl
    intro p hp
    simp only[aggFiber,mem_filter,mem_univ,true_and] at hp
    rw[hp]
  rw[he,sum_const,pairFiber_card_eq x y hxy q (pairProject x y hxy 1)]
  rfl

theorem opposite_weight_general (x y:Fin n) (hxy:x≠y) (t:ZMod m) (p:Perm n) (k:Fin n):
    weight (oppositeCharge x y t) p k=pairWeight (root t).re (pairProject x y hxy p) k:=by
  obtain ⟨hc,hn⟩:=opposite_cross x y hxy t p k
  unfold weight pairWeight
  split_ifs with h
  · rcases hc h with h1|h1
    · rw[h1]
    · rw[h1,root_neg]
      simp
  · rw[hn h,root_zero]
    norm_num

theorem pair_lift_norm (x y:Fin n) (hxy:x≠y) (v:PairState n→ℝ):
    posNorm (fun p=>(v (pairProject x y hxy p):ℂ))=(pairFiberSize x y hxy:ℝ)*pairNorm v:=by
  rw[posNorm_eq_normSq]
  simp_rw[Complex.normSq_ofReal]
  rw[sum_pairProject x y hxy (fun q=>v q*v q)]
  simp[pairNorm,nsmul_eq_mul,pow_two]

theorem pair_lift_energy (x y:Fin n) (hxy:x≠y) (t:ZMod m) (v:PairState n→ℝ):
    posEnergy (oppositeCharge x y t) (fun p=>(v (pairProject x y hxy p):ℂ))=
      (pairFiberSize x y hxy:ℝ)*pairEnergy (root t).re v:=by
  rw[posEnergy_expand]
  have he (p:Perm n) (k:Fin n):
      Complex.normSq (↑(v (pairProject x y hxy p)):ℂ)-
        weight (oppositeCharge x y t) p k*(conj (↑(v (pairProject x y hxy p)):ℂ)*↑(v (pairProject x y hxy (posFlip k p)))).re=
      (v (pairProject x y hxy p))^2-pairWeight (root t).re (pairProject x y hxy p) k*v (pairProject x y hxy p)*v (pairFlip (pairProject x y hxy p) k):=by
    rw[opposite_weight_general x y hxy t p k,pairProject_flip x y hxy k p]
    simp[Complex.normSq_apply,Complex.mul_re]
    ring
  simp_rw [he]
  rw[sum_pairProject x y hxy (fun q=>∑k:Fin n,((v q)^2-pairWeight (root t).re q k*v q*v (pairFlip q k)))]
  simp[pairEnergy,nsmul_eq_mul]

theorem pair_gap_upper (x y:Fin n) (hxy:x≠y) (t:ZMod m) (ht:t≠0) (v:PairState n→ℝ)
    (hN:0<pairNorm v):
    normalizedFullGap m n≤pairEnergy (root t).re v/pairNorm v:=by
  let r:=oppositeCharge x y t
  have hr:r≠0:=by
    intro h
    have hh:=congrFun h x
    simp [r,oppositeCharge,singleCharge,hxy] at hh
    exact ht hh
  let u:Perm n→ℂ:=fun p=>v (pairProject x y hxy p)
  let f:=lift r u
  have hm:=deckMean_lift_nonzero r hr u
  have hnorm:deckNorm f=((m:ℝ)^n*(pairFiberSize x y hxy:ℝ))*pairNorm v:=by
    unfold f
    rw[deckNorm_lift]
    unfold u
    rw[pair_lift_norm]
    ring
  have henergy:deckEnergy f=((m:ℝ)^n*(pairFiberSize x y hxy:ℝ))*pairEnergy (root t).re v:=by
    unfold f
    rw[deckEnergy_lift]
    unfold u r
    rw[pair_lift_energy]
    ring
  have hC:0<(m:ℝ)^n*(pairFiberSize x y hxy:ℝ):=mul_pos
    (pow_pos (by exact_mod_cast NeZero.pos m) _) (by exact_mod_cast pairFiberSize_pos x y hxy)
  have hpos:0<deckNorm f:=by rw[hnorm];exact mul_pos hC hN
  have heq:deckEnergy f/deckNorm f=pairEnergy (root t).re v/pairNorm v:=by
    apply (div_eq_iff hpos.ne').2
    rw[henergy,hnorm]
    field_simp [hN.ne']
  have hb:BddBelow (fullRayleighSet m n):=⟨0,by
    intro a ha
    obtain ⟨f,hm,hN,he⟩:=ha
    rw[←he]
    apply div_nonneg _ hN.le
    rw[deckEnergy_fourier]
    apply mul_nonneg (by positivity)
    apply sum_nonneg
    intro r hr
    apply le_trans _ (posEnergy_potential r (deckCoeff f r))
    apply sum_nonneg
    intro p hp
    apply sum_nonneg
    intro k hk
    exact mul_nonneg (sub_nonneg.mpr (abs_weight_le_one _ _ _)) (Complex.normSq_nonneg _)⟩
  exact csInf_le hb ⟨f,hm,hpos,heq⟩

end
end Pancake
