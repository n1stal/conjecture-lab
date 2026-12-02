module
public import QCFibreSum
public import QCReciprocal
@[expose] public section
open Finset Function Polynomial
namespace QC
set_option linter.unusedSectionVars false
variable {V:Type*} [Fintype V] [DecidableEq V]

def cycleOpts (W:Finset V) (es:List (Edge V)) (B:Finset (Edge V)) : Finset (Edge V) :=
  (rej W id es B).filter (fun e=>finalClass id es B e.1=finalClass id es B e.2)
def rootOpts (W:Finset V) (es:List (Edge V)) (B:Finset (Edge V)) : Finset (Edge V) :=
  (rej W id es B).filter (fun e=>finalClass id es B e.1≠finalClass id es B e.2)

theorem cycle_root_union (W:Finset V) (es:List (Edge V)) (B:Finset (Edge V)) :
    cycleOpts W es B ∪ rootOpts W es B = rej W id es B := by
  ext e; simp [cycleOpts,rootOpts]; tauto

theorem cycle_root_disjoint (W:Finset V) (es:List (Edge V)) (B:Finset (Edge V)) :
    Disjoint (cycleOpts W es B) (rootOpts W es B) := by
  apply disjoint_left.mpr
  intro e hc hr
  exact (mem_filter.mp hr).2 (mem_filter.mp hc).2

theorem coarser_final_of_subset (es:List (Edge V)) (B A:Finset (Edge V)) (h:B⊆A) :
    Coarser (finalClass id es B) (finalClass id es A) := by
  apply (final_spec id es B _).mpr
  refine ⟨by intro a b he; simpa using congrArg (finalClass id es A) he,?_⟩
  intro e he hb
  exact ((final_spec id es A _).mp (coarser_refl _)).2 e he (h hb)

theorem cover_final_of_subset (W:Finset V) (es:List (Edge V)) (B A:Finset (Edge V))
    (h:B⊆A) (hc:MarkCover W (finalClass id es B)) :
    MarkCover W (finalClass id es A) :=
  fun a=>hasMark_coarser W _ _ (coarser_final_of_subset es B A h) (hc a)

noncomputable def markedSignedTerm (q:ℝ) (W:Finset V) (es:List (Edge V)) (A:Finset (Edge V)) : ℝ := by
  classical
  let f:=finalClass (id:V→V) es A
  exact if MarkCover W f then
    (-1:ℝ)^(Fintype.card V-W.card)*(-1:ℝ)^A.card*(q-1)^(W.card-(parts f).card) /
      ∏ a:PartType f,qInt q (partWeight f a)
    else 0

noncomputable def markedFiberCert (W:Finset V) (es:List (Edge V)) (B:Finset (Edge V)) : ℕ[X] := by
  classical
  let f:=finalClass (id:V→V) es B
  exact if acc W id es B=B ∧ MarkCover W f ∧ cycleOpts W es B=∅ then
    reciprocalCert (partWeight f) (fun e:Edge V=>(partOf f e.1,partOf f e.2))
      (rootOpts W es B)
    else 0

theorem marked_term_decomp (q:ℝ) (W:Finset V) (es:List (Edge V)) (hn:es.Nodup)
    (B C R:Finset (Edge V)) (hb:acc W id es B=B)
    (hcover:MarkCover W (finalClass id es B))
    (hC:C⊆cycleOpts W es B) (hR:R⊆rootOpts W es B) :
    markedSignedTerm q W es (B∪C∪R) =
      (-1:ℝ)^C.card * ((-1:ℝ)^R.card *
        (q-1)^(Fintype.card (PartType (finalClass id es B)) -
          (parts (edgeClass (fun e:Edge V=>(partOf (finalClass id es B) e.1,
            partOf (finalClass id es B) e.2)) R)).card) /
        ∏ a:PartType (edgeClass (fun e:Edge V=>(partOf (finalClass id es B) e.1,
          partOf (finalClass id es B) e.2)) R),
          qInt q (classWeight (partWeight (finalClass id es B))
              (edgeClass (fun e:Edge V=>(partOf (finalClass id es B) e.1,
                partOf (finalClass id es B) e.2)) R) a)) := by
  classical
  let f:=finalClass (id:V→V) es B
  let g:=finalClass (id:V→V) es (B∪C∪R)
  let uv:Edge V→Edge (PartType f):=fun e=>(partOf f e.1,partOf f e.2)
  let h:=edgeClass uv R
  have hBs : B⊆es.toFinset := hb ▸ accepted_subset_list (ok W) step id es B
  have hCs : C⊆es.toFinset := hC.trans ((filter_subset _ _).trans (rejected_subset_list _ _ _ _ _))
  have hRs : R⊆es.toFinset := hR.trans ((filter_subset _ _).trans (rejected_subset_list _ _ _ _ _))
  have hcy : ∀e∈C,f e.1=f e.2 := fun e he=>(mem_filter.mp (hC he)).2
  obtain ⟨e,he⟩ := classWeight_quotient_eq es B C R hBs hCs hRs hcy (fun _=>1)
  have hcardg : (parts g).card = (parts h).card := by
    have hh:=Fintype.card_congr e
    change Fintype.card (PartType g)=Fintype.card (PartType h) at hh
    exact (Fintype.card_coe (parts g)).symm.trans (hh.trans (Fintype.card_coe (parts h)))
  have hden : (∏ a:PartType g,qInt q (partWeight g a)) =
      ∏ a:PartType h,qInt q (classWeight (partWeight f) h a) := by
    apply Fintype.prod_equiv e
    intro a
    have hw:=he a
    have hfun : classWeight (fun _ : V=>1) f = partWeight f := funext (classWeight_one f)
    change classWeight (fun _ : V=>1) g a =
      classWeight (classWeight (fun _ : V=>1) f) h (e a) at hw
    rw [classWeight_one,hfun] at hw
    rw [hw]
  have hmi:MarkInjective W (id:V→V) := by intro a ha b hb he;exact he
  obtain ⟨hmi',hBcard,_⟩:=valid_final W id es B hn hmi hb
  have hfcard := markCover_card_parts W f hmi' hcover
  have hB : B.card=Fintype.card V-W.card := by
    rw [parts_id_card] at hBcard
    change (parts f).card+B.card=Fintype.card V at hBcard
    omega
  have hdB := rejected_disjoint (ok W) step id es B
  have hD : Disjoint B (C∪R) := by
    apply disjoint_left.mpr
    intro e he he'
    rcases mem_union.mp he' with hc|hr
    · exact disjoint_left.mp hdB (mem_filter.mp (hC hc)).1 he
    · exact disjoint_left.mp hdB (mem_filter.mp (hR hr)).1 he
  have hCR := (cycle_root_disjoint W es B).mono hC hR
  have hAcard : (B∪C∪R).card=B.card+C.card+R.card := by
    rw [union_assoc,card_union_of_disjoint hD,card_union_of_disjoint hCR,add_assoc]
  have hcov : MarkCover W g := cover_final_of_subset W es B _ (by
    intro e he
    simp [he]) hcover
  have hcardf : Fintype.card (PartType f)=W.card := by
    simpa [PartType] using hfcard
  unfold markedSignedTerm
  change (if MarkCover W g then
    (-1:ℝ)^(Fintype.card V-W.card)*(-1:ℝ)^(B∪C∪R).card*(q-1)^(W.card-(parts g).card) /
      ∏ a:PartType g,qInt q (partWeight g a) else 0) =
    (-1:ℝ)^C.card * ((-1:ℝ)^R.card*(q-1)^(Fintype.card (PartType f)-(parts h).card) /
      ∏ a:PartType h,qInt q (classWeight (partWeight f) h a))
  rw [ite_eq_left hcov,hAcard,←hB,hcardg,hden,hcardf]
  have hs:(-1:ℝ)^B.card*((-1:ℝ)^B.card)=1 := by
    rw [←mul_pow]; norm_num
  rw [pow_add,pow_add]
  calc
    _ = ((-1:ℝ)^B.card*((-1:ℝ)^B.card))*((-1:ℝ)^C.card*((-1:ℝ)^R.card))*
      (q-1)^(W.card-(parts h).card)/(∏ a:PartType h,qInt q (classWeight (partWeight f) h a)) := by ring
    _ = _ := by rw [hs,one_mul]; ring

theorem sum_neg_pow_real {E:Type*} [DecidableEq E] (S:Finset E) :
    ∑ C∈S.powerset,(-1:ℝ)^C.card=if S=∅ then 1 else 0 := by
  have h:=congrArg (fun z:ℤ=>(z:ℝ)) (sum_powerset_neg_one_pow_card (x:=S))
  simpa only [Int.cast_sum,Int.cast_pow,Int.cast_neg,Int.cast_one,Int.cast_zero,Int.cast_ite] using h

theorem markedFiberCert_eval (q:ℝ) (hq:0<q) (hql:q<1) (W:Finset V)
    (es:List (Edge V)) (hn:es.Nodup) (B:Finset (Edge V)) :
    (markedFiberCert W es B).eval₂ (Nat.castRingHom ℝ) q =
      qFactorial q (Fintype.card V) *
        ∑ A∈es.toFinset.powerset.filter (fun A=>acc W id es A=B),markedSignedTerm q W es A := by
  classical
  by_cases hb:acc W id es B=B
  · rw [sum_fibre_rejected (ok W) step id es hn B hb]
    let f:=finalClass (id:V→V) es B
    by_cases hcover:MarkCover W f
    · change _ = qFactorial q (Fintype.card V) *
        ∑ X∈(rej W id es B).powerset,markedSignedTerm q W es (B∪X)
      rw [←cycle_root_union W es B,
        sum_powerset_disjoint_split _ _ (cycle_root_disjoint W es B)]
      have hsum : (∑ C∈(cycleOpts W es B).powerset,
        ∑ R∈(rootOpts W es B).powerset,markedSignedTerm q W es (B∪(C∪R))) =
        (∑ C∈(cycleOpts W es B).powerset,(-1:ℝ)^C.card) *
          reciprocalSum q (partWeight f) (fun e:Edge V=>(partOf f e.1,partOf f e.2)) (rootOpts W es B) := by
        rw [sum_mul]
        apply sum_congr rfl
        intro C hc
        unfold reciprocalSum
        rw [mul_sum]
        apply sum_congr rfl
        intro R hr
        rw [←union_assoc]
        exact marked_term_decomp q W es hn B C R hb hcover (mem_powerset.mp hc) (mem_powerset.mp hr)
      rw [hsum,sum_neg_pow_real]
      by_cases hcyc:cycleOpts W es B=∅
      · unfold markedFiberCert
        have hc' : MarkCover W (finalClass id es B) := hcover
        simp only [hb,hc',hcyc,and_self,ite_true,one_mul]
        have hnR : ∀ e∈rootOpts W es B,
            (partOf f e.1,partOf f e.2).1≠(partOf f e.1,partOf f e.2).2 := by
          intro e he hev
          exact (mem_filter.mp he).2 ((partOf_eq f _ _).mp hev)
        have h := reciprocalCert_eval q hq hql (partWeight f) (partWeight_pos f)
          (fun e:Edge V=>(partOf f e.1,partOf f e.2)) (rootOpts W es B) hnR
        have htw : totalWeight (partWeight f)=Fintype.card V := sum_partWeight f
        rw [htw] at h
        exact h
      · unfold markedFiberCert
        simp [hb,hcyc]
    · unfold markedFiberCert
      have hc' : ¬ MarkCover W (finalClass id es B) := hcover
      simp only [hb,hc',and_false,false_and,ite_false,eval₂_zero]
      have hs : ∀ X∈(rej W id es B).powerset, markedSignedTerm q W es (B∪X)=0 := by
        intro X hx
        have hBs : B⊆es.toFinset := hb ▸ accepted_subset_list (ok W) step id es B
        have hR : rej W id es B⊆es.toFinset := rejected_subset_list _ _ _ _ _
        have hA : B∪X⊆es.toFinset := union_subset hBs ((mem_powerset.mp hx).trans hR)
        have hAcc : acc W id es (B∪X)=B := by
          apply (fibre_iff _ _ _ _ _ _ hn hA hb).mpr
          refine ⟨subset_union_left,?_⟩
          intro e he
          rcases mem_union.mp (mem_sdiff.mp he).1 with h|h
          · exact ((mem_sdiff.mp he).2 h).elim
          · exact (mem_powerset.mp hx) h
        have hnCov : ¬MarkCover W (finalClass id es (B∪X)) := fun hc=>
          hcover (cover_of_cover_full W es _ _ hn hA hAcc hc)
        unfold markedSignedTerm
        simp [hnCov]
      rw [sum_eq_zero hs,mul_zero]
  · unfold markedFiberCert
    simp only [hb,false_and,ite_false,eval₂_zero]
    have hfilter : es.toFinset.powerset.filter (fun A=>acc W id es A=B)=∅ := by
      apply filter_eq_empty_iff.mpr
      intro A _ ha
      apply hb
      rw [←ha]
      exact accepted_idem _ _ _ _ _ hn
    rw [hfilter,sum_empty,mul_zero]

noncomputable def markedCert (W:Finset V) (es:List (Edge V)) : ℕ[X] :=
  ∑ B∈es.toFinset.powerset,markedFiberCert W es B

theorem markedCert_eval (q:ℝ) (hq:0<q) (hql:q<1) (W:Finset V)
    (es:List (Edge V)) (hn:es.Nodup) :
    (markedCert W es).eval₂ (Nat.castRingHom ℝ) q =
      qFactorial q (Fintype.card V) * ∑ A∈es.toFinset.powerset,markedSignedTerm q W es A := by
  classical
  unfold markedCert
  change (eval₂RingHom (Nat.castRingHom ℝ) q) _ = _
  rw [map_sum]
  simp_rw [show ∀ B:Finset (Edge V),
      (eval₂RingHom (Nat.castRingHom ℝ) q) (markedFiberCert W es B)=
        (markedFiberCert W es B).eval₂ (Nat.castRingHom ℝ) q from fun _=>rfl,
    markedFiberCert_eval q hq hql W es hn]
  rw [←mul_sum]
  congr 1
  exact sum_fiberwise_of_maps_to
    (s:=es.toFinset.powerset) (t:=es.toFinset.powerset) (g:=acc W id es)
    (fun A _=> mem_powerset.mpr (accepted_subset_list _ _ _ _ _)) (markedSignedTerm q W es)
end QC
