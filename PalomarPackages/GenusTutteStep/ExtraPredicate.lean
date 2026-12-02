module
public import AnchorPredicate
@[expose] public section
namespace GenusTutteStep
open Classical Finset Matroid
noncomputable section
set_option linter.unusedSectionVars false
variable {E:Type*}[Fintype E][DecidableEq E]

theorem extra_predicate_iff {m d:ℕ}(M:Matroid E)(A:Tuple E ((m+3)+d))
    (B:Fin m→Finset E)(L C:Finset E)(s:Fin m→ℕ)
    (req:Fin d→Option (Finset (Fin m)))(v:Finset (Fin m)→ℕ)
    (hB:∀i,A (Fin.castAdd d (clsIdx m i))=B i)
    (hL:A (Fin.castAdd d (loopIdx m))=L)
    (hC:A (Fin.castAdd d (coloopIdx m))=C)
    (hs:∀i,(B i).card=s i)
    (hcover:univ.biUnion B∪L∪C=univ)
    (hd:∀i j,i≠j→Disjoint (B i) (B j))
    (hdl:∀i,Disjoint L (B i))(hdc:∀i,Disjoint C (B i)) :
    extraPredicate s req v (genusProfile M A) ↔
      (∀j,A (Fin.natAdd (m+3) j)=extraJoin B req j) ∧
      (∀j I,req j=some I→labelledRank M B I=v I) := by
  constructor
  · intro he
    have htail(j:Fin d):A (Fin.natAdd (m+3) j)=extraJoin B req j:=by
      have hh:=he j
      unfold extraJoin
      cases hr:req j with
      | none =>
        rw [hr] at hh
        exact card_eq_zero.mp hh
      | some I =>
        rw [hr] at hh
        obtain ⟨_,hI,hLL,hCC⟩:=hh
        apply union_forced B L C _ I hcover
        · intro i
          have h:=hI i
          change (A (Fin.castAdd d (clsIdx m i))∩A (Fin.natAdd (m+3) j)).card=if i∈I then s i else 0 at h
          rw [hB i,←hs i] at h
          exact h
        · change (A (Fin.castAdd d (loopIdx m))∩A (Fin.natAdd (m+3) j)).card=0 at hLL
          rwa [hL] at hLL
        · change (A (Fin.castAdd d (coloopIdx m))∩A (Fin.natAdd (m+3) j)).card=0 at hCC
          rwa [hC] at hCC
    refine ⟨htail,?_⟩
    intro j I hj
    have hh:=he j
    rw [hj] at hh
    have hR:=hh.1
    change rankN M (A (Fin.natAdd (m+3) j))=v I at hR
    rw [htail j] at hR
    simpa [extraJoin,hj,labelledRank] using hR
  · rintro ⟨htail,hreq⟩
    intro j
    cases hr:req j with
    | none =>
      change (A (Fin.natAdd (m+3) j)).card=0
      rw [htail j]
      simp [extraJoin,hr]
    | some I =>
      refine ⟨?_,?_,?_,?_⟩
      · change rankN M (A (Fin.natAdd (m+3) j))=v I
        rw [htail j]
        simpa [extraJoin,hr,labelledRank] using hreq j I hr
      · intro i
        change (A (Fin.castAdd d (clsIdx m i))∩A (Fin.natAdd (m+3) j)).card=if i∈I then s i else 0
        rw [hB i,htail j]
        simpa [extraJoin,hr,hs i] using union_inter_card B I i hd
      · change (A (Fin.castAdd d (loopIdx m))∩A (Fin.natAdd (m+3) j)).card=0
        rw [hL,htail j]
        simpa [extraJoin,hr] using union_group_inter_zero B I L hdl
      · change (A (Fin.castAdd d (coloopIdx m))∩A (Fin.natAdd (m+3) j)).card=0
        rw [hC,htail j]
        simpa [extraJoin,hr] using union_group_inter_zero B I C hdc

theorem request_agrees_iff {m d:ℕ}(J:Finset (Finset (Fin m)))(hJ:J.card≤d)
    (v z:Finset (Fin m)→ℕ):
    (∀j:Fin d,∀I,requestOf J d j=some I→z I=v I) ↔ agrees J v z := by
  constructor
  · intro h I hI
    obtain ⟨j,hj⟩:=(request_some_iff J d hJ I).mp hI
    exact h j I hj
  · intro h j I hj
    exact h I ((request_some_iff J d hJ I).mpr ⟨j,hj⟩)

end
end GenusTutteStep
