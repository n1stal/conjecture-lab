module
public import NBCCancel
@[expose] public section
namespace LWWAlgebra
open Finset Classical
open scoped BigOperators
noncomputable section
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
variable {E:Type*} [Fintype E] [DecidableEq E] [LinearOrder E]

def term (M:Matroid E)(A:Finset E)(t:ℤ):ℤ:=(-1:ℤ)^(A.card+rk M A)*t^rk M A

/-- The corrected signed normalized chain polynomial evaluation. The list of
variables runs from the last subset stage to the first. -/
def normEval (M:Matroid E)(A:Finset E):List ℤ→ℤ
  | []=>1
  | t::ts=>∑ B∈A.powerset,term M B t*normEval M B ts

def flatChoices (M:Matroid E)(U:Finset E):Finset (Finset E):=
  U.powerset.filter (flat M)

def goodChoices (M:Matroid E)(L U:Finset E):Finset (Finset E):=
  (U\L).powerset.filter (good M L U)

theorem goodChoices_nonflat_empty (M:Matroid E)(hG:M.E=Set.univ)
    (C U:Finset E)(hCU:C⊆U)(hU:flat M U)(hC:¬flat M C):
    goodChoices M C U=∅ := by
  have hn : ¬cl M C⊆C:=fun h=>hC (Subset.antisymm h (cl_extensive M hG C))
  obtain ⟨e,he,hne⟩:=not_subset.mp hn
  have heU := cl_mono M hCU he
  rw [hU] at heU
  apply eq_empty_iff_forall_notMem.mpr
  intro S hS
  have hg := (mem_filter.mp hS).2
  exact hg.2 e (mem_sdiff.mpr ⟨heU,hne⟩) (cl_mono M subset_union_left he)

theorem pair_reindex (U:Finset E)(f:Finset E→Finset E→ℤ):
    (∑ D∈U.powerset,∑ C∈D.powerset,f C D) =
    ∑ C∈U.powerset,∑ S∈(U\C).powerset,f C (C∪S) := by
  rw [←sum_sigma U.powerset (fun D=>D.powerset) (fun p=>f p.2 p.1),←sum_sigma U.powerset (fun C=>(U\C).powerset) (fun p=>f p.1 (p.1∪p.2))]
  apply sum_bij (fun p _=>⟨p.2,p.1\p.2⟩)
  · intro p hp
    obtain ⟨hD,hC⟩:=mem_sigma.mp hp
    refine mem_sigma.mpr ⟨mem_powerset.mpr ((mem_powerset.mp hC).trans (mem_powerset.mp hD)),mem_powerset.mpr ?_⟩
    exact sdiff_subset_sdiff_left _ (mem_powerset.mp hD)
  · intro p hp q hq h
    obtain ⟨hD,hC⟩:=mem_sigma.mp hp
    obtain ⟨hD',hC'⟩:=mem_sigma.mp hq
    have h1:p.2=q.2:=congrArg Sigma.fst h
    have h2:p.1\p.2=q.1\q.2:=by exact eq_of_heq (Sigma.ext_iff.mp h).2
    have h3:p.1=q.1:=by
      calc
        p.1 = (p.1\p.2)∪p.2 := (sdiff_union_of_subset (mem_powerset.mp hC)).symm
        _ = (q.1\q.2)∪q.2 := by rw [h2,h1]
        _ = q.1 := sdiff_union_of_subset (mem_powerset.mp hC')
    cases p; cases q; simp_all
  · intro p hp
    obtain ⟨hC,hS⟩:=mem_sigma.mp hp
    refine ⟨⟨p.1∪p.2,p.1⟩,mem_sigma.mpr ⟨mem_powerset.mpr (union_subset (mem_powerset.mp hC) ((mem_powerset.mp hS).trans sdiff_subset)),mem_powerset.mpr subset_union_left⟩,?_⟩
    have hdis : Disjoint p.2 p.1:=disjoint_of_subset_left (mem_powerset.mp hS) disjoint_sdiff_self_left
    apply Sigma.ext
    · rfl
    apply heq_of_eq
    ext x
    simp only [mem_sdiff,mem_union]
    constructor
    · rintro ⟨hx|hx,hnot⟩
      · exact False.elim (hnot hx)
      · exact hx
    · intro hx
      exact ⟨Or.inr hx,fun hm=>(disjoint_left.mp hdis hx hm)⟩
  · intro p hp
    obtain ⟨_,hc⟩:=mem_sigma.mp hp
    have he:p.2∪(p.1\p.2)=p.1:=by rw [union_comm,sdiff_union_of_subset (mem_powerset.mp hc)]
    simp [he]

theorem term_pair (M:Matroid E)(C S:Finset E)(hdis:Disjoint C S)(p q:ℤ):
    term M (C∪S) q*term M C p =
    p^rk M C*q^rk M C*relativeTerm M C S q := by
  let d:=rk M (C∪S)-rk M C
  have hd:rk M (C∪S)=rk M C+d:=by
    have hr:=rk_mono M (subset_union_left : C⊆C∪S)
    dsimp [d]; omega
  have hs (n:ℕ):(-1:ℤ)^n*(-1:ℤ)^n=1:=by rw [←pow_add,←two_mul,pow_mul];norm_num
  unfold term relativeTerm
  change (-1:ℤ)^((C∪S).card+rk M (C∪S))*q^rk M (C∪S)*
    ((-1:ℤ)^(C.card+rk M C)*p^rk M C)=p^rk M C*q^rk M C*((-1:ℤ)^S.card*(-1:ℤ)^d*q^d)
  rw [card_union_of_disjoint hdis,hd]
  simp only [pow_add]
  calc
    _ = ((-1:ℤ)^C.card*(-1:ℤ)^C.card)*((-1:ℤ)^rk M C*(-1:ℤ)^rk M C)*
      (p^rk M C*q^rk M C*((-1:ℤ)^S.card*(-1:ℤ)^d*q^d)) := by ring
    _ = _ := by rw [hs,hs,one_mul,one_mul]

theorem normEval_pair (M:Matroid E)(hG:M.E=Set.univ)(U:Finset E)(hU:flat M U)(p q:ℤ)(ts:List ℤ):
    normEval M U (q::p::ts)=
      ∑ C∈flatChoices M U,∑ S∈goodChoices M C U,
        p^rk M C*q^(rk M C+S.card)*normEval M C ts := by
  simp only [normEval,mul_sum]
  rw [pair_reindex]
  calc
    _ = ∑ C∈U.powerset,p^rk M C*q^rk M C*normEval M C ts*
        ∑ S∈(U\C).powerset,relativeTerm M C S q := by
      apply sum_congr rfl
      intro C hC
      rw [mul_sum]
      apply sum_congr rfl
      intro S hS
      rw [←mul_assoc,term_pair M C S (disjoint_of_subset_right (mem_powerset.mp hS) disjoint_sdiff)]
      ring
    _ = ∑ C∈U.powerset,p^rk M C*q^rk M C*normEval M C ts*
        ∑ S∈goodChoices M C U,q^S.card := by
      simp only [relative_sum_good M hG,goodChoices]
    _ = ∑ C∈flatChoices M U,p^rk M C*q^rk M C*normEval M C ts*
        ∑ S∈goodChoices M C U,q^S.card := by
      symm
      apply sum_subset (filter_subset _ _)
      intro C hC hnot
      have hn:¬flat M C:=fun hc=>hnot (mem_filter.mpr ⟨hC,hc⟩)
      rw [goodChoices_nonflat_empty M hG C U (mem_powerset.mp hC) hU hn,sum_empty,mul_zero]
    _ = _ := by
      apply sum_congr rfl
      intro C _
      rw [mul_sum]
      apply sum_congr rfl
      intro S _
      rw [pow_add]
      ring

theorem normEval_one (M:Matroid E)(hG:M.E=Set.univ)(U:Finset E)(t:ℤ):
    normEval M U [t]=∑ S∈goodChoices M ∅ U,t^S.card := by
  simp only [normEval,mul_one,goodChoices,sdiff_empty]
  have h:=relative_sum_good M hG (∅:Finset E) U t
  simp only [sdiff_empty,relativeTerm,empty_union,rk_empty,Nat.sub_zero] at h
  simpa [term,pow_add] using h

#print axioms normEval_pair
end
end LWWAlgebra
