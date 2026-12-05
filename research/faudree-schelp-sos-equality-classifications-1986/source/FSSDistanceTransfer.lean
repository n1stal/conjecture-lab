module
public import FSSFreeEdge
public import FSSSelectors
@[expose] public section
namespace FSS1986
open Finset
open scoped Classical

noncomputable def diffOnSet {q:ℕ} (U:Finset (Fin q))
    (a b:Fin q→Bool) : Finset (Fin q) := U.filter (fun i=>a i≠b i)

noncomputable def diffOn {q:ℕ} (U:Finset (Fin q)) (a b:Fin q→Bool) : ℕ :=
  (diffOnSet U a b).card

theorem diffOn_mono {q:ℕ} {U T:Finset (Fin q)} (h:U⊆T) (a b:Fin q→Bool) :
    diffOn U a b≤diffOn T a b := by
  apply card_le_card
  intro i hi
  obtain ⟨hi,hne⟩:=mem_filter.mp hi
  exact mem_filter.mpr ⟨h hi,hne⟩

theorem diffOn_symm {q:ℕ} (U:Finset (Fin q)) (a b:Fin q→Bool) :
    diffOn U a b=diffOn U b a := by
  unfold diffOn diffOnSet
  congr 1
  ext i; simp [ne_comm]

theorem diffOn_triangle {q:ℕ} (U:Finset (Fin q)) (a b c:Fin q→Bool) :
    diffOn U a c≤diffOn U a b+diffOn U b c := by
  have hs : diffOnSet U a c⊆diffOnSet U a b ∪ diffOnSet U b c := by
    intro i hi
    obtain ⟨hi,hac⟩:=mem_filter.mp hi
    by_cases hab:a i=b i
    · exact mem_union.mpr (Or.inr (mem_filter.mpr ⟨hi,fun he=>hac (hab.trans he)⟩))
    · exact mem_union.mpr (Or.inl (mem_filter.mpr ⟨hi,hab⟩))
  exact (card_le_card hs).trans (Finset.card_union_le _ _)

theorem diffOn_one_le {q:ℕ} {U:Finset (Fin q)} {a b:Fin q→Bool}
    (h:OneDiffOn U a b) : diffOn U a b≤1 := by
  classical
  by_contra! hn
  have htwo : 2≤(diffOnSet U a b).card:=by exact hn
  obtain ⟨i,hi⟩:=(card_pos.mp (by omega : 0<(diffOnSet U a b).card))
  have he:((diffOnSet U a b).erase i).card = (diffOnSet U a b).card-1 :=
    card_erase_of_mem hi
  obtain ⟨j,hj⟩:=card_pos.mp (show 0<((diffOnSet U a b).erase i).card by omega)
  have hji := (mem_erase.mp hj).1
  have hj' := (mem_filter.mp (mem_erase.mp hj).2)
  have hi' := mem_filter.mp hi
  exact hj'.2 (h i hi'.1 j hj'.1 hji.symm hi'.2)

theorem diffOn_pos_of_ne {q:ℕ} {U:Finset (Fin q)} {a b:Fin q→Bool}
    {i:Fin q} (hi:i∈U) (hne:a i≠b i) : 0<diffOn U a b :=
  card_pos.mpr ⟨i,mem_filter.mpr ⟨hi,hne⟩⟩

noncomputable def toggleSet {q:ℕ} (S:Finset (Fin q)) (a:Fin q→Bool) :
    Fin q→Bool := fun i=>if i∈S then !a i else a i

theorem toggleSet_full_dist {q:ℕ} (S:Finset (Fin q)) (a:Fin q→Bool) :
    diffOn univ (toggleSet S a) a=S.card := by
  have he:diffOnSet univ (toggleSet S a) a=S := by
    ext i
    by_cases hi:i∈S <;> cases ha:a i <;> simp [diffOnSet,toggleSet,hi,ha]
  rw [diffOn,he]

/-- Realize a cross-distance violating the bound by allocating distinct
equal coordinates to the two radius-r changes. No analytic assumptions. -/
theorem inflate_distance {q r s:ℕ} (U:Finset (Fin q)) (a b:Fin q→Bool)
    (hU:s<U.card) (hBad:s<diffOn U a b+2*r) :
    ∃a' b':Fin q→Bool,diffOn univ a' a≤r ∧ diffOn univ b' b≤r ∧
      s<diffOn U a' b' := by
  classical
  by_cases h0:s<diffOn U a b
  · exact ⟨a,b,by simp [diffOn,diffOnSet],by simp [diffOn,diffOnSet],h0⟩
  let D:=diffOnSet U a b
  let E:=U.filter (fun i=>a i=b i)
  have hd: D.card=diffOn U a b:=rfl
  have hsplit:D.card+E.card=U.card := by
    simpa [D,E,diffOnSet] using
      (Finset.card_filter_add_card_filter_not (s:=U) (p:=fun i=>a i≠b i))
  let t:=s+1-D.card
  have ht:t≤E.card:=by dsimp [t]; omega
  have htR:t≤2*r:=by dsimp [t]; omega
  obtain ⟨W,hWE,hWc⟩:=Finset.exists_subset_card_eq ht
  obtain ⟨P,hPW,hPc⟩:=Finset.exists_subset_card_eq
    (show min r t≤W.card by rw [hWc]; exact min_le_right _ _)
  let Q:=W\P
  have hQc:Q.card=t-min r t := by
    change (W\P).card=t-min r t
    rw [card_sdiff_of_subset hPW,hWc,hPc]
  have hPr:P.card≤r:=by rw [hPc]; exact min_le_left _ _
  have hQr:Q.card≤r:=by rw [hQc]; omega
  let a':=toggleSet P a
  let b':=toggleSet Q b
  have hPU:P⊆E:=hPW.trans hWE
  have hQU:Q⊆E:=(sdiff_subset : Q⊆W).trans hWE
  have hDis:Disjoint P Q := by
    apply disjoint_left.mpr
    intro i hi hj
    exact (mem_sdiff.mp hj).2 hi
  have hUnion:P∪Q=W := by
    ext i
    simp only [Q,mem_union,mem_sdiff]
    constructor
    · rintro (hp|h)
      · exact hPW hp
      · exact h.1
    · intro hw
      by_cases hp:i∈P
      · exact Or.inl hp
      · exact Or.inr ⟨hw,hp⟩
  have hDW:Disjoint D W := by
    apply disjoint_left.mpr
    intro i hi hw
    exact (mem_filter.mp hi).2 (mem_filter.mp (hWE hw)).2
  have hNew:diffOnSet U a' b'=D∪W := by
    ext i
    by_cases hp:i∈P
    · have hiE:=mem_filter.mp (hPU hp)
      have hq:i∉Q:=fun h=>disjoint_left.mp hDis hp h
      have hw:i∈W:=hPW hp
      cases ha:a i <;> cases hb:b i <;>
        simp_all [diffOnSet,toggleSet,a',b',D,hiE.1,hp,hq,hw]
    · by_cases hq:i∈Q
      · have hiE:=mem_filter.mp (hQU hq)
        have hw:i∈W:=(mem_sdiff.mp hq).1
        cases ha:a i <;> cases hb:b i <;>
          simp_all [diffOnSet,toggleSet,a',b',D,hiE.1,hp,hq,hw]
      · have hw:i∉W:=by
          intro hh
          have hh':i∈P∪Q:=by rwa [hUnion]
          exact (mem_union.mp hh').elim hp hq
        simp [diffOnSet,toggleSet,a',b',D,hp,hq,hw]
  have hdist:diffOn U a' b'=D.card+t := by
    rw [diffOn,hNew,card_union_of_disjoint hDW,hWc]
  refine ⟨a',b',?_,?_,?_⟩
  · simpa [a',toggleSet_full_dist] using hPr
  · simpa [b',toggleSet_full_dist] using hQr
  · rw [hdist]
    dsimp [t]
    omega

/-- Canonical finite projection onto the unchanged local inputs. -/
noncomputable def sameInputSet {q : ℕ} {Q : Fin q→Type*} (x y:∀i,Q i) :
    Finset (Fin q) := @Finset.filter _ (fun i=>x i=y i)
      (fun _=>Classical.propDecidable _) univ

@[simp] theorem mem_sameInputSet {q : ℕ} {Q : Fin q→Type*} (x y:∀i,Q i)
    (i:Fin q) : i∈sameInputSet x y ↔ x i=y i := by
  simp [sameInputSet]

@[simp] theorem sameInputSet_self {q : ℕ} {Q : Fin q→Type*} (x:∀i,Q i) :
    sameInputSet x x=univ := by
  ext i; simp

/-- Agreement count for actual words, not an assumed quotient property. -/
theorem agree_count_assemble {q:ℕ} {V:Fin q→Type*} [∀i,DecidableEq (V i)]
    (head:∀i,V i) (x y:Input V head) (a b:Fin q→Bool) :
    (agreeSet (assemble head x a) (assemble head y b)).card+
      diffOn (sameInputSet x y) a b=q := by
  classical
  have he:diffOnSet (sameInputSet x y) a b=
      univ \ agreeSet (assemble head x a) (assemble head y b) := by
    ext i
    simp [diffOnSet,agreeSet,blockAgree_assemble,not_or]
  rw [diffOn,he]
  have hh:=Finset.card_sdiff_add_card_eq_card
    (show agreeSet (assemble head x a) (assemble head y b)⊆univ from subset_univ _)
  rw [card_univ,Fintype.card_fin] at hh
  omega

/-- Off-free mismatch count is equivalent to distance at most r from some
actual center edge word, including r=0. -/
theorem edge_neighborhood_iff {q r:ℕ} (j:Fin q) (c a:Fin q→Bool) :
    diffOn (univ.erase j) a c≤r ↔
      ∃b,EdgeWord j c b ∧ diffOn univ a b≤r := by
  classical
  constructor
  · intro h
    let b:=freeWord j c (a j)
    refine ⟨b,edgeWord_freeWord j c _,?_⟩
    have he:diffOnSet univ a b=diffOnSet (univ.erase j) a c := by
      ext i
      by_cases hi:i=j
      · subst i; simp [diffOnSet,b]
      · simp [diffOnSet,b,freeWord,hi]
    simpa [diffOn,he] using h
  · rintro ⟨b,hb,hDist⟩
    have hs:diffOnSet (univ.erase j) a c⊆diffOnSet univ a b := by
      intro i hi
      obtain ⟨hi,hne⟩:=mem_filter.mp hi
      have hnot: i≠j:=(mem_erase.mp hi).1
      exact mem_filter.mpr ⟨mem_univ _,by rw [hb i hnot]; exact hne⟩
    exact (card_le_card hs).trans hDist

end FSS1986
