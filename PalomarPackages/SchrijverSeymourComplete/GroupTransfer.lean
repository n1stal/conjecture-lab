module
public import AnyGroups
public import Mathlib.Algebra.Group.Pointwise.Finset.Basic
@[expose] public section
namespace DeterminantalKneser
open Set Finset
open scoped Pointwise
noncomputable section
set_option linter.unusedSectionVars false
variable {G Q:Type*} [AddCommGroup G] [AddCommGroup Q] [DecidableEq G] [DecidableEq Q]

/-- A finite set of tests sufficient to detect exact size, exact period
subgroup, and all label-coset coincidences after passing to a quotient. -/
def testSet (S L:Finset G):Finset G:=
  S ∪ (S-S) ∪ ((S-S)+S) ∪ (L-L)

lemma test_self {S L:Finset G}{s:G}(h:s∈S):s∈testSet S L:=by
  unfold testSet; exact mem_union_left _ (mem_union_left _ (mem_union_left _ h))

lemma test_diff {S L:Finset G}{s t:G}(hs:s∈S)(ht:t∈S):s-t∈testSet S L:=by
  unfold testSet
  exact mem_union_left _ (mem_union_left _ (mem_union_right _ (Finset.sub_mem_sub hs ht)))

lemma test_triple {S L:Finset G}{s t u:G}(hs:s∈S)(ht:t∈S)(hu:u∈S):
    s-t+u∈testSet S L:=by
  unfold testSet
  exact mem_union_left _ (mem_union_right _ (Finset.add_mem_add (Finset.sub_mem_sub hs ht) hu))

lemma test_labels {S L:Finset G}{s t:G}(hs:s∈L)(ht:t∈L):s-t∈testSet S L:=by
  unfold testSet
  exact mem_union_right _ (Finset.sub_mem_sub hs ht)

lemma any_period_mem (S:Finset G)(g:G):
    g∈weightStab S ↔ ∀ s:G,s∈S ↔ g+s∈S:=Iff.rfl

lemma any_inclusion_period (S:Finset G)(g:G)(h:∀s∈S,g+s∈S):g∈weightStab S:=by
  classical
  have hsub:S.image (fun s=>g+s)⊆S:=by
    rintro x hx
    obtain ⟨y,hy,rfl⟩:=Finset.mem_image.mp hx
    exact h y hy
  have hc:(S.image (fun s=>g+s)).card=S.card:=Finset.card_image_of_injective S (fun _ _ h=>add_left_cancel h)
  have he:S.image (fun s=>g+s)=S:=Finset.eq_of_subset_of_card_le hsub hc.ge
  intro s
  constructor
  · exact h s
  · intro hs
    rw [←he] at hs
    obtain ⟨t,ht,hEq⟩:=Finset.mem_image.mp hs
    exact (add_left_cancel hEq) ▸ ht

lemma period_test {S L:Finset G}(hS:S.Nonempty){g:G}(hg:g∈weightStab S):
    g∈testSet S L:=by
  obtain ⟨s,hs⟩:=hS
  have ht:=((any_period_mem S g).mp hg s).mp hs
  have h:=test_diff (L:=L) ht hs
  simpa using h

theorem period_image_iff {S L:Finset G}(hS:S.Nonempty)(f:G→+Q)
    (hf:Set.InjOn f (testSet S L:Set G))(q:Q):
    q∈weightStab (S.image f) ↔ ∃ g∈weightStab S,f g=q:=by
  constructor
  · intro hq
    obtain ⟨s,hs⟩:=hS
    have hfs:f s∈S.image f:=Finset.mem_image_of_mem f hs
    have ht:=((any_period_mem _ q).mp hq (f s)).mp hfs
    obtain ⟨t,ht,he⟩:=Finset.mem_image.mp ht
    let g:=t-s
    have hg:f g=q:=by rw [map_sub,he,add_sub_cancel_right]
    refine ⟨g,any_inclusion_period S g ?_,hg⟩
    intro u hu
    have hu':q+f u∈S.image f:=((any_period_mem _ q).mp hq (f u)).mp (Finset.mem_image_of_mem f hu)
    obtain ⟨v,hv,hv'⟩:=Finset.mem_image.mp hu'
    have he':f (g+u)=f v:=by rw [map_add,hg,hv']
    have h1:g+u∈testSet S L:=test_triple ht hs hu
    have h2:v∈testSet S L:=test_self hv
    exact (hf h1 h2 he') ▸ hv
  · rintro ⟨g,hg,rfl⟩
    apply any_inclusion_period
    intro y hy
    obtain ⟨s,hs,rfl⟩:=Finset.mem_image.mp hy
    rw [←map_add]
    exact Finset.mem_image_of_mem f (((any_period_mem S g).mp hg s).mp hs)

theorem period_card_eq {S L:Finset G}(hS:S.Nonempty)(f:G→+Q)
    (hf:Set.InjOn f (testSet S L:Set G)):
    Nat.card (weightStab S)=Nat.card (weightStab (S.image f)):=by
  classical
  let h:weightStab S→weightStab (S.image f):=fun g=>⟨f g,(period_image_iff hS f hf _).mpr ⟨g,g.property,rfl⟩⟩
  have hi:Function.Injective h:=by
    intro x y he
    apply Subtype.ext
    exact hf (period_test (L:=L) hS x.property) (period_test (L:=L) hS y.property) (congrArg Subtype.val he)
  have hs:Function.Surjective h:=by
    intro y
    obtain ⟨g,hg,he⟩:=(period_image_iff hS f hf y.val).mp y.property
    exact ⟨⟨g,hg⟩,Subtype.ext he⟩
  exact Nat.card_congr (Equiv.ofBijective h ⟨hi,hs⟩)

theorem label_period_iff {S L:Finset G}(hS:S.Nonempty)(f:G→+Q)
    (hf:Set.InjOn f (testSet S L:Set G)){x y:G}(hx:x∈L)(hy:y∈L):
    x-y∈weightStab S ↔ f x-f y∈weightStab (S.image f):=by
  rw [←map_sub]
  constructor
  · intro h
    exact (period_image_iff hS f hf _).mpr ⟨x-y,h,rfl⟩
  · intro h
    obtain ⟨g,hg,he⟩:=(period_image_iff hS f hf _).mp h
    have hEq:g=x-y:=hf (period_test hS hg) (test_labels hx hy) he
    exact hEq ▸ hg

variable {E:Type*} [Fintype E] [DecidableEq E]

/-- The rank expression and cardinality are exactly preserved by any
homomorphism injective on the finite test set. -/
theorem transfer_values (M:Matroid E)(w:E→G)(f:G→+Q)
    (hf:Set.InjOn f (testSet (anyBaseSums M w) ((Finset.univ:Finset E).image w):Set G)):
    (anyBaseSums M (f∘w)).card=(anyBaseSums M w).card ∧
    Nat.card (weightStab (anyBaseSums M (f∘w)))=Nat.card (weightStab (anyBaseSums M w)) ∧
    activeRankSum M (f∘w) (weightStab (anyBaseSums M (f∘w)))=
      activeRankSum M w (weightStab (anyBaseSums M w)):=by
  let S:=anyBaseSums M w
  let L:=(Finset.univ:Finset E).image w
  have hS:=anyBaseSums_nonempty M w
  rw [anyBaseSums_map]
  refine ⟨Finset.card_image_of_injOn (fun _ hx _ hy he=>hf (test_self hx) (test_self hy) he), (period_card_eq hS f hf).symm,?_⟩
  have h:∀e:E,weightClass (f∘w) (weightStab (S.image f)) e=weightClass w (weightStab S) e:=by
    intro e
    ext x
    simp only [weightClass,Finset.mem_filter,Finset.mem_univ,true_and,Function.comp_apply]
    exact (label_period_iff hS f hf (Finset.mem_image_of_mem w (mem_univ x)) (Finset.mem_image_of_mem w (mem_univ e))).symm
  unfold activeRankSum activeClasses
  change (∑ A∈univ.image (weightClass (f∘w) (weightStab (S.image f))),(M.eRk (A:Set E)).toNat)=_
  have hh:weightClass (f∘w) (weightStab (S.image f))=weightClass w (weightStab S):=funext h
  rw [hh]

#print axioms transfer_values
end
end DeterminantalKneser
