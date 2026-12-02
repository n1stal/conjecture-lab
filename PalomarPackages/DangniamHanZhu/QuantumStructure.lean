module
public import QuantumCore

@[expose] public section
namespace QuantumCover
noncomputable section
open Finset
open LinearMap
set_option linter.unusedSectionVars false
variable {d:ℕ}

def Near (m:Setting (Site d)) (i:Fin 3) : Prop :=
  100*(changed m i).card<d

def TwoBasis (a b c:Setting (Site d)) : Prop :=
  ∀ v,a v=b v ∨ a v=c v ∨ b v=c v

def Covers (O:DotIso (Site d)) (a b c:Setting (Site d)) : Prop :=
  test O a ⊔ test O b ⊔ test O c = ⊤

def GoodDim (O:DotIso (Site d)) : Prop :=
  (∀ m,1000*Module.finrank K (test O m)≤1002*d) ∧
  (∀ m,(∀ i,¬ Near m i)→1000*Module.finrank K (test O m)≤992*d)

theorem ambient_rank (d:ℕ) : Module.finrank K (Vec (Site d))=3*d := by simp [Site]

theorem homogeneous_cover (O:DotIso (Site d)) :
    Covers O (fun _=>0) (fun _=>1) (fun _=>2) := by
  unfold Covers
  rw [homogeneous_eq,homogeneous_eq,homogeneous_eq]
  apply top_unique
  intro x _
  have hx0 : blockMask d 0 x∈blockSpace d 0 := by
    apply (mem_supportSpace _ _).mpr
    intro v hv
    have hh:v.1≠0:=by simpa using hv
    simp [blockMask_apply,hh]
  have hx1 : blockMask d 1 x∈blockSpace d 1 := by
    apply (mem_supportSpace _ _).mpr
    intro v hv
    have hh:v.1≠1:=by simpa using hv
    simp [blockMask_apply,hh]
  have hx2 : blockMask d 2 x∈blockSpace d 2 := by
    apply (mem_supportSpace _ _).mpr
    intro v hv
    have hh:v.1≠2:=by simpa using hv
    simp [blockMask_apply,hh]
  have hsum : blockMask d 0 x+blockMask d 1 x+blockMask d 2 x=x := by
    ext v
    have hv : v.1=0 ∨ v.1=1 ∨ v.1=2 := by omega
    rcases hv with h|h|h <;> simp [Pi.add_apply,blockMask_apply,h]
  exact Submodule.mem_sup.mpr ⟨_,Submodule.mem_sup.mpr ⟨_,hx0,_,hx1,rfl⟩,_,hx2,hsum⟩

theorem near_inf_bound (O:DotIso (Site d)) (a b:Setting (Site d)) (i:Fin 3) :
    d≤Module.finrank K (test O a ⊓ test O b : Submodule K (Vec (Site d)))+
       (changed a i).card+(changed b i).card := by
  let S := changed a i ∪ changed b i
  let f : blockSpace d i →ₗ[K] Vec S :=
    (restrictLin S).comp (O.val.toLinearMap.comp (blockSpace d i).subtype)
  have hdim:=LinearMap.finrank_range_add_finrank_ker f
  rw [block_finrank] at hdim
  have hrange : Module.finrank K (LinearMap.range f)≤S.card := by
    simpa using (Submodule.finrank_le (LinearMap.range f))
  have hsub : (LinearMap.ker f).map (blockSpace d i).subtype ≤ test O a ⊓ test O b := by
    intro x hx
    obtain ⟨y,hy,rfl⟩:=Submodule.mem_map.mp hx
    have hz : ∀ v∈S,O.val (y:Vec (Site d)) v=0 := by
      intro v hv
      have hh:=congrFun (LinearMap.mem_ker.mp hy) ⟨v,hv⟩
      simpa [f,restrictLin] using hh
    refine ⟨test_of_block_zeros O a i y y.property ?_,test_of_block_zeros O b i y y.property ?_⟩
    · intro v hv
      exact hz v (mem_union_left _ hv)
    · intro v hv
      exact hz v (mem_union_right _ hv)
  have hfin:=Submodule.finrank_mono hsub
  rw [Submodule.finrank_map_subtype_eq] at hfin
  have hcard : S.card≤(changed a i).card+(changed b i).card:=card_union_le _ _
  omega

theorem cover_rank (O:DotIso (Site d)) (a b c:Setting (Site d)) (h:Covers O a b c) :
    3*d≤Module.finrank K (test O a)+Module.finrank K (test O b)+Module.finrank K (test O c) := by
  have hab:=Submodule.finrank_add_le_finrank_add_finrank (test O a) (test O b)
  have habc:=Submodule.finrank_add_le_finrank_add_finrank (test O a⊔test O b) (test O c)
  unfold Covers at h
  rw [h,finrank_top,ambient_rank] at habc
  omega

theorem cover_rank_inf (O:DotIso (Site d)) (a b c:Setting (Site d)) (h:Covers O a b c) :
    3*d+Module.finrank K (test O a⊓test O b : Submodule K (Vec (Site d)))≤
      Module.finrank K (test O a)+Module.finrank K (test O b)+Module.finrank K (test O c) := by
  have hab:=Submodule.finrank_sup_add_finrank_inf_eq (test O a) (test O b)
  have habc:=Submodule.finrank_add_le_finrank_add_finrank (test O a⊔test O b) (test O c)
  unfold Covers at h
  rw [h,finrank_top,ambient_rank] at habc
  omega

theorem cover_swap (O:DotIso (Site d)) (a b c:Setting (Site d)) (h:Covers O a b c) :
    Covers O a c b := by simpa [Covers,sup_comm,sup_left_comm,sup_assoc] using h

theorem cover_cycle (O:DotIso (Site d)) (a b c:Setting (Site d)) (h:Covers O a b c) :
    Covers O b c a := by simpa [Covers,sup_comm,sup_left_comm,sup_assoc] using h

theorem every_cover_near (O:DotIso (Site d)) (hd:0<d) (hg:GoodDim O)
    (a b c:Setting (Site d)) (h:Covers O a b c) : ∃ i,Near a i := by
  by_contra hn
  have hfa:=hg.2 a (fun i hi=>hn ⟨i,hi⟩)
  have hfb:=hg.1 b
  have hfc:=hg.1 c
  have ht:=cover_rank O a b c h
  omega

theorem distinct_near_types (O:DotIso (Site d)) (_hd:0<d) (hg:GoodDim O)
    (a b c:Setting (Site d)) (h:Covers O a b c)
    (i j:Fin 3) (ha:Near a i) (hb:Near b j) : i≠j := by
  intro hij
  subst j
  have hinf:=near_inf_bound O a b i
  have hsum:=cover_rank_inf O a b c h
  have hfa:=hg.1 a
  have hfb:=hg.1 b
  have hfc:=hg.1 c
  unfold Near at ha hb
  omega

theorem no_two_basis_triple (O:DotIso (Site d)) (hd:0<d) (hg:GoodDim O)
    (a b c:Setting (Site d)) (h:Covers O a b c) : ¬ TwoBasis a b c := by
  obtain ⟨i,hi⟩:=every_cover_near O hd hg a b c h
  obtain ⟨j,hj⟩:=every_cover_near O hd hg b c a (cover_cycle O a b c h)
  obtain ⟨k,hk⟩:=every_cover_near O hd hg c a b (cover_cycle O b c a (cover_cycle O a b c h))
  have hij:=distinct_near_types O hd hg a b c h i j hi hj
  have hik:=distinct_near_types O hd hg a c b (cover_swap O a b c h) i k hi hk
  have hjk:=distinct_near_types O hd hg b c a (cover_cycle O a b c h) j k hj hk
  let S:= changed a i ∪ changed b j ∪ changed c k
  have hS : S.card≤(changed a i).card+(changed b j).card+(changed c k).card :=
    (card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _)
  have hct : S.card< Fintype.card (Site d) := by
    unfold Near at hi hj hk
    simp only [Site,Fintype.card_prod,Fintype.card_fin]
    omega
  have hnc:S≠univ := by
    intro he
    rw [he,card_univ] at hct
    omega
  obtain ⟨v,hv⟩ : ∃ v:Site d,v∉S := by
    by_contra hn
    push Not at hn
    exact hnc (eq_univ_of_forall hn)
  have ha : a v=i := by
    by_contra hh
    apply hv
    exact mem_union_left _ (mem_union_left _ (by simpa using hh))
  have hb : b v=j := by
    by_contra hh
    apply hv
    exact mem_union_left _ (mem_union_right _ (by simpa using hh))
  have hc : c v=k := by
    by_contra hh
    apply hv
    exact mem_union_right _ (by simpa using hh)
  intro htwo
  have hval:=htwo v
  rw [ha,hb,hc] at hval
  exact hval.elim hij (fun hh=>hh.elim hik hjk)

theorem abstract_refutation (O:DotIso (Site d)) (hd:0<d) (hg:GoodDim O) :
    (∃ a b c,Covers O a b c) ∧
      ∀ a b c,TwoBasis a b c→¬ Covers O a b c := by
  refine ⟨⟨fun _=>0,fun _=>1,fun _=>2,homogeneous_cover O⟩,?_⟩
  intro a b c htwo h
  exact no_two_basis_triple O hd hg a b c h htwo

#print axioms abstract_refutation
end
end QuantumCover
