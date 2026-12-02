module
public import LiftModel
public import CheegerCoarea
public import Mathlib.Data.Finset.Card
@[expose] public section
namespace JiangPolyanskii
open scoped BigOperators
open Finset
noncomputable section
set_option maxRecDepth 10000
set_option linter.constructorNameAsVariable false
set_option maxHeartbeats 1000000

def cutFibre {N:ℕ} (S:Finset (BlockV N)) (i:Fin 2002) : Finset (Fin N) :=
  univ.filter fun x=>(i,x)∈S

lemma cutFibre_mem {N:ℕ} (S:Finset (BlockV N)) (i:Fin 2002) (x:Fin N) :
    x∈cutFibre S i ↔ (i,x)∈S := by simp [cutFibre]

lemma cutFibre_sum {N:ℕ} (S:Finset (BlockV N)) :
    ∑ i,(cutFibre S i).card=S.card := by
  classical
  have h (i:Fin 2002) : (cutFibre S i).card=(S.filter fun x=>x.1=i).card := by
    have he : (S.filter fun x=>x.1=i).image Prod.snd=cutFibre S i := by
      ext x
      simp [cutFibre]
    rw [←he,Finset.card_image_iff.mpr]
    intro a ha b hb heq
    exact Prod.ext ((mem_filter.mp ha).2.trans (mem_filter.mp hb).2.symm) heq
  simp_rw [h]
  exact (Finset.card_eq_sum_card_fiberwise (s:=S) (t:=univ) (f:=Prod.fst)
    (fun _ _=>mem_univ _)).symm

abbrev CutIndicator (N:ℕ) := LiftEdge × Fin N

def cutPotential {N:ℕ} (b:Bool) (S:Finset (BlockV N)) : Finset (CutIndicator N) :=
  univ.filter fun p=>p.1.val.1.1=b ∧ p.1.val.2.1=b ∧ (p.1.val.1.2,p.2)∈S

def cutHit {N:ℕ} (S:Finset (BlockV N)) (σ:LiftSample N) (p:CutIndicator N) : Prop :=
  (p.1.val.2.2,σ p.1 p.2)∈S

instance {N:ℕ} (S:Finset (BlockV N)) (σ:LiftSample N) (p:CutIndicator N) :
    Decidable (cutHit S σ p) := by unfold cutHit; infer_instance

def cutSuccess {N:ℕ} (b:Bool) (S:Finset (BlockV N)) (σ:LiftSample N) :=
  (cutPotential b S).filter (cutHit S σ)

lemma cutPotential_mem {N:ℕ} (b:Bool) (S:Finset (BlockV N)) (p:CutIndicator N) :
    p∈cutPotential b S ↔ p.1.val.1.1=b ∧ p.1.val.2.1=b ∧ (p.1.val.1.2,p.2)∈S := by
  simp only [cutPotential,mem_filter,mem_univ,true_and]

lemma cutSuccess_mem {N:ℕ} (b:Bool) (S:Finset (BlockV N)) (σ:LiftSample N) (p:CutIndicator N) :
    p∈cutSuccess b S σ ↔ p∈cutPotential b S ∧ cutHit S σ p := by
  simp only [cutSuccess,mem_filter]

attribute [local irreducible] cutPotential cutSuccess

lemma cutPotential_card {N:ℕ} (b:Bool) (S:Finset (BlockV N)) :
    (cutPotential b S).card≤2002*S.card := by
  classical
  let f : CutIndicator N→BlockV N×Fin 2002 := fun p=>((p.1.val.1.2,p.2),p.1.val.2.2)
  have hinj : Set.InjOn f (cutPotential b S : Set (CutIndicator N)) := by
    intro p hp q hq he
    change p∈cutPotential b S at hp
    change q∈cutPotential b S at hq
    have hpm:= (cutPotential_mem b S p).mp hp
    have hqm:= (cutPotential_mem b S q).mp hq
    have hx : p.1.val.1.2=q.1.val.1.2 := congrArg (fun a=>a.1.1) he
    have hy : p.1.val.2.2=q.1.val.2.2 := congrArg (fun a : BlockV N×Fin 2002 =>a.2) he
    have hz : p.2=q.2 := congrArg (fun a=>a.1.2) he
    refine Prod.ext (Subtype.ext (Prod.ext (Prod.ext ?_ hx) (Prod.ext ?_ hy))) hz
    · exact hpm.1.trans hqm.1.symm
    · exact hpm.2.1.trans hqm.2.1.symm
  rw [←Finset.card_image_of_injOn hinj]
  have hsub : (cutPotential b S).image f ⊆ S×ˢ(univ:Finset (Fin 2002)) := by
    intro p hp
    obtain ⟨q,hq,he⟩:=(Finset.mem_image (s:=cutPotential b S) (f:=f) (b:=p)).mp hp
    rw [←he]
    exact mem_product.mpr ⟨((cutPotential_mem b S q).mp hq).2.2,mem_univ _⟩
  simpa [Finset.card_product,mul_comm] using Finset.card_le_card hsub

def directedInternal {N:ℕ} (b:Bool) (S:Finset (BlockV N)) (σ:LiftSample N) :
    Finset (BlockV N×BlockV N) :=
  (S×ˢS).filter fun p=>(blockGraph σ b).Adj p.1 p.2

def orientedInternal {N:ℕ} (b:Bool) (S:Finset (BlockV N)) (σ:LiftSample N) :
    Finset (BlockV N×BlockV N) :=
  (directedInternal b S σ).filter fun p=>baseCode (b,p.1.1)<baseCode (b,p.2.1)

lemma directedInternal_mem {N:ℕ} (b:Bool) (S:Finset (BlockV N)) (σ:LiftSample N) (p:BlockV N×BlockV N) :
    p∈directedInternal b S σ ↔ p.1∈S ∧ p.2∈S ∧ (blockGraph σ b).Adj p.1 p.2 := by
  simp only [directedInternal,mem_filter,mem_product,and_assoc]

lemma cutSuccess_card_internal {N:ℕ} (b:Bool) (S:Finset (BlockV N)) (σ:LiftSample N) :
    (cutSuccess b S σ).card=(orientedInternal b S σ).card := by
  classical
  let f : CutIndicator N→BlockV N×BlockV N := fun p=>
    ((p.1.val.1.2,p.2),(p.1.val.2.2,σ p.1 p.2))
  have hinj : Set.InjOn f (cutSuccess b S σ : Set (CutIndicator N)) := by
    intro p hp q hq he
    change p∈cutSuccess b S σ at hp
    change q∈cutSuccess b S σ at hq
    have hpm:= (cutPotential_mem b S p).mp ((cutSuccess_mem b S σ p).mp hp).1
    have hqm:= (cutPotential_mem b S q).mp ((cutSuccess_mem b S σ q).mp hq).1
    have hx : p.1.val.1.2=q.1.val.1.2 := congrArg (fun a=>a.1.1) he
    have hy : p.1.val.2.2=q.1.val.2.2 := congrArg (fun a=>a.2.1) he
    have hz : p.2=q.2 := congrArg (fun a=>a.1.2) he
    refine Prod.ext (Subtype.ext (Prod.ext (Prod.ext ?_ hx) (Prod.ext ?_ hy))) hz
    · exact hpm.1.trans hqm.1.symm
    · exact hpm.2.1.trans hqm.2.1.symm
  rw [←Finset.card_image_of_injOn hinj]
  apply congrArg Finset.card
  ext p
  constructor
  · intro hp
    obtain ⟨q,hq,rfl⟩:=(Finset.mem_image (s:=cutSuccess b S σ) (f:=f) (b:=p)).mp hp
    have hpot: q∈cutPotential b S := ((cutSuccess_mem b S σ q).mp hq).1
    have hhit: cutHit S σ q := ((cutSuccess_mem b S σ q).mp hq).2
    obtain ⟨h1,h2,hS⟩: q.1.val.1.1=b ∧ q.1.val.2.1=b ∧ (q.1.val.1.2,q.2)∈S :=
      (cutPotential_mem b S q).mp hpot
    have hu : (b,q.1.val.1.2)=q.1.val.1 := Prod.ext h1.symm rfl
    have hv : (b,q.1.val.2.2)=q.1.val.2 := Prod.ext h2.symm rfl
    apply mem_filter.mpr
    refine ⟨mem_filter.mpr ⟨mem_product.mpr ⟨hS,hhit⟩,?_⟩,?_⟩
    · change (liftGraph σ).Adj ((b,q.1.val.1.2),q.2) ((b,q.1.val.2.2),σ q.1 q.2)
      rw [hu,hv]
      exact (lift_adj_oriented σ q.1 q.2 _).mpr rfl
    · change baseCode (b,q.1.val.1.2)<baseCode (b,q.1.val.2.2)
      rw [hu,hv]
      exact q.1.property.2
  · intro hp
    have hi: p∈directedInternal b S σ := (mem_filter.mp hp).1
    have horder:baseCode (b,p.1.1)<baseCode (b,p.2.1) := (mem_filter.mp hp).2
    obtain ⟨hS1,hS2,hadj⟩ := (directedInternal_mem b S σ p).mp hi
    let e:LiftEdge:=⟨((b,p.1.1),(b,p.2.1)),hadj.choose,horder⟩
    have hflip:σ e p.1.2=p.2.2:=(lift_adj_oriented σ e p.1.2 p.2.2).mp hadj
    refine mem_image.mpr ⟨(e,p.1.2),(cutSuccess_mem b S σ _).mpr ⟨?_,?_⟩,?_⟩
    · exact (cutPotential_mem b S _).mpr ⟨rfl,rfl,hS1⟩
    · change (p.2.1,σ e p.1.2)∈S
      rwa [hflip]
    · change ((p.1.1,p.1.2),(p.2.1,σ e p.1.2))=p
      rw [hflip]

lemma directedInternal_card_double {N:ℕ} (b:Bool) (S:Finset (BlockV N)) (σ:LiftSample N) :
    (directedInternal b S σ).card=2*(orientedInternal b S σ).card := by
  classical
  let L:=orientedInternal b S σ
  let U:Finset (BlockV N×BlockV N):=(directedInternal b S σ).filter
    fun p=>baseCode (b,p.2.1)<baseCode (b,p.1.1)
  have hs : L∪U=directedInternal b S σ := by
    ext p
    simp only [L,U,orientedInternal,mem_union,mem_filter]
    constructor
    · rintro (⟨h,_⟩|⟨h,_⟩) <;> exact h
    · intro h
      have hadj: (blockGraph σ b).Adj p.1 p.2 := (mem_filter.mp h).2
      have hne:baseCode (b,p.1.1)≠baseCode (b,p.2.1):=
        fun he=>baseAdj_ne hadj.choose (baseCode_injective he)
      exact (lt_or_gt_of_ne hne).elim (fun hlt=>Or.inl ⟨h,hlt⟩) (fun hgt=>Or.inr ⟨h,hgt⟩)
  have hd : Disjoint L U := by
    apply Finset.disjoint_left.mpr
    intro p hp hq
    exact (not_lt_of_gt (mem_filter.mp hp).2) (mem_filter.mp hq).2
  have hu : L.image Prod.swap=U := by
    ext p
    constructor
    · intro hp
      obtain ⟨q,hq,rfl⟩:=mem_image.mp hp
      have hqi: q∈directedInternal b S σ := (mem_filter.mp hq).1
      obtain ⟨hm,ha⟩:=mem_filter.mp hqi
      obtain ⟨h1,h2⟩:=mem_product.mp hm
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_product.mpr ⟨h2,h1⟩,
        (blockGraph σ b).symm.symm _ _ ha⟩,(mem_filter.mp hq).2⟩
    · intro hp
      have hpi: p∈directedInternal b S σ := (mem_filter.mp hp).1
      obtain ⟨hm,ha⟩:=mem_filter.mp hpi
      obtain ⟨h1,h2⟩:=mem_product.mp hm
      exact mem_image.mpr ⟨p.swap,mem_filter.mpr ⟨mem_filter.mpr ⟨mem_product.mpr ⟨h2,h1⟩,
        (blockGraph σ b).symm.symm _ _ ha⟩,(mem_filter.mp hp).2⟩,by simp⟩
  have hc : U.card=L.card := by
    rw [←hu,Finset.card_image_of_injective]
    exact Prod.swap_injective
  rw [←hs,Finset.card_union_of_disjoint hd,hc]
  change (orientedInternal b S σ).card+(orientedInternal b S σ).card=2*(orientedInternal b S σ).card
  omega

#print axioms cutPotential_card
#print axioms cutSuccess_card_internal
#print axioms directedInternal_card_double
end
end JiangPolyanskii
