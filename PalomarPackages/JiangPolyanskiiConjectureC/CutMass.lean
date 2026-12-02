module
public import CutCounting
public import JointHits
@[expose] public section
namespace JiangPolyanskii
open Finset
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 1000000
set_option maxRecDepth 10000
set_option linter.constructorNameAsVariable false

def cutP {N:ℕ} (S:Finset (BlockV N)) (q:CutIndicator N) : ℝ := (cutFibre S q.1.val.2.2).card / (N:ℝ)

theorem cut_joint {N:ℕ} (S:Finset (BlockV N)) (J:Finset (CutIndicator N)) (hN:0<N) :
    uniformProb (LiftSample N) (fun σ=>∀q∈J,cutHit S σ q) ≤∏ q∈J,cutP S q := by
  classical
  let B (e:LiftEdge):=cutFibre S e.val.2.2
  have h : (fun σ:LiftSample N=>∀q∈J,cutHit S σ q) =
      (fun σ:LiftSample N=>∀q∈J,σ q.1 q.2∈B q.1) := by
    funext σ;apply propext
    simp only [B,cutFibre_mem,cutHit]
  rw [h]
  exact joint_hits J B hN

lemma cutP_nonneg {N:ℕ} (S:Finset (BlockV N)) (q:CutIndicator N) : 0≤cutP S q := by
  unfold cutP; positivity

lemma cutP_le_size {N:ℕ} (S:Finset (BlockV N)) (q:CutIndicator N) :
    cutP S q≤(S.card:ℝ)/N := by
  unfold cutP
  apply div_le_div_of_nonneg_right _ (by positivity)
  have hsum:=cutFibre_sum S
  exact_mod_cast hsum ▸ Finset.single_le_sum (f:=fun i:Fin 2002=>(cutFibre S i).card)
    (fun _ _=>Nat.zero_le _) (mem_univ q.1.val.2.2)

attribute [local irreducible] cutPotential cutSuccess

lemma cut_mass_count {N:ℕ} (b:Bool) (S:Finset (BlockV N)) :
    2*(∑ q∈cutPotential b S,(cutFibre S q.1.val.2.2).card)≤S.card*S.card := by
  classical
  let T : Finset (Σ _q:CutIndicator N, Fin N) :=
    (cutPotential b S).sigma fun q=>cutFibre S q.1.val.2.2
  let f (p:Σ _q:CutIndicator N,Fin N):BlockV N×BlockV N :=
    ((p.1.1.val.1.2,p.1.2),(p.1.1.val.2.2,p.2))
  let A:Finset (BlockV N×BlockV N):=(S×ˢS).filter fun p=>baseCode (b,p.1.1)<baseCode (b,p.2.1)
  have ht : T.card=∑ q∈cutPotential b S,(cutFibre S q.1.val.2.2).card := by
    unfold T; rw [Finset.card_sigma]
  have hi:Set.InjOn f (T : Set (Σ _q:CutIndicator N,Fin N)) := by
    intro p hp q hq he
    change p∈T at hp
    change q∈T at hq
    have hpm:p.1∈cutPotential b S := (Finset.mem_sigma.mp hp).1
    have hqm:q.1∈cutPotential b S := (Finset.mem_sigma.mp hq).1
    have h1 := (cutPotential_mem b S p.1).mp hpm
    have h2 := (cutPotential_mem b S q.1).mp hqm
    have hx:p.1.1.val.1.2=q.1.1.val.1.2 := congrArg (fun a:BlockV N×BlockV N=>a.1.1) he
    have hy:p.1.1.val.2.2=q.1.1.val.2.2 := congrArg (fun a:BlockV N×BlockV N=>a.2.1) he
    have hz:p.1.2=q.1.2 := congrArg (fun a:BlockV N×BlockV N=>a.1.2) he
    have hw:p.2=q.2 := congrArg (fun a:BlockV N×BlockV N=>a.2.2) he
    have he1:p.1=q.1 := Prod.ext (Subtype.ext (Prod.ext
      (Prod.ext (h1.1.trans h2.1.symm) hx) (Prod.ext (h1.2.1.trans h2.2.1.symm) hy))) hz
    cases p; cases q
    simp only at he1 hw
    subst_vars
    rfl
  have hsub:T.image f⊆A := by
    intro a ha
    obtain ⟨p,hp,he⟩:=(Finset.mem_image (s:=T) (f:=f) (b:=a)).mp ha
    rw [←he]
    have hp1:p.1∈cutPotential b S := (Finset.mem_sigma.mp hp).1
    have hp2:p.2∈cutFibre S p.1.1.val.2.2 := (Finset.mem_sigma.mp hp).2
    obtain ⟨h1,h2,h3⟩:=(cutPotential_mem b S p.1).mp hp1
    have hu:(b,p.1.1.val.1.2)=p.1.1.val.1 := Prod.ext h1.symm rfl
    have hv:(b,p.1.1.val.2.2)=p.1.1.val.2 := Prod.ext h2.symm rfl
    apply Finset.mem_filter.mpr
    refine ⟨mem_product.mpr ⟨h3,(cutFibre_mem _ _ _).mp hp2⟩,?_⟩
    change baseCode (b,p.1.1.val.1.2)<baseCode (b,p.1.1.val.2.2)
    rw [hu,hv]
    exact p.1.1.property.2
  have hTA:T.card≤A.card := by rw [←Finset.card_image_of_injOn hi];exact Finset.card_le_card hsub
  let B:=A.image Prod.swap
  have hB:B.card=A.card := Finset.card_image_of_injective _ Prod.swap_injective
  have hd:Disjoint A B := by
    apply Finset.disjoint_left.mpr
    intro p hp hq
    obtain ⟨q,hqa,he⟩:=Finset.mem_image.mp hq
    have ho := (Finset.mem_filter.mp hp).2
    have ho' := (Finset.mem_filter.mp hqa).2
    rw [←he] at ho
    exact (not_lt_of_gt ho') ho
  have hAB:A∪B⊆S×ˢS := by
    intro p hp
    rcases Finset.mem_union.mp hp with ha|hb
    · exact (Finset.mem_filter.mp ha).1
    · obtain ⟨q,hq,rfl⟩:=Finset.mem_image.mp hb
      obtain ⟨h1,h2⟩:=mem_product.mp (Finset.mem_filter.mp hq).1
      exact mem_product.mpr ⟨h2,h1⟩
  have hc:=Finset.card_le_card hAB
  rw [Finset.card_union_of_disjoint hd,hB,Finset.card_product] at hc
  omega

theorem cut_mass_le {N:ℕ} (b:Bool) (S:Finset (BlockV N)) (hN:0<N)
    (hhalf:2*S.card≤2002*N) :
    ∑q∈cutPotential b S,cutP S q≤501*(S.card:ℝ) := by
  have ht: (∑ q∈cutPotential b S,cutP S q) =
      ((∑q∈cutPotential b S,(cutFibre S q.1.val.2.2).card:ℕ):ℝ)/N := by
    simp only [cutP,Nat.cast_sum,div_eq_mul_inv,Finset.sum_mul]
  rw [ht]
  have h1 : (2:ℝ)*((∑q∈cutPotential b S,(cutFibre S q.1.val.2.2).card:ℕ):ℝ)≤(S.card:ℝ)*S.card := by
    exact_mod_cast cut_mass_count b S
  have h2:(2:ℝ)*S.card≤2002*N:=by exact_mod_cast hhalf
  have h3:=mul_le_mul_of_nonneg_right h2 (show (0:ℝ)≤S.card by positivity)
  apply (div_le_iff₀ (by positivity : (0:ℝ)<N)).mpr
  nlinarith [mul_nonneg (show (0:ℝ)≤N by positivity) (show (0:ℝ)≤S.card by positivity)]

#print axioms cut_joint
#print axioms cut_mass_le
end
end JiangPolyanskii
