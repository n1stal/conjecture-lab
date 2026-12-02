module
public import QuantumEventCount
public import QuantumDotGroup
public import QuantumGraphCover
@[expose] public section
namespace QuantumCover
noncomputable section
open Finset
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2000000

def groupExp (d:ℕ):ℕ := (3*d-2)^2/2

theorem gramExp_diag_double (n:ℕ):2*gramExp n n=n*n+n := by
  have h:=gramExp_double n n (le_refl _)
  by_cases hn:n=0
  · simp [hn,gramExp]
  · have he:n*(n-1)+n=n*n:=by
      rw [←Nat.mul_add_one,Nat.sub_add_cancel (by omega)]
    nlinarith

theorem imgFiberExp_double (d:ℕ):2*imgFiberExp d=5*d*d+3*d := by
  unfold imgFiberExp
  have h1:=gramExp_diag_double d
  have h2:=gramExp_diag_double (2*d)
  nlinarith

theorem groupExp_lower_double (d:ℕ) (hd:1≤d):9*d*d+3≤2*groupExp d+12*d := by
  unfold groupExp
  have hsub:3*d-2+2=3*d:=by omega
  have he:(3*d-2)^2+12*d=9*d*d+4:=by nlinarith
  have hdiv:(3*d-2)^2≤2*((3*d-2)^2/2)+1:=by omega
  omega

theorem projection_margin (d:ℕ) (hd:24000000≤d):
    projectionExp d+3*d+2≤groupExp d-2 := by
  let w:=d/1000
  have hw:24000≤w:=by dsimp [w];omega
  have hdw:d≤1001*w:=by dsimp [w] at *;omega
  have hwd:w≤d:=by dsimp [w];omega
  have hwlarge:13*d≤w*w:=by
    have hprod:=Nat.mul_le_mul_left w hw
    omega
  have hwsq:w*w≤d*d:=Nat.mul_le_mul hwd hwd
  have hsub:2*d*d+d-w^2+w*w=2*d*d+d:=by
    rw [pow_two]
    apply Nat.sub_add_cancel
    nlinarith [hwsq]
  have himg:=imgFiberExp_double d
  have hg:=groupExp_lower_double d (by omega)
  have he:2*(projectionExp d+3*d+2+2)≤2*groupExp d:=by
    unfold projectionExp
    change 2*(2*d*d+d-w^2+imgFiberExp d+3*d+2+2)≤_
    nlinarith [hsub,himg,hg,hwlarge]
  omega

theorem balanced_margin (d:ℕ) (hd:24000000≤d):
    balancedExp d+6*d+4≤groupExp d-2 := by
  have hg:=groupExp_lower_double d (by omega)
  have hbd:100*balancedExp d≤441*d*d+600*d:=by
    unfold balancedExp
    omega
  have hlarge:201*d≤d*d:=by
    have :=Nat.mul_le_mul_right d (show 201≤d by omega)
    simpa [mul_comm] using this
  have he:100*(balancedExp d+6*d+4+2)≤100*groupExp d:=by
    nlinarith [hbd,hg,hlarge]
  omega

theorem card_union_events {A I:Type*} [Finite A] [Finite I] (p:A→I→Prop) (C:ℕ)
    (h:∀i,Nat.card {a:A // p a i}≤C):
    Nat.card {a:A // ∃i,p a i}≤Nat.card I*C := by
  classical
  let f : {a:A // ∃i,p a i} → Σ i:I,{a:A // p a i} :=
    fun a=>⟨Classical.choose a.property,⟨a.val,Classical.choose_spec a.property⟩⟩
  have hi:Function.Injective f:=by
    intro a b he
    apply Subtype.ext
    exact congrArg (fun x:Σ i:I,{a:A // p a i}=>x.2.val) he
  exact (Nat.card_le_card_of_injective f hi).trans (card_sigma_upper C h)

variable {d:ℕ}
abbrev ProjIndex (d:ℕ) := Fin 3 × Finset (Site d)
abbrev BalIndex (d:ℕ) := Setting (Site d) × (Fin 3 × Fin 3)

def ProjBad (O:DotIso (Site d)) (i:ProjIndex d):Prop := badProjection O i.1 i.2
def BalBad (O:DotIso (Site d)) (i:BalIndex d):Prop := BalancedEvent O i.1 i.2.1 i.2.2

theorem card_proj_index (d:ℕ):Nat.card (ProjIndex d)=3*2^(3*d):=by
  simp [ProjIndex,Nat.card_eq_fintype_card,Site]

theorem card_bal_index (d:ℕ):Nat.card (BalIndex d)≤9*2^(6*d):=by
  have he:Nat.card (BalIndex d)=3^(3*d)*9:=by
    simp [BalIndex,Setting,Nat.card_eq_fintype_card,Site]
  rw [he]
  have hp:3^(3*d)≤4^(3*d):=Nat.pow_le_pow_left (by decide) _
  have h4:4^(3*d)=2^(6*d):=by
    rw [show 4=2^2 by decide,←pow_mul]
    congr 1
    omega
  rw [h4] at hp
  calc
    3^(3*d)*9≤2^(6*d)*9:=Nat.mul_le_mul_right _ hp
    _=9*2^(6*d):=mul_comm _ _

theorem proj_bad_total (hd:24000000≤d)
    (hP:∀i T,Nat.card {O:DotIso (Site d) // badProjection O i T}≤2^(projectionExp d)):
    Nat.card {O:DotIso (Site d) // ∃i:ProjIndex d,ProjBad O i}≤2^(groupExp d-2):=by
  have h:=card_union_events (ProjBad (d:=d)) (2^(projectionExp d))
    (fun i=>hP i.1 i.2)
  rw [card_proj_index] at h
  have h2 : (3*2^(3*d))*2^(projectionExp d)≤2^(projectionExp d+3*d+2):=by
    calc
      _≤(2^2*2^(3*d))*2^(projectionExp d):=by gcongr; decide
      _=_:=by rw [←pow_add,←pow_add];congr 1;omega
  exact h.trans (h2.trans (Nat.pow_le_pow_right (by decide) (projection_margin d hd)))

theorem bal_bad_total (hd:24000000≤d)
    (hB:∀m i j,Nat.card {O:DotIso (Site d) // BalancedEvent O m i j}≤2^(balancedExp d)):
    Nat.card {O:DotIso (Site d) // ∃i:BalIndex d,BalBad O i}≤2^(groupExp d-2):=by
  have h:=card_union_events (BalBad (d:=d)) (2^(balancedExp d))
    (fun i=>hB i.1 i.2.1 i.2.2)
  have h2:(9*2^(6*d))*2^(balancedExp d)≤2^(balancedExp d+6*d+4):=by
    calc
      _≤(2^4*2^(6*d))*2^(balancedExp d):=by gcongr; decide
      _=_:=by rw [←pow_add,←pow_add];congr 1;omega
  exact h.trans ((Nat.mul_le_mul_right _ (card_bal_index d)).trans
    (h2.trans (Nat.pow_le_pow_right (by decide) (balanced_margin d hd))))

theorem exists_good_from_event_bounds (hd:24000000≤d)
    (hP:∀i T,Nat.card {O:DotIso (Site d) // badProjection O i T}≤2^(projectionExp d))
    (hB:∀m i j,Nat.card {O:DotIso (Site d) // BalancedEvent O m i j}≤2^(balancedExp d)):
    ∃ O:DotIso (Site d),GoodProjection O ∧ GoodBalanced O := by
  classical
  have hgroup : 2^(groupExp d)≤Nat.card (DotIso (Site d)):=by
    simpa [groupExp,Site] using card_dotIso_lower (V:=Site d) (by simp [Site];omega)
  have hp:=proj_bad_total (d:=d) hd hP
  have hb:=bal_bad_total (d:=d) hd hB
  let A := {O:DotIso (Site d) // ∃i:ProjIndex d,ProjBad O i}
  let B := {O:DotIso (Site d) // ∃i:BalIndex d,BalBad O i}
  by_contra hn
  have bad : ∀ O:DotIso (Site d),(∃i:ProjIndex d,ProjBad O i) ∨ (∃i:BalIndex d,BalBad O i) := by
    intro O
    have h:¬(GoodProjection O ∧ GoodBalanced O):=fun h=>hn ⟨O,h⟩
    rcases not_and_or.mp h with hp'|hb'
    · left
      unfold GoodProjection at hp'
      push Not at hp'
      obtain ⟨i,T,hh⟩:=hp'
      exact ⟨(i,T),not_le_of_gt hh⟩
    · right
      unfold GoodBalanced at hb'
      push Not at hb'
      obtain ⟨m,i,j,hh⟩:=hb'
      exact ⟨(m,i,j),hh⟩
  let f : DotIso (Site d) → A ⊕ B := fun O =>
    if h:∃i:ProjIndex d,ProjBad O i then Sum.inl ⟨O,h⟩
    else Sum.inr ⟨O,(bad O).resolve_left h⟩
  have hfi:Function.Injective f:=by
    let recover : A⊕B→DotIso (Site d):=Sum.elim Subtype.val Subtype.val
    have hre:Function.LeftInverse recover f:=by intro O; simp [f,recover]; split <;> rfl
    exact hre.injective
  have hcount:=Nat.card_le_card_of_injective f hfi
  rw [Nat.card_sum] at hcount
  change Nat.card A≤_ at hp
  change Nat.card B≤_ at hb
  have htt:Nat.card (DotIso (Site d))≤2^(groupExp d-2)+2^(groupExp d-2):=
    hcount.trans (Nat.add_le_add hp hb)
  have hg2:2≤groupExp d:=by
    have h:=groupExp_lower_double d (by omega)
    nlinarith
  have hpow:2^(groupExp d)=4*2^(groupExp d-2):=by
    calc
      2^(groupExp d)=2^(groupExp d-2+2) := congrArg (fun n:ℕ=>2^n) (by omega)
      _=4*2^(groupExp d-2) := by rw [pow_add]; ring
  have hz:0<2^(groupExp d-2):=by positivity
  omega

theorem graph_from_event_bounds (hd:24000000≤d)
    (hP:∀i T,Nat.card {O:DotIso (Site d) // badProjection O i T}≤2^(projectionExp d))
    (hB:∀m i j,Nat.card {O:DotIso (Site d) // BalancedEvent O m i j}≤2^(balancedExp d)):
    ∃ G:SimpleGraph (Site d), (∃ a b c,graphCovers G a b c) ∧
      ∀ a b c,TwoBasis a b c→¬graphCovers G a b c := by
  obtain ⟨O,hp,hb⟩:=exists_good_from_event_bounds hd hP hB
  exact conditional_graph_refutation O (by omega) hp hb

#print axioms graph_from_event_bounds
end
end QuantumCover
