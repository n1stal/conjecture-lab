module
public import RecskiRankFormula
@[expose] public section
namespace RecskiRank
open Set Finset Submodule Module
noncomputable section
set_option linter.unusedSectionVars false
variable {K E V1 V2 W : Type*} [Field K] [Fintype E] [DecidableEq E]
variable [AddCommGroup V1] [Module K V1] [Module.Finite K V1]
variable [AddCommGroup V2] [Module K V2] [Module.Finite K V2]
variable [AddCommGroup W] [Module K W] [Module.Finite K W]

lemma restrict_rep (v:E→W) (u1:E→V1) (u2:E→V2)
    (hRep:RepresentsUnion (K:=K) v u1 u2) (X:Set E) :
    RepresentsUnion (K:=K) (fun e:↥X=>v e.val) (fun e:↥X=>u1 e.val) (fun e:↥X=>u2 e.val) := by
  intro Y
  let T : Set E := Subtype.val '' Y
  let p : ↥Y → ↥T := fun e=>⟨e.val.val,⟨e.val,e.property,rfl⟩⟩
  have hp:Function.Bijective p := by
    constructor
    · intro a b h
      apply Subtype.ext;apply Subtype.ext
      exact congrArg (fun z:↥T=>z.val) h
    · intro e
      obtain ⟨x,hx,hx'⟩:=e.property
      exact ⟨⟨x,hx⟩,Subtype.ext hx'⟩
  let eqv:=Equiv.ofBijective p hp
  have hf: (fun e:↥T=>v e.val)∘eqv = (fun e:↥Y=>v e.val.val):=rfl
  change LinearIndependent K (fun e:↥Y=>v e.val.val) ↔ _
  rw [←hf,linearIndependent_equiv eqv,hRep T]
  constructor
  · rintro ⟨a,ha⟩
    exact ⟨a∘eqv,(linearIndependent_equiv eqv).mpr ha⟩
  · rintro ⟨a,ha⟩
    let a' : ↥T→Bool := a∘eqv.symm
    refine ⟨a',?_⟩
    apply (linearIndependent_equiv eqv).mp
    convert ha using 1
    funext e
    change pure u1 u2 e.val.val (a (eqv.symm (eqv e))) = _
    rw [eqv.symm_apply_apply]
    rfl

lemma vrank_restrict {V:Type*} [AddCommGroup V] [Module K V]
    (u:E→V) (X:Set E) (Y:Set ↥X):
    vrank (K:=K) (fun e:↥X=>u e.val) Y=vrank (K:=K) u (Subtype.val '' Y) := by
  unfold vrank
  rw [Set.image_image]

lemma rank_upper_restrict (v:E→W) (u1:E→V1) (u2:E→V2)
    (hRep:RepresentsUnion (K:=K) v u1 u2) (X S:Finset E) (hS:S⊆X) :
    vrank (K:=K) v (X:Set E) ≤ X.card-S.card+
      vrank (K:=K) u1 (S:Set E)+vrank (K:=K) u2 (S:Set E) := by
  classical
  let R:Finset ↥(X:Set E):=Finset.univ.filter (fun x=>x.val∈S)
  have himg : Subtype.val '' (R:Set ↥(X:Set E))=(S:Set E):=by
    ext e
    constructor
    · rintro ⟨x,hx,rfl⟩
      simpa [R] using hx
    · intro he
      exact ⟨⟨e,hS he⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,he⟩,rfl⟩
  have hXimg:Subtype.val '' (univ:Set ↥(X:Set E))=(X:Set E):=by ext e;simp
  have hc:R.card=S.card:=by
    have hm:R.map ⟨Subtype.val,Subtype.val_injective⟩=S:=by
      ext x
      rw [←Finset.mem_coe (s:=R.map ⟨Subtype.val,Subtype.val_injective⟩),←Finset.mem_coe (s:=S),←himg]
      simp
    rw [←hm,Finset.card_map]
  have hx:Fintype.card ↥(X:Set E)=X.card:=by simp
  have H:=union_rank_upper (K:=K) (fun e:↥(X:Set E)=>v e.val) (fun e:↥(X:Set E)=>u1 e.val)
    (fun e:↥(X:Set E)=>u2 e.val) (restrict_rep v u1 u2 hRep _) R
  rw [vrank_restrict,vrank_restrict,vrank_restrict,himg,hXimg,hc,hx] at H
  exact H

/-- A represented union with no coloops spans its full sum of addend ranks. -/
theorem no_coloop_saturation (v:E→W) (u1:E→V1) (u2:E→V2)
    (hRep:RepresentsUnion (K:=K) v u1 u2)
    (hNoColoop:∀ e:E,vrank (K:=K) v ({e}ᶜ:Set E)=vrank (K:=K) v univ) :
    vrank (K:=K) v univ=vrank (K:=K) u1 univ+vrank (K:=K) u2 univ := by
  classical
  obtain ⟨S,hS,_⟩:=union_rank_formula (K:=K) v u1 u2 hRep
  have hfull:S=Finset.univ:=by
    by_contra hn
    obtain ⟨e,he⟩:∃ e:E,e∉S:=by
      by_contra! h
      apply hn
      ext x;simp [h x]
    let X:Finset E:=Finset.univ.erase e
    have hSX:S⊆X:=by
      intro x hx
      exact Finset.mem_erase.mpr ⟨fun h=>he (h ▸ hx),Finset.mem_univ _⟩
    have hX:(X:Set E)=({e}ᶜ:Set E):=by ext x;simp [X]
    have hcX:X.card=Fintype.card E-1:=by simp [X]
    have hless:S.card<Fintype.card E:=Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ _,hn⟩)
    have H:=rank_upper_restrict v u1 u2 hRep X S hSX
    rw [hX,hNoColoop,hcX] at H
    omega
  rw [hfull,Finset.card_univ,Nat.sub_self,zero_add] at hS
  have hu:((Finset.univ:Finset E):Set E)=univ:=by ext x;simp
  rwa [hu] at hS
#print axioms no_coloop_saturation
end
end RecskiRank
