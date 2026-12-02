module
public import RecskiRank
@[expose] public section
namespace RecskiRank
open Set Finset Submodule Module
noncomputable section
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
variable {K E V1 V2 W : Type*} [Field K] [Fintype E] [DecidableEq E]
variable [AddCommGroup V1] [Module K V1] [Module.Finite K V1]
variable [AddCommGroup V2] [Module K V2] [Module.Finite K V2]
variable [AddCommGroup W] [Module K W] [Module.Finite K W]

def RepresentsUnion (v:E→W) (u1:E→V1) (u2:E→V2) : Prop :=
  ∀ X:Set E, LinearIndependent K (fun e:↥X=>v e.val) ↔ unionIndependent (K:=K) u1 u2 X

lemma image_range_subtype {V:Type*} (v:E→V) (X:Set E) :
  range (fun e:↥X=>v e.val)=v '' X := by
  ext y
  constructor
  · rintro ⟨x,hx⟩
    exact ⟨x.val,x.property,hx⟩
  · rintro ⟨x,hx,h⟩
    exact ⟨⟨x,hx⟩,h⟩

lemma rank_basis (v:E→W) :
    ∃ B:Finset E, LinearIndependent K (fun e:↥(B:Set E)=>v e.val) ∧
      B.card=vrank (K:=K) v univ := by
  classical
  obtain ⟨J,a,ha,hspan,hi⟩:=exists_linearIndependent' K v
  letI : Finite J := Finite.of_injective a ha
  letI : Fintype J := Fintype.ofFinite J
  let e : J ≃ ↥(range a) := Equiv.ofInjective a ha
  let B:Finset E:=(range a).toFinset
  have hB:(B:Set E)=range a:=Set.coe_toFinset _
  have hli:LinearIndependent K (fun x:↥(range a)=>v x.val):=
    (linearIndependent_equiv e).mp (by exact hi)
  refine ⟨B,?_,?_⟩
  · rwa [hB]
  · have hd:=finrank_span_eq_card hi
    rw [hspan] at hd
    rw [vrank,Set.image_univ,hd,Set.toFinset_card]
    exact (Fintype.card_congr e).symm

theorem union_rank_lower (v:E→W) (u1:E→V1) (u2:E→V2) (hRep:RepresentsUnion (K:=K) v u1 u2)
    (R:ℕ) (hR:R≤Fintype.card E)
    (h : ∀ S:Finset E,R≤Fintype.card E-S.card+vrank (K:=K) u1 (S:Set E)+vrank (K:=K) u2 (S:Set E)) :
    R≤vrank (K:=K) v univ := by
  obtain ⟨X,hX,hU⟩:=union_independent_large (K:=K) u1 u2 R hR h
  have hi:LinearIndependent K (fun e:↥(X:Set E)=>v e.val):=(hRep (X:Set E)).mpr hU
  have H:=finrank_span_eq_card hi
  rw [image_range_subtype] at H
  have hc:Fintype.card ↥(X:Set E)=X.card := by simp
  rw [hc] at H
  have hmono:span K (v '' (X:Set E))≤span K (v '' (univ:Set E)):=span_mono (Set.image_mono (Set.subset_univ _))
  have hh:=Submodule.finrank_mono hmono
  unfold vrank
  omega

lemma union_rank_upper (v:E→W) (u1:E→V1) (u2:E→V2) (hRep:RepresentsUnion (K:=K) v u1 u2)
    (S:Finset E) :
    vrank (K:=K) v univ ≤ Fintype.card E-S.card+vrank (K:=K) u1 (S:Set E)+vrank (K:=K) u2 (S:Set E) := by
  classical
  obtain ⟨B,hB,hcard⟩:=rank_basis (K:=K) v
  obtain ⟨a,ha⟩:=(hRep (B:Set E)).mp hB
  let T : Finset E:=B∩S
  let inc:↥(T:Set E)→↥(B:Set E):=fun e=>⟨e.val,(Finset.mem_inter.mp e.property).1⟩
  have hi:LinearIndependent K (fun e:↥(T:Set E)=>pure u1 u2 e.val (a (inc e))):=
    ha.comp inc (fun x y h=>Subtype.ext (congrArg (fun z:↥(B:Set E)=>z.val) h))
  let U:=span K (u1 '' (S:Set E))
  let V:=span K (u2 '' (S:Set E))
  have hle:span K (range (fun e:↥(T:Set E)=>pure u1 u2 e.val (a (inc e)))) ≤ U.prod V := by
    apply span_le.mpr
    rintro _ ⟨e,rfl⟩
    have he:e.val∈S:=(Finset.mem_inter.mp e.property).2
    change pure u1 u2 e.val (a (inc e))∈U.prod V
    cases ha':a (inc e)
    ·
      change (u1 e.val,0)∈U.prod V
      exact ⟨subset_span ⟨e.val,he,rfl⟩,zero_mem V⟩
    ·
      change (0,u2 e.val)∈U.prod V
      exact ⟨zero_mem U,subset_span ⟨e.val,he,rfl⟩⟩
  have hr:=Submodule.finrank_mono hle
  have hcT:Fintype.card ↥(T:Set E)=T.card := by simp
  rw [finrank_span_eq_card hi,hcT,finrank_prod_sub] at hr
  have hbs:(B\S).card≤Fintype.card E-S.card:=by
    have h: B\S⊆Finset.univ\S:=by intro x hx;exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,(Finset.mem_sdiff.mp hx).2⟩
    have H:=Finset.card_le_card h
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ S),Finset.card_univ] at H
    exact H
  have hc:=Finset.card_sdiff_add_card_inter B S
  change T.card≤vrank (K:=K) u1 (S:Set E)+vrank (K:=K) u2 (S:Set E) at hr
  change (B\S).card+T.card=B.card at hc
  omega

theorem union_rank_formula (v:E→W) (u1:E→V1) (u2:E→V2)
    (hRep:RepresentsUnion (K:=K) v u1 u2) :
    ∃ S:Finset E, vrank (K:=K) v univ =
      Fintype.card E-S.card+vrank (K:=K) u1 (S:Set E)+vrank (K:=K) u2 (S:Set E) ∧
      ∀ T:Finset E, vrank (K:=K) v univ ≤
      Fintype.card E-T.card+vrank (K:=K) u1 (T:Set E)+vrank (K:=K) u2 (T:Set E) := by
  classical
  have hUpper:=union_rank_upper (K:=K) v u1 u2 hRep
  suffices hex:∃ S:Finset E, vrank (K:=K) v univ = Fintype.card E-S.card+vrank (K:=K) u1 (S:Set E)+vrank (K:=K) u2 (S:Set E) by
    obtain ⟨S,hS⟩:=hex
    exact ⟨S,hS,hUpper⟩
  by_contra! hh
  have hstrict:∀S:Finset E,vrank (K:=K) v univ+1≤Fintype.card E-S.card+vrank (K:=K) u1 (S:Set E)+vrank (K:=K) u2 (S:Set E):=by
    intro S
    have H:=hUpper S
    have hne:=hh S
    have H':vrank (K:=K) v univ≠Fintype.card E-S.card+vrank (K:=K) u1 (S:Set E)+vrank (K:=K) u2 (S:Set E):=hne
    omega
  have hs:=hstrict (∅:Finset E)
  have hs':vrank (K:=K) v univ+1≤Fintype.card E:=by
    have he:((∅:Finset E):Set E)=∅:=by ext x;simp
    rw [he] at hs
    have h1:vrank (K:=K) u1 ∅=0:=by rw [vrank,Set.image_empty,Submodule.span_empty,finrank_bot]
    have h2:vrank (K:=K) u2 ∅=0:=by rw [vrank,Set.image_empty,Submodule.span_empty,finrank_bot]
    rw [h1,h2] at hs
    simpa using hs
  have H:=union_rank_lower (K:=K) v u1 u2 hRep _ hs' hstrict
  omega

#print axioms union_rank_formula
end
end RecskiRank
