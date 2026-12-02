module
public import QuantumCount

@[expose] public section
namespace QuantumCover
noncomputable section
open Finset
set_option linter.unusedSectionVars false
section Spaces
variable {E:Type*} [AddCommGroup E] [Module K E] [Module.Finite K E] [Finite E]

abbrev DimSpace (E:Type*) [AddCommGroup E] [Module K E] (k:ℕ) :=
  {P:Submodule K E // Module.finrank K P=k}

abbrev IndFrame (E:Type*) [AddCommGroup E] [Module K E] (k:ℕ) :=
  {x:Fin k→E // LinearIndependent K x}

local instance : Finite (Submodule K E) :=
  Finite.of_injective (fun P:Submodule K E=>(P:Set E)) SetLike.coe_injective

theorem indFrame_lower (k:ℕ) (hk:Module.finrank K E=k) :
    2^(k*(k-1))≤Nat.card (IndFrame E k) := by
  rw [card_linearIndependent (K:=K) (V:=E) (by omega),hk]
  have hc:Fintype.card K=2:=by simp [K]
  rw [hc]
  by_cases hz:k=0
  · subst k
    simp [hz]
  · have hp : ∀ i:Fin k,2^(k-1)≤2^k-2^i.val := by
      intro i
      have hi:i.val≤k-1:=by omega
      have h:=Nat.pow_le_pow_right (by decide:0<2) hi
      have hpow:2^k=2^(k-1)*2:=by
        conv_lhs=> rw [show k=k-1+1 by omega,pow_succ]
      omega
    have hprod:=Finset.prod_le_prod (s:=univ) (f:=fun _i:Fin k=>2^(k-1))
      (g:=fun i=>2^k-2^i.val) (fun i _=>hp i)
    simpa [←pow_mul,mul_comm] using hprod

theorem dimSpace_upper (k:ℕ) (hk:k≤Module.finrank K E) :
    Nat.card (DimSpace E k)≤2^(k*(Module.finrank K E-k)+k) := by
  classical
  let F : DimSpace E k → Type _ := fun P=>IndFrame P.val k
  let f : (Σ P:DimSpace E k,F P)→(Fin k→E) :=
    fun p i=>(p.2.val i).val
  have hspan (p:Σ P:DimSpace E k,F P) :
      Submodule.span K (Set.range (f p))=p.1.val := by
    have hle:Submodule.span K (Set.range (f p))≤p.1.val := by
      apply Submodule.span_le.mpr
      rintro _ ⟨i,rfl⟩
      exact (p.2.val i).property
    have hli:LinearIndependent K (f p) :=
      p.2.property.map' p.1.val.subtype (LinearMap.ker_eq_bot_of_injective Subtype.val_injective)
    apply Submodule.eq_of_le_of_finrank_le hle
    rw [finrank_span_eq_card hli,Fintype.card_fin,p.1.property]
  have hinj:Function.Injective f := by
    intro p q h
    have hPQ:p.1.val=q.1.val:=by rw [←hspan p,←hspan q,h]
    obtain ⟨P,p⟩:=p
    obtain ⟨Q,q⟩:=q
    have he:P=Q:=Subtype.ext hPQ
    subst Q
    have hp : p=q := by
      apply Subtype.ext
      funext i
      apply Subtype.ext
      exact congrFun h i
    simp [hp]
  have hlo:=card_sigma_lower (B:=F) (2^(k*(k-1)))
    (fun P=>indFrame_lower k P.property)
  have hhi:=Nat.card_le_card_of_injective f hinj
  have hprod:=hlo.trans hhi
  rw [Nat.card_fun,Nat.card_eq_fintype_card (α:=Fin k),Fintype.card_fin,card_vec_dim (E:=E),←pow_mul] at hprod
  have hpow : (Module.finrank K E)*k =
      k*(Module.finrank K E-k)+k+k*(k-1) := by
    by_cases hz:k=0
    · subst k
      simp
    · have hn : Module.finrank K E-k+k=Module.finrank K E:=by omega
      have hkk:k-1+1=k:=by omega
      have hh:k*(k-1)+k=k*k := by
        calc
          _ = k*(k-1)+k*1:=by simp
          _ = k*(k-1+1):=by rw [Nat.mul_add]
          _ = _:=by rw [hkk]
      nlinarith
  rw [hpow,pow_add] at hprod
  exact Nat.le_of_mul_le_mul_right hprod (by positivity)

abbrev AboveSpace (S:Submodule K E) (k:ℕ) :=
  {P:Submodule K E // S≤P ∧ Module.finrank K P=k}


theorem quotient_map_dim (S P:Submodule K E) (hSP:S≤P) :
    Module.finrank K (P.map S.mkQ)+Module.finrank K S=Module.finrank K P := by
  let f : P →ₗ[K] E ⧸ S := S.mkQ.domRestrict P
  have hrange : LinearMap.range f=P.map S.mkQ := by
    change LinearMap.range (S.mkQ.comp P.subtype)=_
    rw [LinearMap.range_comp,Submodule.range_subtype]
  have hker : (LinearMap.ker f).map P.subtype=S := by
    ext x
    constructor
    · rintro ⟨y,hy,rfl⟩
      have hh : S.mkQ y.val=0 := LinearMap.mem_ker.mp hy
      exact (show y.val∈S.mkQ.ker from LinearMap.mem_ker.mpr hh) |> fun h=>by
        rwa [Submodule.ker_mkQ] at h
    · intro hx
      refine Submodule.mem_map.mpr ⟨⟨x,hSP hx⟩,?_,rfl⟩
      apply LinearMap.mem_ker.mpr
      change S.mkQ x=0
      exact LinearMap.mem_ker.mp (by rwa [Submodule.ker_mkQ])
  have hdim:=congrArg (fun Q:Submodule K E=>Module.finrank K Q) hker
  rw [Submodule.finrank_map_subtype_eq] at hdim
  have h:=LinearMap.finrank_range_add_finrank_ker f
  rw [hrange,hdim] at h
  exact h

theorem aboveSpace_upper (S:Submodule K E) (k:ℕ)
    (hs:Module.finrank K S≤k) (hk:k≤Module.finrank K E) :
    Nat.card (AboveSpace S k)≤2^((k-Module.finrank K S)*(Module.finrank K E-k)+(k-Module.finrank K S)) := by
  classical
  have : Finite (E ⧸ S) := Finite.of_surjective S.mkQ S.mkQ_surjective
  let f : AboveSpace S k → DimSpace (E ⧸ S) (k-Module.finrank K S) :=
    fun P=>⟨P.val.map S.mkQ,by have h:=quotient_map_dim S P.val P.property.1; rw [P.property.2] at h;omega⟩
  have hinj : Function.Injective f := by
    intro P Q he
    apply Subtype.ext
    have hh:P.val.map S.mkQ=Q.val.map S.mkQ:=congrArg Subtype.val he
    have hP : S.mkQ.ker≤P.val := by rw [Submodule.ker_mkQ];exact P.property.1
    have hQ : S.mkQ.ker≤Q.val := by rw [Submodule.ker_mkQ];exact Q.property.1
    rw [←Submodule.comap_map_eq_self hP,←Submodule.comap_map_eq_self hQ,hh]
  have hquot:=S.finrank_quotient_add_finrank
  have hbound:=dimSpace_upper (E:=E ⧸ S) (k-Module.finrank K S) (by omega)
  have hq : Module.finrank K (E ⧸ S)-(k-Module.finrank K S)=Module.finrank K E-k := by omega
  rw [hq] at hbound
  exact (Nat.card_le_card_of_injective f hinj).trans hbound

abbrev BelowSpace (U:Submodule K E) (s:ℕ) :=
  {P:Submodule K E // P≤U ∧ Module.finrank K P=s}

theorem belowSpace_upper (U:Submodule K E) (s:ℕ) (hs:s≤Module.finrank K U) :
    Nat.card (BelowSpace U s)≤2^(s*(Module.finrank K U-s)+s) := by
  let f : BelowSpace U s → DimSpace U s := fun P=>⟨P.val.comap U.subtype,by
    have hmap : (P.val.comap U.subtype).map U.subtype=P.val := by
      ext x
      constructor
      · rintro ⟨y,hy,rfl⟩
        exact hy
      · intro hx
        exact Submodule.mem_map.mpr ⟨⟨x,P.property.1 hx⟩,hx,rfl⟩
    have hh:=congrArg (fun Q:Submodule K E=>Module.finrank K Q) hmap
    rwa [Submodule.finrank_map_subtype_eq,P.property.2] at hh⟩
  have hi : Function.Injective f := by
    intro P Q h
    apply Subtype.ext
    have he : P.val.comap U.subtype=Q.val.comap U.subtype:=congrArg Subtype.val h
    ext x
    constructor
    · intro hx
      have hmem:(⟨x,P.property.1 hx⟩:U)∈P.val.comap U.subtype:=hx
      rw [he] at hmem
      exact hmem
    · intro hx
      have hmem:(⟨x,Q.property.1 hx⟩:U)∈Q.val.comap U.subtype:=hx
      rw [←he] at hmem
      exact hmem
  exact (Nat.card_le_card_of_injective f hi).trans (dimSpace_upper s hs)

theorem exists_dim_subspace (P:Submodule K E) (s:ℕ) (hs:s≤Module.finrank K P) :
    ∃ Q:Submodule K E,Q≤P ∧ Module.finrank K Q=s := by
  obtain ⟨x,hx⟩:=exists_linearIndependent_of_le_finrank (R:=K) (M:=P) hs
  let W:=Submodule.span K (Set.range x)
  refine ⟨W.map P.subtype,?_,?_⟩
  · rintro _ ⟨y,_,rfl⟩
    exact y.property
  · rw [Submodule.finrank_map_subtype_eq]
    simp [W,finrank_span_eq_card hx]

/-- Number of k-dimensional subspaces meeting U in at least s dimensions. -/
theorem intersection_count_upper (U:Submodule K E) (k s:ℕ)
    (hsk:s≤k) (hsU:s≤Module.finrank K U) (hk:k≤Module.finrank K E) :
    Nat.card {P:DimSpace E k // s≤Module.finrank K (P.val⊓U : Submodule K E)}≤
      2^(s*(Module.finrank K U-s)+s+(k-s)*(Module.finrank K E-k)+(k-s)) := by
  classical
  let A:Type _ := {P:DimSpace E k // s≤Module.finrank K (P.val⊓U : Submodule K E)}
  have hx (P:A) : ∃ S:Submodule K E,S≤U ∧ S≤P.val.val ∧ Module.finrank K S=s := by
    obtain ⟨S,hS,hfin⟩:=exists_dim_subspace (P.val.val⊓U) s P.property
    exact ⟨S,hS.trans inf_le_right,hS.trans inf_le_left,hfin⟩
  let pick (P:A):BelowSpace U s := ⟨Classical.choose (hx P),
    (Classical.choose_spec (hx P)).1,(Classical.choose_spec (hx P)).2.2⟩
  let B : BelowSpace U s → Type _:=fun S=>AboveSpace S.val k
  let f : A → Σ S:BelowSpace U s,B S := fun P=>⟨pick P,⟨P.val.val,
    (Classical.choose_spec (hx P)).2.1,P.val.property⟩⟩
  have hi:Function.Injective f:=by
    intro P Q h
    apply Subtype.ext
    apply Subtype.ext
    exact congrArg (fun p:Σ S:BelowSpace U s,B S=>p.2.val) h
  have habove : ∀ S:BelowSpace U s,Nat.card (B S)≤2^((k-s)*(Module.finrank K E-k)+(k-s)) := by
    intro S
    simpa [B,S.property.2] using aboveSpace_upper S.val k (by rw [S.property.2];exact hsk) hk
  have hsum:=card_sigma_upper (B:=B) _ habove
  have hbelow:=belowSpace_upper U s hsU
  have hh:Nat.card A≤2^(s*(Module.finrank K U-s)+s)*2^((k-s)*(Module.finrank K E-k)+(k-s)) :=
    (Nat.card_le_card_of_injective f hi).trans (hsum.trans (Nat.mul_le_mul_right _ hbelow))
  rw [←pow_add] at hh
  simpa [Nat.add_assoc] using hh

end Spaces
end
end QuantumCover
