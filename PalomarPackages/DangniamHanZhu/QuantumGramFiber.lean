module
public import QuantumCount

@[expose] public section
namespace QuantumCover
noncomputable section
open Finset
set_option linter.unusedSectionVars false
section Gram
variable {E:Type*} [AddCommGroup E] [Module K E] [Module.Finite K E] [Finite E]

abbrev GramVectors (B:LinearMap.BilinForm K E) {a:ℕ} (G:Fin a→Fin a→K) :=
  {x:Fin a→E // ∀ i j,B (x i) (x j)=G i j}

def IndexBasis {a:ℕ} (x:Fin a→E) (J:Finset (Fin a)) : Prop :=
  LinearIndependent K (fun j:↥J=>x j.val) ∧
    ∀ j:Fin a,x j∈Submodule.span K (Set.range (fun v:↥J=>x v.val))

theorem exists_indexBasis {a:ℕ} (x:Fin a→E) : ∃ J:Finset (Fin a), IndexBasis x J := by
  classical
  obtain ⟨s,_,_,hs,hli⟩:=exists_linearIndepOn_extension (linearIndepOn_empty K x)
    (Set.empty_subset (Set.univ:Set (Fin a)))
  let J:=s.toFinite.toFinset
  have hmem (i:Fin a) : i∈J ↔ i∈s := Set.Finite.mem_toFinset _
  let e : ↥J→s := fun i=>⟨i.val,(hmem i.val).mp i.property⟩
  have he:Function.Injective e:=fun i j h=>Subtype.ext (congrArg (fun w:s=>w.val) h)
  have hli' : LinearIndependent K (fun j:↥J=>x j.val) := hli.comp e he
  have hset : x '' s=Set.range (fun j:↥J=>x j.val) := by
    ext z
    constructor
    · rintro ⟨i,hi,rfl⟩
      exact ⟨⟨i,(hmem i).mpr hi⟩,rfl⟩
    · rintro ⟨i,rfl⟩
      exact ⟨i.val,(hmem i.val).mp i.property,rfl⟩
  refine ⟨J,hli',?_⟩
  intro j
  rw [←hset]
  exact hs ⟨j,Set.mem_univ _,rfl⟩

abbrev ChosenGram (B:LinearMap.BilinForm K E) {a:ℕ} (G:Fin a→Fin a→K)
    (J:Finset (Fin a)) := {x:GramVectors B G // IndexBasis x.val J}

theorem chosenGram_count (B:LinearMap.BilinForm K E) (hB:B.Nondegenerate)
    {a:ℕ} (G:Fin a→Fin a→K) (J:Finset (Fin a)) :
    Nat.card (ChosenGram B G J)≤2^(gramExp (Module.finrank K E) J.card+
      J.card*(a-J.card)) := by
  classical
  let e:=J.equivFin
  let G':Fin J.card→Fin J.card→K := fun i j=>G (e.symm i).val (e.symm j).val
  let A := GramFrame B G'
  let F : A→Type _ := fun f=>↥(Jᶜ)→Submodule.span K (Set.range f.val)
  let frame : ChosenGram B G J→A := fun x=>⟨fun i=>x.val.val (e.symm i).val,
    x.property.1.comp e.symm e.symm.injective,fun i j=>x.val.property _ _⟩
  have hspan (x:ChosenGram B G J) :
      Set.range (frame x).val=Set.range (fun j:↥J=>x.val.val j.val) := by
    ext v
    constructor
    · rintro ⟨i,rfl⟩
      exact ⟨e.symm i,rfl⟩
    · rintro ⟨i,rfl⟩
      refine ⟨e i,?_⟩
      change x.val.val (e.symm (e i)).val=x.val.val i.val
      rw [e.symm_apply_apply]
  let f : ChosenGram B G J→Σ y:A,F y := fun x=>⟨frame x,
    fun v=>⟨x.val.val v.val,by rw [hspan];exact x.property.2 v.val⟩⟩
  let reconstruct (p:Σ y:A,F y) (v:Fin a) : E :=
    if h:v∈J then p.1.val (e ⟨v,h⟩) else (p.2 ⟨v,by simpa using h⟩).val
  have hrec : ∀ x:ChosenGram B G J,reconstruct (f x)=x.val.val := by
    intro x
    funext v
    by_cases hv:v∈J
    · simp [reconstruct,f,frame,hv]
    · simp [reconstruct,f,hv]
  have hinj:Function.Injective f := by
    intro x y hxy
    apply Subtype.ext
    apply Subtype.ext
    exact (hrec x).symm.trans ((congrArg reconstruct hxy).trans (hrec y))
  have hcount : ∀ y:A,Nat.card (F y)≤2^(J.card*(a-J.card)) := by
    intro y
    change Nat.card (↥(Jᶜ)→Submodule.span K (Set.range y.val))≤_
    rw [Nat.card_fun,card_vec_dim (E:=Submodule.span K (Set.range y.val)),
      finrank_span_eq_card y.property.1,Fintype.card_fin,Nat.card_eq_fintype_card,
      Fintype.card_coe,card_compl,Fintype.card_fin,←pow_mul]
  have hfib:=card_sigma_upper (B:=F) _ hcount
  have hframe:=gramFrame_count B hB J.card G'
  change Nat.card A≤_ at hframe
  have hh: Nat.card (ChosenGram B G J)≤2^(gramExp (Module.finrank K E) J.card)*2^(J.card*(a-J.card)) :=
    (Nat.card_le_card_of_injective f hinj).trans (hfib.trans (Nat.mul_le_mul_right _ hframe))
  rwa [←pow_add] at hh

theorem gramExp_quad (n a b:ℕ) (hbn:b≤n) (hba:b≤a) :
    gramExp n b+b*(a-b)≤(n+a+1)^2/6 := by
  have hdouble:=gramExp_double n b hbn
  have hsub : b*(a-b)+b*b=b*a := by
    rw [←Nat.mul_add,Nat.sub_add_cancel hba]
  have hb : b*(b-1)+b=b*b := by
    by_cases hz:b=0
    · simp [hz]
    · calc
        _ = b*(b-1)+b*1:=by simp
        _ = b*(b-1+1):=by rw [Nat.mul_add]
        _ = _:=by rw [Nat.sub_add_cancel (by omega)]
  have hq : 6*(gramExp n b+b*(a-b))≤(n+a+1)^2 := by
    nlinarith [sq_nonneg ((n:ℤ)+a+1-3*b)]
  omega

theorem gramVectors_count (B:LinearMap.BilinForm K E) (hB:B.Nondegenerate)
    {a:ℕ} (G:Fin a→Fin a→K) :
    Nat.card (GramVectors B G)≤2^(a+(Module.finrank K E+a+1)^2/6) := by
  classical
  let J (x:GramVectors B G):Finset (Fin a) := Classical.choose (exists_indexBasis x.val)
  let F : Finset (Fin a)→Type _ := fun J=>ChosenGram B G J
  let f : GramVectors B G→Σ J:Finset (Fin a),F J := fun x=>⟨J x,⟨x,Classical.choose_spec (exists_indexBasis x.val)⟩⟩
  have hi:Function.Injective f:=fun x y h=>congrArg (fun p:Σ J:Finset (Fin a),F J=>p.2.val) h
  have hfib : ∀ J:Finset (Fin a),Nat.card (F J)≤2^((Module.finrank K E+a+1)^2/6) := by
    intro J
    by_cases h:Nonempty (F J)
    · let x:=Classical.choice h
      have hb : J.card≤Module.finrank K E := by
        have hh:=x.property.1.fintype_card_le_finrank
        simpa using hh
      have ha : J.card≤a := by
        simpa using card_le_univ J
      exact (chosenGram_count B hB G J).trans (Nat.pow_le_pow_right (by decide) (gramExp_quad _ _ _ hb ha))
    · have hzero:Nat.card (F J)=0:=Nat.card_eq_zero.mpr (Or.inl (not_nonempty_iff.mp h))
      simp [hzero]
  have hsum:=card_sigma_upper (B:=F) _ hfib
  have hc := (Nat.card_le_card_of_injective f hi).trans hsum
  rw [Nat.card_eq_fintype_card (α:=Finset (Fin a)), Fintype.card_finset,Fintype.card_fin,←pow_add] at hc
  exact hc


variable {F:Type*} [AddCommGroup F] [Module K F] [Module.Finite K F] [Finite F]

theorem linearMap_card_upper :
    Nat.card (E→ₗ[K] F)≤2^(Module.finrank K F*Module.finrank K E) := by
  let b:=Module.finBasis K E
  let f:(E→ₗ[K] F)→(Fin (Module.finrank K E)→F):=fun g i=>g (b i)
  have hi:Function.Injective f:=by
    intro x y h
    apply b.ext
    exact congrFun h
  have hc:=Nat.card_le_card_of_injective f hi
  rw [Nat.card_fun,card_vec_dim (E:=F),Nat.card_eq_fintype_card (α:=Fin (Module.finrank K E)),Fintype.card_fin,←pow_mul] at hc
  exact hc

theorem lowRank_factor (f:E→ₗ[K] F) (r:ℕ)
    (hr:Module.finrank K (LinearMap.range f)≤r) :
    ∃ g:E→ₗ[K] Vec (Fin r),∃ h:Vec (Fin r)→ₗ[K] F,h.comp g=f := by
  have hfin : Module.finrank K (LinearMap.range f)≤Module.finrank K (Vec (Fin r)) := by simpa
  obtain ⟨g,hg⟩:=finrank_le_iff_exists_linearMap.mp hfin
  obtain ⟨h,hh⟩:=LinearMap.exists_leftInverse_of_injective g (LinearMap.ker_eq_bot.mpr hg)
  refine ⟨g.comp f.rangeRestrict,f.range.subtype.comp h,?_⟩
  ext x
  have he:=DFunLike.congr_fun hh (f.rangeRestrict x)
  exact congrArg Subtype.val he

abbrev LowRankMaps (E F:Type*) [AddCommGroup E] [Module K E] [AddCommGroup F] [Module K F] (r:ℕ) :=
  {f:E→ₗ[K] F // Module.finrank K (LinearMap.range f)≤r}

theorem lowRank_count (r:ℕ) :
    Nat.card (LowRankMaps E F r)≤2^((Module.finrank K E+Module.finrank K F)*r) := by
  classical
  let A:=E→ₗ[K] Vec (Fin r)
  let B:=Vec (Fin r)→ₗ[K] F
  have hf (x:LowRankMaps E F r):∃ g:A,∃ h:B,h.comp g=x.val :=
    lowRank_factor x.val r x.property
  let g (x:LowRankMaps E F r):A:=Classical.choose (hf x)
  let h (x:LowRankMaps E F r):B:=Classical.choose (Classical.choose_spec (hf x))
  have hgh (x:LowRankMaps E F r):(h x).comp (g x)=x.val:=
    Classical.choose_spec (Classical.choose_spec (hf x))
  let enc:LowRankMaps E F r→A×B:=fun x=>(g x,h x)
  have hi:Function.Injective enc:=by
    intro x y he
    apply Subtype.ext
    rw [←hgh x,←hgh y]
    exact congrArg (fun p:A×B=>p.2.comp p.1) he
  have : Finite A:=Finite.of_injective (fun f:A=>(f:E→Vec (Fin r))) DFunLike.coe_injective
  have : Finite B:=Finite.of_injective (fun f:B=>(f:Vec (Fin r)→F)) DFunLike.coe_injective
  have hc:=Nat.card_le_card_of_injective enc hi
  have ha:Nat.card A≤2^(r*Module.finrank K E) := by
    simpa [A] using linearMap_card_upper (E:=E) (F:=Vec (Fin r))
  have hb:Nat.card B≤2^(Module.finrank K F*r) := by
    simpa [B] using linearMap_card_upper (E:=Vec (Fin r)) (F:=F)
  rw [Nat.card_prod] at hc
  have hh:=hc.trans (Nat.mul_le_mul ha hb)
  rw [←pow_add] at hh
  convert hh using 2; ring

theorem lowRank_bilin_count (r:ℕ) :
    Nat.card {B:LinearMap.BilinForm K E // Module.finrank K (LinearMap.range B)≤r}≤
      2^(2*Module.finrank K E*r) := by
  have : Finite (Module.Dual K E) := Finite.of_injective
    (fun f:Module.Dual K E=>(f:E→K)) DFunLike.coe_injective
  have h:=lowRank_count (E:=E) (F:=Module.Dual K E) r
  rw [Subspace.dual_finrank_eq] at h
  convert h using 2; ring

end Gram
end
end QuantumCover
