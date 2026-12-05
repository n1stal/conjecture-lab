module
public import SSPhaseLowerCount
@[expose] public section
namespace SimonovitsSos
open Finset Erdos272Prior
open scoped Classical

def phOne (X:ℕ) (p:ℕ×ℕ) := Icc (1+p.1) (1+X-p.2)
def phTwo (X:ℕ) (p:ℕ×ℕ) := nativeAP 2 1 p.1 (X/2-p.2-p.1+1)
def phFamily (X s:ℕ) :=
  ((phUnits X s).image (phOne X))∪((phTwos X s).image (phTwo X))

lemma ph_unit_h {X s:ℕ} {p:ℕ×ℕ} (h:p∈phUnits X s) :
    p.1<(X-s)/2 ∧ p.2<(X-s)/2 ∧ p.1+p.2+2*s+1≤X := by
  obtain ⟨hp,he⟩:=mem_filter.mp h
  have hz:=ph_sq_mem.mp hp
  exact ⟨hz.1,hz.2,he⟩

lemma ph_two_h {X s:ℕ} {p:ℕ×ℕ} (h:p∈phTwos X s) :
    p.1<(X-3*s)/4 ∧ p.2<(X-3*s)/4 := ph_sq_mem.mp h

lemma ph_two_mem {X:ℕ} {p:ℕ×ℕ} (hp:p.1+p.2≤X/2) (i:ℕ) :
    1+2*i∈phTwo X p ↔ p.1 ≤ i ∧ i+p.2≤X/2 := by
  change _∈nativeAP _ _ _ _ ↔ _
  rw [mem_nativeAP]
  constructor
  · rintro ⟨j,hj1,hj2,he⟩;omega
  · rintro ⟨hj1,hj2⟩;exact ⟨i,hj1,by omega,rfl⟩

private lemma ph_card_embed {s:ℕ} {A B:Finset ℕ} (f:ℕ→ℕ)
    (hinj:Function.Injective f) (h:∀i, i≤s → f i∈A∩B) :
    s+1≤(A∩B).card := by
  have hs:(range (s+1)).image f ⊆ A∩B := by
    intro x hx;obtain ⟨i,hi,rfl⟩:=mem_image.mp hx
    exact h i (by have hh:=mem_range.mp hi;omega)
  simpa only [card_image_of_injective _ hinj,card_range] using card_le_card hs

lemma ph_one_one {X s:ℕ} {p q:ℕ×ℕ} (hp:p∈phUnits X s) (hq:q∈phUnits X s) :
    s+1≤(phOne X p ∩ phOne X q).card := by
  obtain ⟨p1,p2,p3⟩:=ph_unit_h hp
  obtain ⟨q1,q2,q3⟩:=ph_unit_h hq
  let L:=max p.1 q.1
  apply ph_card_embed (fun i=>1+L+i) (by intro i j h; dsimp only at h; omega)
  intro i hi
  have hl : L=p.1 ∨ L=q.1 := max_choice _ _
  have hpL : p.1≤L := le_max_left _ _
  have hqL : q.1≤L := le_max_right _ _
  apply mem_inter.mpr
  constructor <;> apply mem_Icc.mpr <;> constructor <;> omega

lemma ph_two_two {X s:ℕ} (hX:3*s≤X) {p q:ℕ×ℕ}
    (hp:p∈phTwos X s) (hq:q∈phTwos X s) :
    s+1≤(phTwo X p ∩ phTwo X q).card := by
  obtain ⟨p1,p2⟩:=ph_two_h hp
  obtain ⟨q1,q2⟩:=ph_two_h hq
  let L:=max p.1 q.1
  apply ph_card_embed (fun i=>1+2*(L+i)) (by intro i j h; dsimp only at h; omega)
  intro i hi
  have hl : L=p.1 ∨ L=q.1 := max_choice _ _
  have hpL : p.1≤L := le_max_left _ _
  have hqL : q.1≤L := le_max_right _ _
  apply mem_inter.mpr
  constructor <;> apply (ph_two_mem (by omega) _).mpr <;> omega

lemma ph_one_two {X s:ℕ} (hX:3*s≤X) {p q:ℕ×ℕ}
    (hp:p∈phUnits X s) (hq:q∈phTwos X s) :
    s+1≤(phOne X p ∩ phTwo X q).card := by
  obtain ⟨p1,p2,p3⟩:=ph_unit_h hp
  obtain ⟨q1,q2⟩:=ph_two_h hq
  let L:=max ((p.1+1)/2) q.1
  apply ph_card_embed (fun i=>1+2*(L+i)) (by intro i j h; dsimp only at h; omega)
  intro i hi
  have hl : L=(p.1+1)/2 ∨ L=q.1 := max_choice _ _
  have hpL : (p.1+1)/2≤L := le_max_left _ _
  have hqL : q.1≤L := le_max_right _ _
  apply mem_inter.mpr
  constructor
  · apply mem_Icc.mpr;constructor <;> omega
  · apply (ph_two_mem (by omega) _).mpr;omega

lemma ph_one_step {X s:ℕ} {p:ℕ×ℕ} (hp:p∈phUnits X s) :
    HasStep (phOne X p) 1 := by
  obtain ⟨_,_,hh⟩:=ph_unit_h hp
  apply interval_hasStep;omega

lemma ph_two_step {X s:ℕ} (hs:0<s) (hX:3*s≤X) {p:ℕ×ℕ}
    (hp:p∈phTwos X s) : HasStep (phTwo X p) 2 := by
  obtain ⟨p1,p2⟩:=ph_two_h hp
  have hcard:(phTwo X p).card=X/2-p.2-p.1+1 := native_card (by decide)
  refine ⟨by decide,by omega,1,p.1,by decide,?_⟩
  rw [hcard];rfl

lemma ph_family_good {X s:ℕ} (hs:0<s) (hX:3*s≤X) :
    AdmissibleK (s+1) (X+1) (phFamily X s) := by
  classical
  have hsrow : ∀S∈phFamily X s,S⊆Icc 1 (X+1) ∧ IsProg S := by
    intro S hS
    rcases mem_union.mp hS with h|h
    · obtain ⟨p,hp,rfl⟩:=mem_image.mp h
      exact ⟨by intro x hx;have hh:=mem_Icc.mp hx;apply mem_Icc.mpr;omega,
        hasStep_prog (ph_one_step hp)⟩
    · obtain ⟨p,hp,rfl⟩:=mem_image.mp h
      refine ⟨?_,hasStep_prog (ph_two_step hs hX hp)⟩
      intro x hx
      obtain ⟨p1,p2⟩:=ph_two_h hp
      obtain ⟨j,hj1,hj2,rfl⟩:=mem_nativeAP.mp hx
      apply mem_Icc.mpr;omega
  have hi : ∀ S∈phFamily X s,∀ T∈phFamily X s,s+1≤(S∩T).card := by
    intro S hS T hT
    rcases mem_union.mp hS with hS|hS <;> rcases mem_union.mp hT with hT|hT
    · obtain ⟨p,hp,rfl⟩:=mem_image.mp hS
      obtain ⟨q,hq,rfl⟩:=mem_image.mp hT
      exact ph_one_one hp hq
    · obtain ⟨p,hp,rfl⟩:=mem_image.mp hS
      obtain ⟨q,hq,rfl⟩:=mem_image.mp hT
      exact ph_one_two hX hp hq
    · obtain ⟨p,hp,rfl⟩:=mem_image.mp hS
      obtain ⟨q,hq,rfl⟩:=mem_image.mp hT
      rw [inter_comm];exact ph_one_two hX hq hp
    · obtain ⟨p,hp,rfl⟩:=mem_image.mp hS
      obtain ⟨q,hq,rfl⟩:=mem_image.mp hT
      exact ph_two_two hX hp hq
  refine ⟨⟨fun S h=>mem_powerset.mpr (hsrow S h).1,?_⟩,fun S h T h' _=>hi S h T h'⟩
  intro S h T h' _
  exact ap_inter_positive (hsrow S h).2 (hsrow T h').2 ((by omega : 2≤s+1).trans (hi S h T h'))

lemma ph_one_inj {X s:ℕ} : Set.InjOn (phOne X) (phUnits X s) := by
  intro p hp q hq h
  have h1:=ph_unit_h hp;have h2:=ph_unit_h hq
  have him (z:ℕ×ℕ) (hz:z∈phUnits X s) :
      1+z.1∈phOne X z ∧ 1+X-z.2∈phOne X z := by
    have hh:=ph_unit_h hz
    exact ⟨mem_Icc.mpr (by omega),mem_Icc.mpr (by omega)⟩
  have h3:=mem_Icc.mp (show 1+p.1∈phOne X q by rw [←h];exact (him p hp).1)
  have h4:=mem_Icc.mp (show 1+q.1∈phOne X p by rw [h];exact (him q hq).1)
  have h5:=mem_Icc.mp (show 1+X-p.2∈phOne X q by rw [←h];exact (him p hp).2)
  have h6:=mem_Icc.mp (show 1+X-q.2∈phOne X p by rw [h];exact (him q hq).2)
  exact Prod.ext (by omega) (by omega)

lemma ph_two_inj {X s:ℕ} (hX:3*s≤X) : Set.InjOn (phTwo X) (phTwos X s) := by
  intro p hp q hq h
  obtain ⟨p1,p2⟩:=ph_two_h hp
  obtain ⟨q1,q2⟩:=ph_two_h hq
  have p':p.1+p.2≤X/2:=by omega
  have q':q.1+q.2≤X/2:=by omega
  have h3:1+2*p.1∈phTwo X q := by
    rw [←h];exact (ph_two_mem p' _).mpr (by omega)
  have h4:1+2*q.1∈phTwo X p := by
    rw [h];exact (ph_two_mem q' _).mpr (by omega)
  obtain ⟨h5,_⟩:=(ph_two_mem q' _).mp h3
  obtain ⟨h6,_⟩:=(ph_two_mem p' _).mp h4
  have hc:=congrArg Finset.card h
  change (nativeAP 2 1 _ _).card=(nativeAP 2 1 _ _).card at hc
  rw [native_card (by decide),native_card (by decide)] at hc
  exact Prod.ext (by omega) (by omega)

theorem ph_family_card {X s:ℕ} (hs:0<s) (hX:3*s≤X) :
    (phFamily X s).card = (phUnits X s).card+(phTwos X s).card := by
  classical
  unfold phFamily
  rw [card_union_of_disjoint,card_image_of_injOn ph_one_inj,card_image_of_injOn (ph_two_inj hX)]
  apply disjoint_left.mpr
  intro S h1 h2
  obtain ⟨p,hp,rfl⟩:=mem_image.mp h1
  obtain ⟨q,hq,he⟩:=mem_image.mp h2
  have hS:=ph_one_step hp
  have hT:=ph_two_step hs hX hq
  rw [he] at hT
  have hh:=hasStep_unique hS hT
  omega

/-- Explicit mixed step-1/step-2 construction. The loss due to rounded
physical margins is at most linear uniformly in the minimum intersection. -/
theorem phase_two_lower {n k:ℕ} {F:Finset (Finset ℕ)} (hk:2≤k) (hkn:k≤n)
    (hspan:3*(k-1)≤n-1) (hF:IsExtremalK k n F) :
    4*((n-1)-(k-1))^2+((n-1)-3*(k-1))^2 ≤
      16*F.card+8*(k-1)^2+100*n := by
  let X:=n-1
  let s:=k-1
  have hs:0<s:=by dsimp [s];omega
  have hX:3*s≤X:=hspan
  have hn:X+1=n:=by dsimp [X];omega
  have hk':s+1=k:=by dsimp [s];omega
  have hg:=ph_family_good hs hX
  rw [hn,hk'] at hg
  have hc:=hF.2 (phFamily X s) hg
  have hq:=ph_rounding hX
  rw [←ph_family_card hs hX,hn] at hq
  change 4*(X-s)^2+(X-3*s)^2 ≤ 16*F.card+8*s^2+100*n
  omega

end SimonovitsSos
