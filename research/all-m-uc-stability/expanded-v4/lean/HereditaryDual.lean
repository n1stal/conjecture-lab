import HereditarySlices

/-! Relative reflection-complement of actual families in an arbitrary ambient
origin cube. No boundary, total-influence, or weighted-edge stand-in. -/
namespace UCSizeStability.Hered
open Finset EcclesDimensionFree EcclesDimensionFree.Elem
open scoped BigOperators
variable {α : Type*} [DecidableEq α]

theorem reflect_twice {A S : Finset α} (ha : A⊆S) : S\(S\A)=A := by
  classical
  ext i
  constructor
  · intro h
    have hh:=mem_sdiff.mp h
    by_contra hi
    exact hh.2 (mem_sdiff.mpr ⟨hh.1,hi⟩)
  · intro hi
    exact mem_sdiff.mpr ⟨ha hi,fun h=>(mem_sdiff.mp h).2 hi⟩

def dual (S : Finset α) (D : Family α) : Family α :=
  (S.powerset\D).image (fun A=>S\A)

theorem mem_dual {S : Finset α} {D:Family α} {A:Finset α} :
    A∈dual S D ↔ A⊆S ∧ S\A∉D := by
  classical
  constructor
  · intro h
    obtain ⟨B,hB,rfl⟩ := mem_image.mp h
    obtain ⟨hsp,hn⟩ := mem_sdiff.mp hB
    exact ⟨sdiff_subset,by rwa [reflect_twice (mem_powerset.mp hsp)]⟩
  · rintro ⟨ha,hn⟩
    exact mem_image.mpr ⟨S\A,mem_sdiff.mpr ⟨mem_powerset.mpr sdiff_subset,hn⟩,
      reflect_twice ha⟩

theorem dual_support (S : Finset α) (D : Family α) : support (dual S D) S :=
  fun _ ha=>(mem_dual.mp ha).1

theorem dual_lower {S : Finset α} {D : Family α} (hD:IsLower D) :
    IsLower (dual S D) := by
  intro A ha X hx
  obtain ⟨has,hh⟩ := mem_dual.mp ha
  refine mem_dual.mpr ⟨hx.trans has,fun h=>hh (hD _ h _ ?_)⟩
  intro i hi
  obtain ⟨hs,hna⟩ := mem_sdiff.mp hi
  exact mem_sdiff.mpr ⟨hs,fun h=>hna (hx h)⟩

theorem dual_involutive {S : Finset α} {D : Family α} (hs : support D S) :
    dual S (dual S D)=D := by
  ext A
  by_cases h : A⊆S
  · simp [mem_dual,h,reflect_twice h,sdiff_subset]
  · have hn : A∉D := fun ha=>h (hs _ ha)
    simp [mem_dual,h,hn]

private theorem reflect_inj (V:Family α) (S:Finset α) (hs:support V S) :
    Set.InjOn (fun A:Finset α=>S\A) (↑V : Set (Finset α)) := by
  intro A ha B hb he
  simpa only [reflect_twice (hs _ ha),reflect_twice (hs _ hb)] using
      congrArg (fun X:Finset α=>S\X) he

private theorem out_support (S:Finset α) (D:Family α) : support (S.powerset\D) S :=
  fun _ h=>mem_powerset.mp (mem_sdiff.mp h).1

theorem dual_card {S : Finset α} {D:Family α} (hs : support D S) :
    (dual S D).card+D.card=2^S.card := by
  rw [dual,card_image_of_injOn (reflect_inj _ S (out_support S D))]
  rw [card_sdiff_add_card_eq_card (fun _ h=>mem_powerset.mpr (hs _ h)),card_powerset]

private theorem reflect_weight (V:Family α) (S:Finset α) (hs:support V S) :
    weight (V.image (fun A=>S\A))+weight V=S.card*V.card := by
  classical
  unfold weight
  rw [sum_image (fun _ ha _ hb he=>reflect_inj V S hs ha hb he),←sum_add_distrib]
  have he (A:Finset α) (ha:A∈V) : (S\A).card+A.card=S.card :=
    card_sdiff_add_card_eq_card (hs _ ha)
  calc
    (∑ A∈V,((S\A).card+A.card))=∑ _A∈V,S.card := sum_congr rfl he
    _=S.card*V.card := by simp [Nat.mul_comm]

private theorem cube_weight_twice (S:Finset α) : 2*weight S.powerset=S.card*2^S.card := by
  have h:=reflect_weight S.powerset S (fun _ ha=>mem_powerset.mp ha)
  have hset : S.powerset.image (fun A=>S\A)=S.powerset := by
    ext A
    constructor
    · intro ha
      obtain ⟨_,_,rfl⟩:=mem_image.mp ha
      exact mem_powerset.mpr sdiff_subset
    · intro ha
      exact mem_image.mpr ⟨S\A,mem_powerset.mpr sdiff_subset,reflect_twice (mem_powerset.mp ha)⟩
  rw [hset,card_powerset] at h
  omega

theorem powerset_weight_W (S:Finset α) : weight S.powerset=W (2^S.card) := by
  have h:=cube_weight_twice S
  have p:=W_pow S.card
  omega

theorem dual_deficit {S:Finset α} {D:Family α} (hs:support D S) :
    deficit (dual S D)=deficit D := by
  let V:=S.powerset\D
  let Z:=dual S D
  have hz: Z.card+D.card=2^S.card := dual_card hs
  have hv: V.card=Z.card := (card_image_of_injOn (reflect_inj _ S (out_support S D))).symm
  have hs₀:D⊆S.powerset:=fun _ h=>mem_powerset.mpr (hs _ h)
  have hds: weight V+weight D=weight S.powerset := Finset.sum_sdiff hs₀
  have hVs : weight Z+weight V=S.card*V.card := reflect_weight _ S (out_support S D)
  rw [hv] at hVs
  have hc:=cube_weight_twice S
  have hp:=W_pow S.card
  have hf:=W_reflect S.card D.card (by omega)
  rw [show 2^S.card-D.card=Z.card by omega] at hf
  have hn : S.card*Z.card+S.card*D.card=S.card*2^S.card := by
    rw [←Nat.mul_add,hz]
  change W Z.card-weight Z=W D.card-weight D
  omega

theorem dual_degree {S:Finset α} {D:Family α} (hs:support D S) {i:α} (hi:i∈S) :
    degree D i+2^(S.erase i).card=D.card+degree (dual S D) i := by
  classical
  let V:=S.powerset\D
  let A:=V.filter (fun B=>i∉B)
  have hsel : (dual S D).filter (fun B=>i∈B)=A.image (fun B=>S\B) := by
    ext X
    constructor
    · intro h
      obtain ⟨hm,hix⟩:=mem_filter.mp h
      obtain ⟨B,hB,rfl⟩:=mem_image.mp hm
      exact mem_image.mpr ⟨B,mem_filter.mpr ⟨hB,(mem_sdiff.mp hix).2⟩,rfl⟩
    · intro h
      obtain ⟨B,hB,rfl⟩:=mem_image.mp h
      obtain ⟨hm,hn⟩:=mem_filter.mp hB
      exact mem_filter.mpr ⟨mem_image.mpr ⟨B,hm,rfl⟩,mem_sdiff.mpr ⟨hi,hn⟩⟩
  have hsz : degree (dual S D) i=A.card := by
    change ((dual S D).filter (fun B=>i∈B)).card=A.card
    rw [hsel,card_image_of_injOn (reflect_inj A S
        (fun _ h=>out_support S D _ (mem_filter.mp h).1))]
  have hA : A=(S.erase i).powerset\D.nonMemberSubfamily i := by
    ext B
    by_cases hn:i∈B
    · simp [A,V,mem_nonMemberSubfamily,subset_erase,hn]
    · simp [A,V,mem_nonMemberSubfamily,subset_erase,hn]
  have hD0 : D.nonMemberSubfamily i⊆(S.erase i).powerset := by
    intro B hB
    obtain ⟨h,hn⟩:=mem_nonMemberSubfamily.mp hB
    exact mem_powerset.mpr (subset_erase.mpr ⟨hs _ h,hn⟩)
  have hc : A.card+(D.nonMemberSubfamily i).card=2^(S.erase i).card := by
    rw [hA,card_sdiff_add_card_eq_card hD0,card_powerset]
  have hd:=slices_card D i
  rw [degree_eq_upper D i]
  omega

#print axioms dual_deficit
#print axioms dual_degree
end UCSizeStability.Hered
