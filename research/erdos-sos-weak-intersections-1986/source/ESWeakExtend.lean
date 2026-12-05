module
public import ESWeakBase

@[expose] public section
namespace ErdosSos1986
open Finset
open scoped Classical
open Module

universe u
local notation "𝔽" => ZMod 2

lemma proper_avoid {r:ℕ} (U:Submodule 𝔽 (Fin r→𝔽)) (hU:U≠⊤) :
    ∃ v:Fin r→𝔽,v∉U := by
  by_contra h
  push_neg at h
  apply hU
  exact top_unique (fun v _=>h v)

/-- Two proper linear subspaces cannot cover any vector space. -/
lemma proper_two_avoid {r:ℕ} (U V:Submodule 𝔽 (Fin r→𝔽))
    (hU:U≠⊤) (hV:V≠⊤) : ∃ v:Fin r→𝔽,v∉U∧v∉V := by
  obtain ⟨u,hu⟩:=proper_avoid U hU
  obtain ⟨v,hv⟩:=proper_avoid V hV
  by_cases huV:u∈V
  · by_cases hvU:v∈U
    · refine ⟨u+v,?_,?_⟩
      · intro h
        apply hu
        simpa using U.sub_mem h hvU
      · intro h
        apply hv
        simpa [add_comm] using V.sub_mem h huV
    · exact ⟨v,hvU,hv⟩
  · exact ⟨u,hu,huV⟩

/-- Deleting one ground vertex from all the column demands. -/
def deleteVertex {α:Type u} [DecidableEq α] (v:α) (B:Finset (Finset α)) :
    Finset (Finset {a:α // a≠v}) :=
  B.image (fun E=>E.subtype (fun a=>a≠v))

lemma deleteVertex_card {α:Type u} [DecidableEq α] (v:α)
    (B:Finset (Finset α)) : (deleteVertex v B).card≤B.card :=
  Finset.card_image_le

lemma deleteVertex_size {α:Type u} [DecidableEq α] {v:α}
    {B:Finset (Finset α)} {r:ℕ} (hB:∀ E∈B,E.card≤r) :
    ∀ D∈deleteVertex v B,D.card≤r := by
  intro D hD
  obtain ⟨E,hE,rfl⟩:=mem_image.mp hD
  rw [Finset.card_subtype,Finset.filter_ne']
  exact (Finset.card_erase_le (s:=E) (a:=v)).trans (hB E hE)

/-- If the deleted vertex is incident with at most two prescribed
uniform edges, one new binary vector extends a representation of
all the shortened demands to the full original demands. -/
theorem representable_extend_low {α:Type u} [DecidableEq α] {r:ℕ}
    {B:Finset (Finset α)} (hU:Uniform r B) (v:α)
    (hdeg:(B.filter fun E=>v∈E).card≤2)
    (hR:Representable r (deleteVertex v B)) : Representable r B := by
  classical
  obtain ⟨M',hM'⟩:=hR
  let M0 (a:α) : Fin r→𝔽 := if h:a≠v then M' ⟨a,h⟩ else 0
  have hli (E:Finset α) (hE:E∈B) : LinearIndepOn 𝔽 M0 (E.erase v:Set α) := by
    let D:=E.subtype (fun a=>a≠v)
    let f : ↥(E.erase v)→D :=
      fun a=>⟨⟨a.val,(mem_erase.mp a.property).1⟩,mem_subtype.mpr (mem_erase.mp a.property).2⟩
    have hf:Function.Injective f := by
      intro a b he
      apply Subtype.ext
      exact congrArg (fun z:D=>z.val.val) he
    have hh:LinearIndependent 𝔽 (fun a:D=>M' a.val) := hM' _ (mem_image_of_mem _ hE)
    have hh':=hh.comp f hf
    change LinearIndependent 𝔽 (fun a:↥(E.erase v)=>M0 a.val)
    convert hh' using 1
    funext a
    simp [M0,f,(mem_erase.mp a.property).1,Function.comp_def]
  let U (E:Finset α) := Submodule.span 𝔽 (M0 '' (E.erase v:Set α))
  have hproper (E:Finset α) (hE:E∈B) (hv:v∈E) : U E≠⊤ := by
    have hset : Set.range (fun a:↥(E.erase v)=>M0 a.val)=M0 '' (E.erase v:Set α) := by
      ext y
      constructor
      · rintro ⟨a,rfl⟩
        exact ⟨a.val,a.property,rfl⟩
      · rintro ⟨a,ha,rfl⟩
        exact ⟨⟨a,ha⟩,rfl⟩
    have hh : Module.finrank 𝔽 (U E) < Module.finrank 𝔽 (Fin r→𝔽) := by
      change Module.finrank 𝔽 (Submodule.span 𝔽 (M0 '' (E.erase v:Set α)))<_
      have hl : LinearIndependent 𝔽 (fun a:↥(E.erase v)=>M0 a.val) := hli E hE
      rw [←hset,finrank_span_eq_card hl,Module.finrank_fintype_fun_eq_card,
        Fintype.card_fin,Fintype.card_coe,card_erase_of_mem hv,hU E hE]
      have hp:=card_pos.mpr ⟨v,hv⟩
      rw [hU E hE] at hp
      omega
    exact ne_of_lt (Submodule.lt_top_of_finrank_lt_finrank hh)
  let C:=B.filter (fun E=>v∈E)
  have hc:C.card≤2:=hdeg
  obtain ⟨w,hw⟩ : ∃ w:Fin r→𝔽,∀ E∈C,w∉U E := by
    rcases (show C.card=0∨C.card=1∨C.card=2 by omega) with h0|h1|h2
    · exact ⟨0,by simp [card_eq_zero.mp h0]⟩
    · obtain ⟨E,hE⟩:=card_eq_one.mp h1
      have hed:E∈C:=by rw [hE];simp
      obtain ⟨w,hw⟩:=proper_avoid (U E) (hproper E (mem_filter.mp hed).1 (mem_filter.mp hed).2)
      refine ⟨w,?_⟩
      intro D hD
      rw [hE,mem_singleton] at hD
      rwa [hD]
    · obtain ⟨E,D,hED,heq⟩:=card_eq_two.mp h2
      have hE:E∈C:=by rw [heq];simp
      have hD:D∈C:=by rw [heq];simp
      obtain ⟨w,hwE,hwD⟩:=proper_two_avoid (U E) (U D)
        (hproper E (mem_filter.mp hE).1 (mem_filter.mp hE).2)
        (hproper D (mem_filter.mp hD).1 (mem_filter.mp hD).2)
      refine ⟨w,?_⟩
      intro J hJ
      rw [heq,mem_insert,mem_singleton] at hJ
      rcases hJ with h|h
      · rwa [h]
      · rwa [h]
  let M (a:α) : Fin r→𝔽 := if a=v then w else M0 a
  refine ⟨M,?_⟩
  intro E hE
  have heq : Set.EqOn M0 M (E.erase v:Set α) := by
    intro x hx
    simp [M,(mem_erase.mp hx).1]
  have hliM:LinearIndepOn 𝔽 M (E.erase v:Set α) :=
    (linearIndepOn_congr heq).mp (hli E hE)
  change LinearIndepOn 𝔽 M (E:Set α)
  by_cases hv:v∈E
  · have heqE : (E:Set α)=insert v (E.erase v:Set α) := by
      rw [←Finset.coe_insert,insert_erase hv]
    rw [heqE]
    apply hliM.insert
    have hImage:M '' (E.erase v:Set α)=M0 '' (E.erase v:Set α) := by
      ext y
      constructor <;> rintro ⟨x,hx,rfl⟩
      · exact ⟨x,hx,heq hx⟩
      · exact ⟨x,hx,(heq hx).symm⟩
    rw [hImage,show M v=w by simp [M]]
    exact hw E (mem_filter.mpr ⟨hE,hv⟩)
  · rwa [erase_eq_of_notMem hv] at hliM

end ErdosSos1986
