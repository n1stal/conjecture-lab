import FiniteMinmaxWF
open scoped BigOperators
noncomputable section
namespace FranklJoinImage
open FranklWeighted

def ProjectedCertificate (c : ℝ) : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (H : Finset (Finset V)),
    UnionClosed H → Finset.univ ∈ H → Nonempty V →
    ∃ lmb : V→ℝ, (∀ x,0≤lmb x) ∧ (∑ x,lmb x=1) ∧
      ∀ B W, W.Nonempty → UpperIn (maskImage H B) W →
        c≤∑ x,lmb x*rate W x

theorem uniform_certificate (noEmpty : Bool) (c : ℝ) (hc : 0<c) (hc1 : c≤1)
    (hub : UniformBound noEmpty c) : ProjectedCertificate c := by
  classical
  intro V _ _ H hH hTop hV
  let A := {p : Finset V × Finset (Finset V) // p.2.Nonempty ∧ UpperIn (maskImage H p.1) p.2}
  have hA : Nonempty A := by
    have hu : UpperIn (maskImage H Finset.univ) {Finset.univ} := by
      rw [maskImage_top H ⟨_,hTop⟩]
      exact ⟨fun _ h=>h,fun _ _ _ h _=>h⟩
    exact ⟨⟨(Finset.univ,{Finset.univ}),Finset.singleton_nonempty _,hu⟩⟩
  let f (a : A) (x : V) := rate a.val.2 x
  have hmix : ∀ w:A→ℝ, (∀ a,0≤w a) → (∑ a,w a=1) →
      ∃ x:V,c≤∑ a,w a*f a x := by
    intro w hw hn
    exact general_mixture noEmpty c hc hc1 hub H hH hTop hV (fun a:A=>a.val.1)
      (fun a:A=>a.val.2) (fun a=>a.prop.1) (fun a=>a.prop.2) w hw hn
  obtain ⟨lmb,hl,hln,hh⟩ := finite_minmax c f hA hmix
  exact ⟨lmb,hl,hln,fun B W hne hu=> hh ⟨(B,W),hne,hu⟩⟩

theorem support_union_mem {V : Type} [DecidableEq V] (H : Finset (Finset V))
    (hH : UnionClosed H) (hne : H.Nonempty) : H.biUnion id∈H := by
  classical
  have h (S : Finset (Finset V)) (hs : S⊆H) (hn : S.Nonempty) : S.biUnion id∈H := by
    induction S using Finset.induction_on with
    | empty => simp at hn
    | insert A S hA ih =>
      have ha : A∈H := hs (Finset.mem_insert_self _ _)
      rw [Finset.biUnion_insert]
      by_cases hn' : S.Nonempty
      · exact hH _ ha _ (ih (fun a ha=>hs (Finset.mem_insert_of_mem ha)) hn')
      · rw [Finset.not_nonempty_iff_eq_empty.mp hn']; simpa using ha
  exact h H (Finset.Subset.refl H) hne

theorem certificate_uniform (noEmpty : Bool) (c : ℝ) (hcert : ProjectedCertificate c) :
    UniformBound noEmpty c := by
  classical
  intro V _ _ H hH hnt _
  obtain ⟨A,hA,x,hx⟩ := hnt
  let U := H.biUnion id
  let T := ↥U
  have hxU : x∈U := Finset.mem_biUnion.mpr ⟨A,hA,hx⟩
  have hT : Nonempty T := ⟨⟨x,hxU⟩⟩
  let φ (B : Finset V) : Finset T := B.subtype (fun x=>x∈U)
  let G := H.image φ
  have hφ {B : Finset V} (hb : B∈H) : B⊆U := fun y hy=>Finset.mem_biUnion.mpr ⟨B,hb,hy⟩
  have hinj : Set.InjOn φ ↑H := by
    intro B hb C hc he
    ext y
    constructor
    · intro hy
      let y' : T := ⟨y,hφ hb hy⟩
      have h : y'∈φ B := Finset.mem_subtype.mpr hy
      rw [he] at h
      exact Finset.mem_subtype.mp h
    · intro hy
      let y' : T := ⟨y,hφ hc hy⟩
      have h : y'∈φ C := Finset.mem_subtype.mpr hy
      rw [←he] at h
      exact Finset.mem_subtype.mp h
  have hgc : G.card=H.card := Finset.card_image_of_injOn hinj
  have hG : UnionClosed G := by
    intro X hX Y hY
    obtain ⟨B,hB,rfl⟩ := Finset.mem_image.mp hX
    obtain ⟨C,hC,rfl⟩ := Finset.mem_image.mp hY
    apply Finset.mem_image.mpr ⟨B∪C,hH _ hB _ hC,?_⟩
    ext i
    change i ∈ (B∪C).subtype (fun x=>x∈U) ↔ i ∈ (φ B)∪(φ C)
    rw [Finset.mem_union]
    change (i∈(B∪C).subtype (fun x=>x∈U)) ↔ (i∈B.subtype (fun x=>x∈U) ∨ i∈C.subtype (fun x=>x∈U))
    rw [Finset.mem_subtype,Finset.mem_subtype,Finset.mem_subtype,Finset.mem_union]
  have htop : Finset.univ∈G := by
    have hu : U∈H := support_union_mem H hH ⟨A,hA⟩
    apply Finset.mem_image.mpr ⟨U,hu,?_⟩
    exact Finset.eq_univ_iff_forall.mpr (fun i=>Finset.mem_subtype.mpr i.prop)
  have himage : maskImage G ∅=G := by simp [maskImage]
  obtain ⟨lmb,hl,hln,hh⟩ := hcert T G hG htop hT
  have hr : c≤∑ i:T,lmb i*rate G i := hh ∅ G ⟨_,htop⟩
    (by rw [himage]; exact ⟨fun _ h=>h,fun _ _ _ h _=>h⟩)
  let _ : Nonempty T := hT
  obtain ⟨i,_,hmax⟩ := Finset.univ.exists_max_image (rate G) Finset.univ_nonempty
  have hrate : c≤rate G i := by
    calc
      c≤∑ j:T,lmb j*rate G j := hr
      _≤∑ j:T,lmb j*rate G i := Finset.sum_le_sum (fun j hj=>mul_le_mul_of_nonneg_left (hmax j hj) (hl j))
      _=rate G i := by rw [←Finset.sum_mul,hln,one_mul]
  have hfilt : G.filter (fun X=>i∈X) = (H.filter (fun B=>i.val∈B)).image φ := by
    ext X
    simp only [G,Finset.mem_filter,Finset.mem_image]
    constructor
    · rintro ⟨⟨B,hB,rfl⟩,hi⟩
      exact ⟨B,⟨hB,Finset.mem_subtype.mp hi⟩,rfl⟩
    · rintro ⟨B,⟨hB,hi⟩,rfl⟩; exact ⟨⟨B,hB,rfl⟩,Finset.mem_subtype.mpr hi⟩
  have hcount : (G.filter (fun X=>i∈X)).card = (H.filter (fun B=>i.val∈B)).card := by
    rw [hfilt]
    exact Finset.card_image_of_injOn (fun B hB C hC e =>hinj (Finset.mem_filter.mp hB).1 (Finset.mem_filter.mp hC).1 e)
  have hpos : 0<(G.card:ℝ) := by exact_mod_cast Finset.card_pos.mpr ⟨_,htop⟩
  refine ⟨i.val,?_⟩
  unfold rate at hrate
  have h := (le_div_iff₀ hpos).mp hrate
  rwa [hgc,hcount] at h

/-- Exact equivalence at every meaningful real abundance threshold, covering
each empty-row convention independently. The right side is one coordinate
weight that works across all masked images and all their nonempty upsets. -/
theorem uniform_iff_projected_certificate (noEmpty : Bool) (c : ℝ) (hc : 0<c) (hc1:c≤1) :
    UniformBound noEmpty c ↔ ProjectedCertificate c :=
  ⟨uniform_certificate noEmpty c hc hc1,certificate_uniform noEmpty c⟩

#print axioms uniform_iff_projected_certificate
end FranklJoinImage

namespace FranklJoinImage

theorem uniform_iff_projected_certificate_all (noEmpty : Bool) (c : ℝ) :
    FranklWeighted.UniformBound noEmpty c ↔ ProjectedCertificate c := by
  classical
  refine ⟨?_,certificate_uniform noEmpty c⟩
  intro hub
  by_cases hc : 0<c
  · have hc1 : c≤1 := by
      have huc : FranklWeighted.UnionClosed ({Finset.univ}:Finset (Finset Unit)) := by
        intro A ha B hb
        simp only [Finset.mem_singleton] at ha hb ⊢
        rw [ha,hb,Finset.union_self]
      have hnt : FranklWeighted.NontrivialSupport ({Finset.univ}:Finset (Finset Unit)) := ⟨_,Finset.mem_singleton_self _,(),Finset.mem_univ _⟩
      have hno : (∅:Finset Unit) ∉ ({Finset.univ}:Finset (Finset Unit)) := by decide
      obtain ⟨i,hi⟩ := hub Unit {Finset.univ} huc hnt (fun _=>hno)
      simpa [Finset.filter_singleton] using hi
    exact uniform_certificate noEmpty c hc hc1 hub
  · intro V _ _ H _ _ hV
    let x := Classical.choice hV
    refine ⟨fun i => if i=x then 1 else 0,?_,?_,?_⟩
    · intro i; change (0:ℝ) ≤ if i=x then 1 else 0; split_ifs <;> positivity
    · simp
    · intro B W hne hup
      have hh : 0≤rate W x := (rate_bounds W hne x).1
      simp
      linarith

#print axioms uniform_iff_projected_certificate_all
end FranklJoinImage
