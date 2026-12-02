module
public import CapePresentation
@[expose] public section
open Finset
namespace CapeZemel
noncomputable section
variable {n:ℕ}

lemma allowedLayer_relabel_swap (w:Equiv.Perm (Fin n)) (η:Fin n→ℕ) (r k l:ℕ)
    (i j:Fin n) (hij:i<j) (hlt:η i<η j) (hη:∀ x,η x≤2)
    (hk:(doubles η).card+r=k) (hl:(doubles η).card+((singles η).card-r)=l)
    (B:Layer (singles η) r) :
    allowedLayer w (singles η) (doubles η) r k l B →
    allowedLayer w ((singles η).map (Equiv.swap i j).toEmbedding)
      ((doubles η).map (Equiv.swap i j).toEmbedding) r k l
      (layerRelabel (singles η) r (Equiv.swap i j) B) := by
  let σ:=Equiv.swap i j
  let S:=singles η
  let D:=doubles η
  have hSD:=content_disjoint η
  have hSD':Disjoint (D.map σ.toEmbedding) (S.map σ.toEmbedding):=(disjoint_map σ.toEmbedding).mpr hSD
  have hk':(D.map σ.toEmbedding).card+r=k:=by rw [card_map]; exact hk
  have hl':(D.map σ.toEmbedding).card+((S.map σ.toEmbedding).card-r)=l:=by rw [card_map,card_map]; exact hl
  rw [allowedLayer_columns w hSD hk hl,allowedLayer_columns w hSD' hk' hl']
  intro h
  let U:=D∪B.val
  let V:=D∪(S\B.val)
  have hweight:weight s(U,V)=η:=constructed_weight hη B.val (layer_sub B)
  have hU:i∈U→j∈U:=by
    apply weight_no_upper_only (P:=s(U,V))
    · rw [hweight]; exact hlt
    · simp
  have hV:i∈V→j∈V:=by
    apply weight_no_upper_only (P:=s(U,V))
    · rw [hweight]; exact hlt
    · simp
  have h1:=col_swap_allowed hij U h.1 hU
  have h2:=col_swap_allowed hij V h.2 hV
  change columnAllowed w (D.map σ.toEmbedding∪B.val.map σ.toEmbedding) ∧
    columnAllowed w (D.map σ.toEmbedding∪(S.map σ.toEmbedding\B.val.map σ.toEmbedding))
  change columnAllowed w (U.map σ.toEmbedding) at h1
  change columnAllowed w (V.map σ.toEmbedding) at h2
  rw [←map_union,←map_sdiff,←map_union]
  exact ⟨h1,h2⟩

lemma supportedLayer_relabel_swap (w:Equiv.Perm (Fin n)) (η:Fin n→ℕ) (r k l:ℕ)
    (i j:Fin n) (hij:i<j) (hlt:η i<η j) (hη:∀ x,η x≤2)
    (hk:(doubles η).card+r=k) (hl:(doubles η).card+((singles η).card-r)=l) :
    (supportedLayer w (singles η) (doubles η) r k l).map
      (relabelFun (singles η) r (Equiv.swap i j)).toLinearMap ≤
    supportedLayer w ((singles η).map (Equiv.swap i j).toEmbedding)
      ((doubles η).map (Equiv.swap i j).toEmbedding) r k l := by
  rintro f ⟨g,hg,rfl⟩
  apply (supportedLayer_iff _ _ _ _ _ _ _).mpr
  intro C hC
  obtain ⟨B,rfl⟩:=(layerRelabel (singles η) r (Equiv.swap i j)).surjective C
  change relabelFun (singles η) r (Equiv.swap i j) g (layerRelabel (singles η) r (Equiv.swap i j) B)=0
  rw [relabelFun_apply]
  apply (supportedLayer_iff _ _ _ _ _ _ _).mp hg
  exact fun hB=>hC (allowedLayer_relabel_swap w η r k l i j hij hlt hη hk hl B hB)

lemma harmonic_inf_eig (S:Column n) (r:ℕ) (hS:S.card=2*r)
    (U:Submodule ℚ (Layer S r→ℚ)) :
    Harmonic S r⊓(U⊓complementEig S r hS)=Harmonic S r⊓U := by
  have hh:=harmonic_in_eig S r hS Fin.val (fun _ _ h=>h)
  apply le_antisymm
  · exact inf_le_inf le_rfl inf_le_left
  · apply le_inf inf_le_left
    exact le_inf inf_le_right (inf_le_left.trans hh)

theorem shape_codim_mono (w:Equiv.Perm (Fin n)) (η:Fin n→ℕ) (r k l:ℕ)
    (i j:Fin n) (hij:i<j) (hlt:η i<η j) (hη:∀ x,η x≤2)
    (hkl:k≤l) (hk:(doubles η).card+r=k) (hl:(doubles η).card+((singles η).card-r)=l)
    (hr:2*r≤(singles η).card) :
    (Fintype.card (AllowedReps w (singles η) (doubles η) r k l) : ℤ)-
      matchingCount w (singles η) (doubles η) k l ≤
    (Fintype.card (AllowedReps w ((singles η).map (Equiv.swap i j).toEmbedding)
      ((doubles η).map (Equiv.swap i j).toEmbedding) r k l) : ℤ)-
      matchingCount w ((singles η).map (Equiv.swap i j).toEmbedding)
      ((doubles η).map (Equiv.swap i j).toEmbedding) k l := by
  let σ:=Equiv.swap i j
  let S:=singles η
  let D:=doubles η
  let S':=S.map σ.toEmbedding
  let D':=D.map σ.toEmbedding
  let U:=supportedLayer w S D r k l
  let V:=supportedLayer w S' D' r k l
  have hSD:Disjoint D S:=content_disjoint η
  have hSD':Disjoint D' S':=(disjoint_map σ.toEmbedding).mpr hSD
  have hk':D'.card+r=k:=by dsimp [D']; rw [card_map]; exact hk
  have hl':D'.card+(S'.card-r)=l:=by dsimp [D',S']; rw [card_map,card_map]; exact hl
  have hr':2*r≤S'.card:=by dsimp [S']; rw [card_map]; exact hr
  have hmap:U.map (relabelFun S r σ).toLinearMap≤V :=
    supportedLayer_relabel_swap w η r k l i j hij hlt hη hk hl
  have hm1:=matchingCount_finrank w S D r k l hSD hk hl hr
  have hm2:=matchingCount_finrank w S' D' r k l hSD' hk' hl' hr'
  change (Fintype.card (AllowedReps w S D r k l):ℤ)-matchingCount w S D k l ≤
    (Fintype.card (AllowedReps w S' D' r k l):ℤ)-matchingCount w S' D' k l
  rw [hm1,hm2]
  have hle1:=Submodule.finrank_mono (show Harmonic S r⊓U≤U from inf_le_right)
  have hle2:=Submodule.finrank_mono (show Harmonic S' r⊓V≤V from inf_le_right)
  rcases lt_or_eq_of_le hkl with hlt'|rfl
  · rw [←presentation_dimension_lt w S D r k l hlt',←presentation_dimension_lt w S' D' r k l hlt']
    change (Module.finrank ℚ U:ℤ)-Module.finrank ℚ ↥(Harmonic S r⊓U) ≤
      (Module.finrank ℚ V:ℤ)-Module.finrank ℚ ↥(Harmonic S' r⊓V)
    have hcodim:=codim_mono_relabel S r σ U V hmap
    change Module.finrank ℚ U-Module.finrank ℚ ↥(Harmonic S r⊓U) ≤ Module.finrank ℚ V-Module.finrank ℚ ↥(Harmonic S' r⊓V) at hcodim
    rw [←Nat.cast_sub hle1,←Nat.cast_sub hle2]
    exact_mod_cast hcodim
  · have hS:S.card=2*r:=by
      have h1:D.card+r=k:=hk
      have h2:D.card+(S.card-r)=k:=hl
      have h3:2*r≤S.card:=hr
      omega
    have hS':S'.card=2*r:=by dsimp [S']; rw [card_map,hS]
    let UE:=U⊓complementEig S r hS
    let VE:=V⊓complementEig S' r hS'
    have hmapE:UE.map (relabelFun S r σ).toLinearMap≤VE:=by
      intro f hf
      obtain ⟨g,hg,rfl⟩:=hf
      exact ⟨hmap ⟨g,hg.1,rfl⟩,eig_relabel S r hS σ g hg.2⟩
    have hcodim:=codim_mono_relabel S r σ UE VE hmapE
    change Module.finrank ℚ UE-Module.finrank ℚ ↥(Harmonic S r⊓UE) ≤
      Module.finrank ℚ VE-Module.finrank ℚ ↥(Harmonic S' r⊓VE) at hcodim
    have hE1:Harmonic S r⊓UE=Harmonic S r⊓U:=harmonic_inf_eig S r hS U
    have hE2:Harmonic S' r⊓VE=Harmonic S' r⊓V:=harmonic_inf_eig S' r hS' V
    rw [hE1,hE2] at hcodim
    rw [←presentation_dimension_eq w S D r k hSD hk hS,←presentation_dimension_eq w S' D' r k hSD' hk' hS']
    change (Module.finrank ℚ UE:ℤ)-Module.finrank ℚ ↥(Harmonic S r⊓U) ≤
      (Module.finrank ℚ VE:ℤ)-Module.finrank ℚ ↥(Harmonic S' r⊓V)
    have hE_le1:=Submodule.finrank_mono (show Harmonic S r⊓UE≤UE from inf_le_right)
    have hE_le2:=Submodule.finrank_mono (show Harmonic S' r⊓VE≤VE from inf_le_right)
    rw [hE1] at hE_le1; rw [hE2] at hE_le2
    rw [←Nat.cast_sub hE_le1,←Nat.cast_sub hE_le2]
    exact_mod_cast hcodim

theorem source_count_mono (w:Equiv.Perm (Fin n)) (η:Fin n→ℕ) (r k l:ℕ)
    (i j:Fin n) (hij:i<j) (hlt:η i<η j) (hη:∀ x,η x≤2)
    (hkl:k≤l) (hk:(doubles η).card+r=k) (hl:(doubles η).card+((singles η).card-r)=l)
    (hr:2*r≤(singles η).card) :
    ((allowedWeight w k l η).card:ℤ)-matchingCoeff w k l η ≤
    ((allowedWeight w k l (η∘Equiv.swap i j)).card:ℤ)-matchingCoeff w k l (η∘Equiv.swap i j) := by
  have hη':∀ x,(η∘Equiv.swap i j) x≤2:=fun x=>hη _
  have hk':(doubles (η∘Equiv.swap i j)).card+r=k:=by rw [doubles_swap,card_map]; exact hk
  have hl':(doubles (η∘Equiv.swap i j)).card+((singles (η∘Equiv.swap i j)).card-r)=l:=by rw [doubles_swap,singles_swap,card_map,card_map]; exact hl
  rw [allowedWeight_eq_reps w η r k l hη hk hl hkl,allowedWeight_eq_reps w _ r k l hη' hk' hl' hkl]
  unfold matchingCoeff
  have h:=shape_codim_mono w η r k l i j hij hlt hη hkl hk hl hr
  rw [←singles_swap,←doubles_swap] at h
  exact h

#print axioms source_count_mono
end
end CapeZemel
