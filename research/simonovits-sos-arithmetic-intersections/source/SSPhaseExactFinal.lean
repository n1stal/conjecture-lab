module
public import SSPhaseExactUpper
public import SSPhaseExactIntervals

@[expose] public section
namespace SimonovitsSos
open Finset Erdos272Prior
open scoped Classical

/-- Exact maximum in the entire rounded transition band, together with
the sign classification of all maximizing families. -/
theorem phaseExact_band_maximum :
    ∃ N:ℕ,∀ n≥N,∀ k:ℕ,2≤k→k<n→ExactPhaseBand (n-1) (k-1)→
      ∀ F:Finset (Finset ℕ),IsExtremalK k n F →
      (16*(F.card:ℤ)=phaseExactInterval16 (n-1) (k-1)+max 0 (phaseExactR (n-1) (k-1))) ∧
      (phaseExactR (n-1) (k-1)<0→∀ S∈F,HasStep S 1) ∧
      (0<phaseExactR (n-1) (k-1)→¬∀ S∈F,HasStep S 1) := by
  classical
  obtain ⟨N,hN⟩:=phase_large_steps_excluded
  refine ⟨N,?_⟩
  intro n hn k hk hkn hb F hF
  let X:=n-1
  let s:=k-1
  let R:=phaseExactR X s
  let I:=phaseExactInterval16 X s
  have hx:X+1=n := by dsimp [X];omega
  have hs:s+1=k := by dsimp [s];omega
  have hcut:n-1<6*(k-1) := by obtain ⟨_,_,_⟩:=hb;omega
  have hd:=hN n hn k hk hkn hcut F hF
  have hbig:=extremal_card_two hk hkn hF
  have hI:=balanced_interval_lower hk hkn.le hF
  have hIeq : phaseExactI X s=((n-k+2)/2)*((n-k+3)/2) := by
    unfold phaseExactI
    have he:X-s=n-k:=by dsimp [X,s];omega
    rw [he]
  rw [←hIeq] at hI
  have hIc := phaseExact_interval_cast (X:=X) (s:=s) (by dsimp [X,s];omega)
  have hLI:I≤16*(F.card:ℤ) := by
    change phaseExactInterval16 X s≤_
    rw [hIc]
    exact_mod_cast Nat.mul_le_mul_left 16 hI
  obtain ⟨G,hG,hG1,hG2,hGdir,hGcard⟩:=phaseExact_mixed_attained hb
  rw [hx,hs] at hG
  have hGle := hF.2 G hG
  have hLM:I+R≤16*(F.card:ℤ) := by
    change phaseExactInterval16 X s+phaseExactR X s≤_
    rw [←hGcard]
    exact_mod_cast Nat.mul_le_mul_left 16 hGle
  have h1:(apDir F 1).Nonempty := by
    by_contra he
    have hp : ∀ S∈F,HasStep S 2 := by
      intro S hS
      rcases hd S hS with hS'|hS'
      · exact False.elim (he ⟨S,mem_filter.mpr ⟨hS,hS'⟩⟩)
      · exact hS'
    have hh := phaseExact_pure_two_strict hk hbig hF.1 hp
    change F.card<phaseExactI X s at hh
    exact (Nat.not_lt_of_ge hI hh)
  by_cases h2:(apDir F 2).Nonempty
  · have hU:=phaseExact_mixed_upper hk hbig hF.1 h1 h2 hb
    rw [←phaseExact_split hd] at hU
    change 16*(F.card:ℤ)≤I+R at hU
    have hR:0≤R := by omega
    change _=I+max 0 R ∧ (R<0→_) ∧ (0<R→_)
    refine ⟨?_,fun hn=>False.elim (by omega),?_⟩
    · rw [max_eq_right hR]
      omega
    · intro hpos hp
      obtain ⟨S,hS⟩:=h2
      have he := hasStep_unique (hp S (mem_filter.mp hS).1) (mem_filter.mp hS).2
      omega
  · have hp:∀ S∈F,HasStep S 1 := by
      intro S hS
      rcases hd S hS with hh|hh
      · exact hh
      · exact False.elim (h2 ⟨S,mem_filter.mpr ⟨hS,hh⟩⟩)
    have hU:=phaseExact_pure_one_upper hk hbig hF.1 hp
    have hU' : 16*(F.card:ℤ)≤I := by
      change _≤phaseExactInterval16 X s
      rw [hIc]
      exact_mod_cast Nat.mul_le_mul_left 16 hU
    have hR:R≤0 := by omega
    change _=I+max 0 R ∧ (R<0→_) ∧ (0<R→_)
    refine ⟨?_,fun _=>hp,fun hpos=>False.elim (by omega)⟩
    rw [max_eq_left hR]
    omega

/-- In the threshold band an exact zero of the quadratic correction
has both an all-interval maximizing family and an actual mixed one. -/
theorem phaseExact_band_ties :
    ∃ N:ℕ,∀ n≥N,∀ k:ℕ,2≤k→k<n→ExactPhaseBand (n-1) (k-1)→
      phaseExactR (n-1) (k-1)=0 →
      ∀ F:Finset (Finset ℕ),IsExtremalK k n F →
      ∃ G H:Finset (Finset ℕ),IsExtremalK k n G ∧ IsExtremalK k n H ∧
        (∀ S∈G,HasStep S 1) ∧ (apDir H 1).Nonempty ∧ (apDir H 2).Nonempty := by
  obtain ⟨N,hN⟩:=phaseExact_band_maximum
  refine ⟨N,?_⟩
  intro n hn k hk hkn hb hR F hF
  let X:=n-1
  let s:=k-1
  have hx:X+1=n:=by dsimp [X];omega
  have hs:s+1=k:=by dsimp [s];omega
  have hsize:16*(F.card:ℤ)=phaseExactInterval16 X s := by
    have h:= (hN n hn k hk hkn hb F hF).1
    rw [hR,max_self,add_zero] at h
    exact h
  have hIc:=phaseExact_interval_cast (X:=X) (s:=s) (by dsimp [X,s];omega)
  obtain ⟨G,hG,hGdir,hGc⟩:=phaseExact_interval_attained (X:=X) (s:=s)
    (by dsimp [s];omega) (by dsimp [X,s];omega)
  obtain ⟨H,hH,hH1,hH2,hHdir,hHc⟩:=phaseExact_mixed_attained hb
  rw [hx,hs] at hG hH
  have hGc':G.card=F.card := by rw [hIc] at hsize;omega
  have hHc':H.card=F.card := by
    change phaseExactR X s=0 at hR
    change 16*(H.card:ℤ)=phaseExactInterval16 X s+phaseExactR X s at hHc
    rw [hR,add_zero] at hHc
    omega
  have hGe:IsExtremalK k n G := ⟨hG,fun V hV=>by rw [hGc'];exact hF.2 V hV⟩
  have hHe:IsExtremalK k n H := ⟨hH,fun V hV=>by rw [hHc'];exact hF.2 V hV⟩
  exact ⟨G,H,hGe,hHe,hGdir,hH1,hH2⟩

/-- Exact simultaneous maximum among families using precisely steps
one and two (whether or not this maximum beats the unit competitor). -/
theorem phaseExact_mixed_maximum {X s:ℕ} (hb:ExactPhaseBand X s) :
    ∃ F:Finset (Finset ℕ),AdmissibleK (s+1) (X+1) F ∧
      (apDir F 1).Nonempty ∧ (apDir F 2).Nonempty ∧
      (∀ S∈F,HasStep S 1 ∨ HasStep S 2) ∧
      16*(F.card:ℤ)=phaseExactInterval16 X s+phaseExactR X s ∧
      ∀ G:Finset (Finset ℕ),AdmissibleK (s+1) (X+1) G→
        (apDir G 1).Nonempty→(apDir G 2).Nonempty→
        (∀ S∈G,HasStep S 1 ∨ HasStep S 2)→G.card≤F.card := by
  obtain ⟨F,hF,hF1,hF2,hFdir,hFc⟩:=phaseExact_mixed_attained hb
  refine ⟨F,hF,hF1,hF2,hFdir,hFc,?_⟩
  intro G hG hG1 hG2 hGdir
  have h2:2≤s+1:=by obtain ⟨_,_,_⟩:=hb;omega
  obtain ⟨U,hU⟩:=hG1
  obtain ⟨V,hV⟩:=hG2
  have hne:U≠V:=by
    intro he
    rw [he] at hU
    have h:=hasStep_unique (mem_filter.mp hU).2 (mem_filter.mp hV).2
    omega
  have hbig:2≤G.card := by
    have hsub:({U,V}:Finset (Finset ℕ))⊆G := by
      intro W hW
      simp only [mem_insert,mem_singleton] at hW
      rcases hW with rfl|rfl
      · exact (mem_filter.mp hU).1
      · exact (mem_filter.mp hV).1
    simpa [card_pair hne] using card_le_card hsub
  have hband:ExactPhaseBand ((X+1)-1) ((s+1)-1):=by simpa using hb
  have h:=phaseExact_mixed_upper h2 hbig hG ⟨U,hU⟩ ⟨V,hV⟩ hband
  rw [←phaseExact_split hGdir] at h
  simp only [Nat.add_sub_cancel_right] at h
  rw [←hFc] at h
  omega

end SimonovitsSos
#print axioms SimonovitsSos.phaseExact_band_maximum
#print axioms SimonovitsSos.phaseExact_band_ties
#print axioms SimonovitsSos.phaseExact_mixed_maximum
