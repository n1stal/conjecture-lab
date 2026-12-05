module
public import SSPhaseExactParity
public meta import Mathlib.Tactic.IntervalCases

@[expose] public section
namespace SimonovitsSos
open Finset
open scoped Classical

def phaseExactHighParity (X s:ℕ) : ℕ := (X/2+s/2)%2

lemma phaseExactC_alt (X s:ℕ) :
    phaseExactC X s =
      if X%2=0 then
        if s%2=0 then 16-20*(phaseExactHighParity X s:ℤ)
        else 1-4*(phaseExactHighParity X s:ℤ)
      else
        if s%2=0 then 9-4*(phaseExactHighParity X s:ℤ)
        else -4-4*(phaseExactHighParity X s:ℤ) := by
  have hx : X%4=0 ∨ X%4=1 ∨ X%4=2 ∨ X%4=3 := by omega
  have hs : s%4=0 ∨ s%4=1 ∨ s%4=2 ∨ s%4=3 := by omega
  rcases hx with hx|hx|hx|hx <;> rcases hs with hs|hs|hs|hs
  all_goals
    have hx2 : X%2 = (X%4)%2 := by omega
    have hs2 : s%2 = (s%4)%2 := by omega
    have hp : phaseExactHighParity X s=((X%4)/2+(s%4)/2)%2 := by
      unfold phaseExactHighParity
      omega
    simp only [hx,hs] at hx2 hs2 hp
    norm_num [phaseExactC,hx,hs,hx2,hs2,hp]

lemma phaseExact_minimal_high_parity {X s lam rho e h:ℕ}
    (hx:3*s+8≤X) (_hl:lam≤1) (_hr:rho≤1) (_he:e≤1) (_hh:h≤1)
    (hA:lam+rho=X%2) (hE:e+h=s%2) :
    phaseExactZ X s lam rho e h%2=phaseExactHighParity X s := by
  unfold phaseExactZ phaseExactHighParity
  omega

private lemma minconst_common {X s lam rho e h:ℕ}
    (hx:3*s+8≤X) (hl:lam≤1) (hr:rho≤1) (he:e≤1) (hh:h≤1)
    (hA:lam+rho=X%2) (hE:e+h=s%2) :
    (s+e+h)%2=0 ∧ (X-s)%2=(lam+rho+e+h)%2 ∧
      phaseExactZ X s lam rho e h%2=phaseExactHighParity X s := by
  exact ⟨by omega,by omega,phaseExact_minimal_high_parity hx hl hr he hh hA hE⟩

/-- In the minimal first-order parity class the exact constant comparison
is a tiny Boolean gate, with the two possible balanced orientations. -/
lemma phaseExact_minconst_upper {X s lam rho e h:ℕ}
    (hx:3*s+8≤X) (hl:lam≤1) (hr:rho≤1) (he:e≤1) (hh:h≤1)
    (hA:lam+rho=X%2) (hE:e+h=s%2) :
    phaseExactConst X s lam rho e h≤phaseExactC X s := by
  obtain ⟨hR,hip,hp⟩:=minconst_common hx hl hr he hh hA hE
  have hp' : phaseExactHighParity X s=0 ∨ phaseExactHighParity X s=1 := by
    unfold phaseExactHighParity
    omega
  have hX2 : X%2=lam+rho := hA.symm
  have hS2 : s%2=e+h := hE.symm
  rw [phaseExactC_alt]
  unfold phaseExactConst
  simp only [hR,hip,hp,hX2,hS2]
  interval_cases lam <;> interval_cases rho <;> interval_cases e <;> interval_cases h
  all_goals
    try omega
  all_goals
    rcases hp' with hP|hP <;> norm_num [hP] at *

/-- A winning parity option is attainable. On even physical span choose
the longer parity lattice; the odd/odd orientation follows its high bit. -/
lemma phaseExact_minconst_witness {X s:ℕ} (hx:3*s+8≤X) :
    ∃ lam rho e h:ℕ,lam≤1 ∧ rho≤1 ∧ e≤1 ∧ h≤1 ∧
      lam+rho=X%2 ∧ e+h=s%2 ∧
      phaseExactConst X s lam rho e h=phaseExactC X s := by
  have hx2 : X%2=0 ∨ X%2=1 := by omega
  have hs2 : s%2=0 ∨ s%2=1 := by omega
  have hp2 : phaseExactHighParity X s=0 ∨ phaseExactHighParity X s=1 := by
    unfold phaseExactHighParity
    omega
  rcases hx2 with hX|hX <;> rcases hs2 with hS|hS <;> rcases hp2 with hP|hP
  · refine ⟨0,0,0,0,by decide,by decide,by decide,by decide,by omega,by omega,?_⟩
    obtain ⟨hR,hi,hp⟩:=minconst_common (lam:=0) (rho:=0) (e:=0) (h:=0) hx
      (by decide) (by decide) (by decide) (by decide) (by omega) (by omega)
    norm_num [phaseExactConst,phaseExactC_alt,hR,hi,hp,hP,hX,hS]
  · refine ⟨0,0,0,0,by decide,by decide,by decide,by decide,by omega,by omega,?_⟩
    obtain ⟨hR,hi,hp⟩:=minconst_common (lam:=0) (rho:=0) (e:=0) (h:=0) hx
      (by decide) (by decide) (by decide) (by decide) (by omega) (by omega)
    norm_num [phaseExactConst,phaseExactC_alt,hR,hi,hp,hP,hX,hS]
  · refine ⟨0,0,0,1,by decide,by decide,by decide,by decide,by omega,by omega,?_⟩
    obtain ⟨hR,hi,hp⟩:=minconst_common (lam:=0) (rho:=0) (e:=0) (h:=1) hx
      (by decide) (by decide) (by decide) (by decide) (by omega) (by omega)
    norm_num [phaseExactConst,phaseExactC_alt,hR,hi,hp,hP,hX,hS]
  · refine ⟨0,0,0,1,by decide,by decide,by decide,by decide,by omega,by omega,?_⟩
    obtain ⟨hR,hi,hp⟩:=minconst_common (lam:=0) (rho:=0) (e:=0) (h:=1) hx
      (by decide) (by decide) (by decide) (by decide) (by omega) (by omega)
    norm_num [phaseExactConst,phaseExactC_alt,hR,hi,hp,hP,hX,hS]
  · refine ⟨0,1,0,0,by decide,by decide,by decide,by decide,by omega,by omega,?_⟩
    obtain ⟨hR,hi,hp⟩:=minconst_common (lam:=0) (rho:=1) (e:=0) (h:=0) hx
      (by decide) (by decide) (by decide) (by decide) (by omega) (by omega)
    norm_num [phaseExactConst,phaseExactC_alt,hR,hi,hp,hP,hX,hS]
  · refine ⟨0,1,0,0,by decide,by decide,by decide,by decide,by omega,by omega,?_⟩
    obtain ⟨hR,hi,hp⟩:=minconst_common (lam:=0) (rho:=1) (e:=0) (h:=0) hx
      (by decide) (by decide) (by decide) (by decide) (by omega) (by omega)
    norm_num [phaseExactConst,phaseExactC_alt,hR,hi,hp,hP,hX,hS]
  · refine ⟨0,1,0,1,by decide,by decide,by decide,by decide,by omega,by omega,?_⟩
    obtain ⟨hR,hi,hp⟩:=minconst_common (lam:=0) (rho:=1) (e:=0) (h:=1) hx
      (by decide) (by decide) (by decide) (by decide) (by omega) (by omega)
    norm_num [phaseExactConst,phaseExactC_alt,hR,hi,hp,hP,hX,hS]
  · refine ⟨0,1,1,0,by decide,by decide,by decide,by decide,by omega,by omega,?_⟩
    obtain ⟨hR,hi,hp⟩:=minconst_common (lam:=0) (rho:=1) (e:=1) (h:=0) hx
      (by decide) (by decide) (by decide) (by decide) (by omega) (by omega)
    norm_num [phaseExactConst,phaseExactC_alt,hR,hi,hp,hP,hX,hS]

theorem phaseExact_parity_upper {X s lam rho e h:ℕ} (hx:3*s+100≤X)
    (hl:lam≤1) (hr:rho≤1) (he:e≤1) (hh:h≤1)
    (hpar:(lam+rho)%2=X%2) :
    phaseExactCandidate16 X s lam rho e h≤phaseExactInterval16 X s+phaseExactR X s := by
  rcases phaseExact_penalty hpar hl hr he hh with hbad|⟨hA,hE,hR⟩
  · exact (phaseExact_nonminimal_loses hx hpar hl hr he hh hbad).le
  · have hconst := phaseExact_minconst_upper (by omega) hl hr he hh hA hE
    rw [phaseExact_candidate_expand (by omega) hl hr he hh hpar,phaseExactR_expand]
    have hcoef : (lam:ℤ)+(rho:ℤ)+(e:ℤ)+(h:ℤ)+3*(((s+e+h)%2:ℕ):ℤ)=
        (phaseExactP X s:ℤ) := by unfold phaseExactP;omega
    rw [hcoef]
    omega

theorem phaseExact_parity_attained {X s:ℕ} (hx:3*s+100≤X) :
    ∃ lam rho e h:ℕ,lam≤1 ∧ rho≤1 ∧ e≤1 ∧ h≤1 ∧ (lam+rho)%2=X%2 ∧
      phaseExactCandidate16 X s lam rho e h=phaseExactInterval16 X s+phaseExactR X s := by
  obtain ⟨lam,rho,e,h,hl,hr,he,hh,hA,hE,hConst⟩:=phaseExact_minconst_witness (by omega : 3*s+8≤X)
  have hpar:(lam+rho)%2=X%2 := by omega
  refine ⟨lam,rho,e,h,hl,hr,he,hh,hpar,?_⟩
  rw [phaseExact_candidate_expand (by omega) hl hr he hh hpar,phaseExactR_expand]
  have hcoef : (lam:ℤ)+(rho:ℤ)+(e:ℤ)+(h:ℤ)+3*(((s+e+h)%2:ℕ):ℤ)=
      (phaseExactP X s:ℤ) := by unfold phaseExactP;omega
  rw [hcoef,hConst]
  ring

end SimonovitsSos
#print axioms SimonovitsSos.phaseExact_parity_upper
#print axioms SimonovitsSos.phaseExact_parity_attained
