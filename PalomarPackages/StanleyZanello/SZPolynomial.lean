module
public import SZSource
public import SZGaussian
@[expose] public section
open Polynomial
namespace SZ

/-- Nonnegative coefficients and a single monotonicity peak, including zero
padding at negative degrees and beyond the polynomial's support. -/
def NonnegativeUnimodal (P:Polynomial ℤ) : Prop :=
  (∀ r:ℤ,0≤coeffZ P r) ∧
  ∃ peak:ℤ,0≤peak ∧
    (∀ r:ℤ,r<peak → coeffZ P r≤coeffZ P (r+1)) ∧
    (∀ r:ℤ,peak≤r → coeffZ P (r+1)≤coeffZ P r)

/-- The exact polynomial in Stanley–Zanello's paper, with m,b the top
arguments of the two Gaussian polynomials and the stated integer shift. -/
noncomputable def sourcePolynomial (k m b:ℕ) : Polynomial ℤ :=
    gaussian k (m-k) - X^(sourceShift k m b).toNat * gaussian (k-2) (b-(k-2))

lemma nonnegative_unimodal_of_lower (P:Polynomial ℤ) (N:ℕ)
    (hsym:∀ r:ℤ,coeffZ P ((N:ℤ)-r)=coeffZ P r)
    (hlow:∀ r:ℤ,2*r≤N → coeffZ P (r-1)≤coeffZ P r) :
    NonnegativeUnimodal P := by
  let p:ℤ:=(N:ℤ)/2
  have hp:0≤p:=by dsimp [p]; omega
  have hpp:2*p≤N:=by dsimp [p]; omega
  have hp2:N≤2*p+1:=by dsimp [p]; omega
  have hn (r:ℕ) (hr:2*(r:ℤ)≤N) : 0≤coeffZ P r := by
    induction r with
    | zero =>
      have h:=hlow 0 (by omega)
      norm_num at h
      simpa using h
    | succ r ih =>
      have hr' : 2*(r:ℤ)≤N:=by omega
      have h:=hlow (r+1) (by omega)
      rw [show (r:ℤ)+1-1=r by ring] at h
      simpa using (ih hr').trans h
  have hnZ (r:ℤ) (hr:2*r≤N) : 0≤coeffZ P r := by
    by_cases hnneg:r<0
    · rw [coeffZ_neg P hnneg]
    · have h:((r.toNat:ℕ):ℤ)=r:=Int.toNat_of_nonneg (by omega)
      rw [←h] at hr ⊢
      exact hn _ hr
  refine ⟨?_,p,hp,?_,?_⟩
  · intro r
    by_cases hr:2*r≤N
    · exact hnZ r hr
    · rw [←hsym r]
      apply hnZ
      omega
  · intro r hr
    have hh:=hlow (r+1) (by omega)
    simpa using hh
  · intro r hr
    by_cases hmid:2*r<N
    · have he:(N:ℤ)-r=r+1:=by omega
      rw [←he,hsym]
    · have hh:=hlow ((N:ℤ)-r) (by omega)
      rw [show (N:ℤ)-r-1=(N:ℤ)-(r+1) by ring,hsym,hsym] at hh
      exact hh

lemma nonunimodal_drop_rise (P:Polynomial ℤ)
    (h1:coeffZ P 1<coeffZ P 0) (h2:coeffZ P 1<coeffZ P 2) :
    ¬NonnegativeUnimodal P := by
  rintro ⟨_,p,hp,hinc,hdec⟩
  by_cases hpos:0<p
  · have h:=hinc 0 hpos
    norm_num at h
    omega
  · have h:=hdec 1 (by omega)
    norm_num at h
    omega

lemma source_geometry (k m b:ℕ) (hk:5≤k) (hm:k≤m) (hb:k-2≤b)
    (hbnd:((k:ℤ)-2)*(b:ℤ)≤(k:ℤ)*(m:ℤ)-4*(k:ℤ)+4)
    (hp:Even ((k:ℤ)*((m:ℤ)-(b:ℤ)))) :
    0≤sourceShift k m b ∧
    2*(sourceShift k m b).toNat+(k-2)*(b-(k-2))=k*(m-k) := by
  have hshift:=source_shift_eq k m b hp
  have hs:0≤sourceShift k m b:=by linarith
  refine ⟨hs,?_⟩
  have hsN:((sourceShift k m b).toNat:ℤ)=sourceShift k m b:=Int.toNat_of_nonneg hs
  have hcastA:((m-k:ℕ):ℤ)=(m:ℤ)-k:=by rw [Nat.cast_sub hm]
  have hcastB:((b-(k-2):ℕ):ℤ)=(b:ℤ)-((k:ℤ)-2):=by
    rw [Nat.cast_sub hb,Nat.cast_sub (by omega:2≤k)]; norm_num
  have hcastK:((k-2:ℕ):ℤ)=(k:ℤ)-2:=by rw [Nat.cast_sub (by omega:2≤k)]; norm_num
  exact_mod_cast (show (2:ℤ)*((sourceShift k m b).toNat:ℤ)+((k-2:ℕ):ℤ)*((b-(k-2):ℕ):ℤ)=(k:ℤ)*((m-k:ℕ):ℤ) by
      rw [hsN,hcastA,hcastB,hcastK]
      linarith [show ((k:ℤ)-2)*((b:ℤ)-((k:ℤ)-2))=
        ((k:ℤ)-2)*(b:ℤ)-((k:ℤ)-2)^2 by ring,
        show (k:ℤ)*((m:ℤ)-(k:ℤ))=(k:ℤ)*(m:ℤ)-(k:ℤ)^2 by ring])

lemma source_symmetry (k m b:ℕ) (hcenter:2*(sourceShift k m b).toNat+(k-2)*(b-(k-2))=k*(m-k)) :
    ∀ r:ℤ, coeffZ (sourcePolynomial k m b) ((k*(m-k):ℕ)-r)=coeffZ (sourcePolynomial k m b) r := by
  intro r
  unfold sourcePolynomial
  rw [coeffZ_sub,coeffZ_sub,coeffZ_shift,coeffZ_shift,Nat.cast_mul,gaussian_symmetry]
  have hc:(2:ℤ)*((sourceShift k m b).toNat:ℤ)+((k-2:ℕ):ℤ)*((b-(k-2):ℕ):ℤ)=(k:ℤ)*((m-k:ℕ):ℤ):=by exact_mod_cast hcenter
  have he:(k:ℤ)*((m-k:ℕ):ℤ)-r-((sourceShift k m b).toNat:ℤ)=
      ((k-2:ℕ):ℤ)*((b-(k-2):ℕ):ℤ)-(r-((sourceShift k m b).toNat:ℤ)):=by linarith
  rw [he,gaussian_symmetry]

lemma source_firstDiff (bridge:∀ k A:ℕ,1≤k → ∀ r:ℤ,
    firstDiff k A r=coeffZ (gaussian k A) r-coeffZ (gaussian k A) (r-1))
    (k m b:ℕ) (hk:5≤k) (hs:0≤sourceShift k m b) (r:ℤ) :
    coeffZ (sourcePolynomial k m b) r-coeffZ (sourcePolynomial k m b) (r-1)=
      firstDiff k (m-k) r-firstDiff (k-2) (b-(k-2)) (r-sourceShift k m b) := by
  unfold sourcePolynomial
  rw [coeffZ_sub,coeffZ_sub,coeffZ_shift,coeffZ_shift,
    bridge k (m-k) (by omega),bridge (k-2) _ (by omega),
    Int.toNat_of_nonneg hs]
  have he:r-1-sourceShift k m b=r-sourceShift k m b-1:=by ring
  rw [he]
  ring

/-- Exact source polynomial and exact exceptional case. -/
theorem original_polynomial_of_bridge (bridge:∀ k A:ℕ,1≤k → ∀ r:ℤ,
    firstDiff k A r=coeffZ (gaussian k A) r-coeffZ (gaussian k A) (r-1))
    (k:ℕ) (hk:5≤k) :
    ∃ m0:ℕ, k+2≤m0 ∧ ∀ m b:ℕ,m0≤m → k-2≤b →
      ((k:ℤ)-2)*(b:ℤ)≤(k:ℤ)*(m:ℤ)-4*(k:ℤ)+4 →
      Even ((k:ℤ)*((m:ℤ)-(b:ℤ))) →
      (NonnegativeUnimodal (sourcePolynomial k m b) ↔
        ((k:ℤ)-2)*(b:ℤ)≠(k:ℤ)*(m:ℤ)-4*(k:ℤ)+2) := by
  obtain ⟨m0,hm0,ht⟩:=stanley_zanello_original k hk
  refine ⟨m0,hm0,?_⟩
  intro m b hm hb hbnd hp
  obtain ⟨hs,hcenter⟩:=source_geometry k m b hk (by omega) hb hbnd hp
  have hiff:=ht m b hm hb hbnd hp
  constructor
  · intro hg hex
    have hshift:=source_shift_eq k m b hp
    have hs1:sourceShift k m b=1:=by linarith
    have hsN:(sourceShift k m b).toNat=1:=by omega
    have hc:2+(k-2)*(b-(k-2))=k*(m-k):=by simpa [hsN] using hcenter
    obtain ⟨h1,h2⟩:=shift_one_failure k (m-k) (b-(k-2)) hk (by omega) hc
    have h1':=source_firstDiff bridge k m b hk hs 1
    have h2':=source_firstDiff bridge k m b hk hs 2
    rw [hs1] at h1' h2'
    norm_num at h1' h2'
    apply nonunimodal_drop_rise (sourcePolynomial k m b) _ _ hg <;> omega
  · intro hex
    have hlow:=hiff.mpr hex
    apply nonnegative_unimodal_of_lower (sourcePolynomial k m b) (k*(m-k)) (source_symmetry k m b hcenter)
    intro r hr
    by_cases hneg:r<0
    · rw [coeffZ_neg _ hneg,coeffZ_neg _ (by omega)]
    · have hnat:((r.toNat:ℕ):ℤ)=r:=Int.toNat_of_nonneg (by omega)
      have hrN:2*r.toNat≤k*(m-k):=by exact_mod_cast (show (2:ℤ)*(r.toNat:ℤ)≤(k*(m-k):ℕ) by rwa [hnat])
      have hh:=hlow r.toNat hrN
      rw [hnat] at hh
      have heq:=source_firstDiff bridge k m b hk hs r
      omega
theorem stanley_zanello_conjecture (k:ℕ) (hk:5≤k) :
    ∃ m0:ℕ, k+2≤m0 ∧ ∀ m b:ℕ,m0≤m → k-2≤b →
      ((k:ℤ)-2)*(b:ℤ)≤(k:ℤ)*(m:ℤ)-4*(k:ℤ)+4 →
      Even ((k:ℤ)*((m:ℤ)-(b:ℤ))) →
      (NonnegativeUnimodal (sourcePolynomial k m b) ↔
        ((k:ℤ)-2)*(b:ℤ)≠(k:ℤ)*(m:ℤ)-4*(k:ℤ)+2) :=
  original_polynomial_of_bridge firstDiff_gaussian k hk
#print axioms stanley_zanello_conjecture
end SZ
