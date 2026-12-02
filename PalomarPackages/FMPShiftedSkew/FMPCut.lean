module
public import FMPKernel
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

@[expose] public section
open Finset
namespace FMPInverse
open scoped Classical

/-- The two pieces of a sequence occurring in a column convolution.
The prefix consists of weakly increasing north-step positions of one path;
the suffix consists of strictly decreasing positions of one-step paths.
The upper bound of the common prefix shrinks with its length. -/
def ValidCut (u m:ℕ→ℕ)(lo N:ℕ)(x:ℕ→ℕ)(h:ℕ):Prop :=
  h≤N ∧ lo≤u h ∧
  (∀i<h,lo≤x i ∧ x i≤u h) ∧
  (∀i j,i≤j→j<h→x i≤x j) ∧
  (∀i,h≤i→i<N→m i≤x i ∧ x i≤u (i+1)) ∧
  (∀i j,h≤i→i<j→j<N→x j<x i)

def CanUp (lo N:ℕ)(x:ℕ→ℕ)(h:ℕ):Prop :=
  h<N ∧ lo≤x h ∧ (h=0 ∨ x (h-1)≤x h)

theorem valid_up (u m:ℕ→ℕ)(lo N:ℕ)(x:ℕ→ℕ)(h:ℕ)
    (hv:ValidCut u m lo N x h)(hu:CanUp lo N x h):
    ValidCut u m lo N x (h+1) := by
  obtain ⟨hN,hlo,hb,hm,hS,hD⟩:=hv
  obtain ⟨hh,hlo',hc⟩:=hu
  have hx:=hS h le_rfl hh
  refine ⟨by omega,hlo'.trans hx.2,?_,?_,?_,?_⟩
  · intro i hi
    rcases eq_or_lt_of_le (show i≤h by omega) with rfl|hil
    · exact ⟨hlo',hx.2⟩
    · have h1:=hb i hil
      have h2 : x i≤x h:=by
        rcases hc with hz|hcomp
        · omega
        · exact (hm i (h-1) (by omega) (by omega)).trans hcomp
      exact ⟨h1.1,h2.trans hx.2⟩
  · intro i j hij hj
    rcases eq_or_lt_of_le (show j≤h by omega) with rfl|hjl
    · rcases eq_or_lt_of_le hij with rfl|hil
      · rfl
      · rcases hc with hz|hcomp
        · omega
        · exact (hm i (j-1) (by omega) (by omega)).trans hcomp
    · exact hm i j hij hjl
  · intro i hi hlt
    exact hS i (by omega) hlt
  · intro i j hi hij hj
    exact hD i j (by omega) hij hj

theorem valid_down (u m:ℕ→ℕ)(lo N:ℕ)(x:ℕ→ℕ)(h:ℕ)
    (hU:Antitone u)(hM:∀i,m i≤lo)
    (hv:ValidCut u m lo N x h)(hh:0<h)(hc:¬CanUp lo N x h):
    ValidCut u m lo N x (h-1) := by
  obtain ⟨hN,hlo,hb,hm,hS,hD⟩:=hv
  have hlast:=hb (h-1) (by omega)
  have hgt : h<N→x h<x (h-1):=by
    intro hlt
    by_contra hn
    have hle:=le_of_not_gt hn
    exact hc ⟨hlt,hlast.1.trans hle,Or.inr hle⟩
  refine ⟨by omega,hlo.trans (hU (by omega)),?_,?_,?_,?_⟩
  · intro i hi
    exact ⟨(hb i (by omega)).1,(hb i (by omega)).2.trans (hU (by omega))⟩
  · intro i j hij hj
    exact hm i j hij (by omega)
  · intro i hi hlt
    rcases eq_or_lt_of_le hi with rfl|hil
    · refine ⟨(hM _).trans hlast.1,?_⟩
      rw [show h-1+1=h by omega]
      exact hlast.2
    · exact hS i (by omega) hlt
  · intro i j hi hij hj
    rcases eq_or_lt_of_le hi with rfl|hil
    · have hjh:h≤j:=by omega
      have hhlt:h<N:=by omega
      rcases eq_or_lt_of_le hjh with rfl|hjl
      · exact hgt hhlt
      · exact (hD h j le_rfl hjl hj).trans (hgt hhlt)
    · exact hD i j (by omega) hij hj

theorem valid_gap_le_one (u m:ℕ→ℕ)(lo N:ℕ)(x:ℕ→ℕ)(h k:ℕ)
    (hv:ValidCut u m lo N x h)(hw:ValidCut u m lo N x k)(_hh:h≤k):
    k≤h+1 := by
  by_contra hbad
  have hm:=hw.2.2.2.1 h (h+1) (by omega) (by omega)
  have hkN:=hw.1
  have hd:=hv.2.2.2.2.2 h (h+1) le_rfl (by omega) (by omega)
  omega

noncomputable def goodCuts (u m:ℕ→ℕ)(lo N:ℕ)(x:ℕ→ℕ):Finset ℕ := by
  classical
  exact (Finset.range (N+1)).filter (ValidCut u m lo N x)

theorem mem_goodCuts (u m:ℕ→ℕ)(lo N:ℕ)(x:ℕ→ℕ)(h:ℕ):
    h∈goodCuts u m lo N x ↔ ValidCut u m lo N x h := by
  classical
  unfold goodCuts
  rw [mem_filter,mem_range]
  constructor
  · exact fun hh=>hh.2
  · exact fun hh=>⟨by have :=hh.1; omega,hh⟩

theorem adjacent_cut_cancel (N h:ℕ)(hh:h<N):
    (-1:ℤ)^(N-h)+(-1:ℤ)^(N-(h+1))=0 := by
  rw [show N-h=N-(h+1)+1 by omega,pow_succ]
  ring

/-- All interior cuts cancel. A surviving cut has empty prefix and either
empty suffix or first suffix position below the prefix's lower boundary. -/
theorem signed_cut_convolution (u m:ℕ→ℕ)(lo N:ℕ)(x:ℕ→ℕ)
    (hU:Antitone u)(hM:∀i,m i≤lo):
    (∑ h∈goodCuts u m lo N x,(-1:ℤ)^(N-h)) =
      if ValidCut u m lo N x 0 ∧ (N=0 ∨ x 0<lo) then (-1:ℤ)^N else 0 := by
  classical
  let g:=goodCuts u m lo N x
  have hg:∀h,h∈g↔ValidCut u m lo N x h:=fun h => mem_goodCuts u m lo N x h
  change (∑h∈g,(-1:ℤ)^(N-h))=_
  by_cases hs:ValidCut u m lo N x 0 ∧ (N=0 ∨ x 0<lo)
  · rw [ite_eq_left hs]
    have he:g={0}:=by
      ext k
      simp only [mem_singleton]
      constructor
      · intro hk
        have hv:=(hg k).mp hk
        have hle:=valid_gap_le_one u m lo N x 0 k hs.1 hv (by omega)
        by_contra hn
        have hk1:k=1:=by omega
        subst k
        rcases hs.2 with hz|hlt
        · have :=hv.1; omega
        · have :=(hv.2.2.1 0 (by omega)).1; omega
      · rintro rfl
        exact (hg 0).mpr hs.1
    rw [he,sum_singleton,Nat.sub_zero]
  · rw [ite_eq_right hs]
    by_cases he:g=∅
    · simp [he]
    obtain ⟨h,hh⟩:=Finset.nonempty_iff_ne_empty.mpr he
    have hv:=(hg h).mp hh
    by_cases hu:CanUp lo N x h
    · have hw:=valid_up u m lo N x h hv hu
      have heq:g={h,h+1}:=by
        ext k
        simp only [mem_insert,mem_singleton]
        constructor
        · intro hk
          have hk':=(hg k).mp hk
          by_cases hklt:k<h
          · have :=valid_gap_le_one u m lo N x k (h+1) hk' hw (by omega); omega
          · have :=valid_gap_le_one u m lo N x h k hv hk' (by omega); omega
        · rintro (rfl|rfl)
          · exact hh
          · exact (hg _).mpr hw
      rw [heq,sum_insert (by simp),sum_singleton]
      exact adjacent_cut_cancel N h hu.1
    · have hp:0<h:=by
        by_contra hn
        have hz:h=0:=by omega
        subst h
        apply hs
        refine ⟨hv,?_⟩
        by_cases hN:N=0
        · exact Or.inl hN
        · refine Or.inr (lt_of_not_ge ?_)
          intro hx
          exact hu ⟨by omega,hx,Or.inl rfl⟩
      have hw:=valid_down u m lo N x h hU hM hv hp hu
      have heq:g={h-1,h}:=by
        ext k
        simp only [mem_insert,mem_singleton]
        constructor
        · intro hk
          have hk':=(hg k).mp hk
          by_cases hklt:k<h-1
          · have :=valid_gap_le_one u m lo N x k h hk' hv (by omega); omega
          · have :=valid_gap_le_one u m lo N x (h-1) k hw hk' (by omega); omega
        · rintro (rfl|rfl)
          · exact (hg _).mpr hw
          · exact hh
      rw [heq,sum_insert (by simp; omega),sum_singleton]
      have hc:=adjacent_cut_cancel N (h-1) (by have :=hv.1; omega)
      rwa [show h-1+1=h by omega] at hc

#print axioms signed_cut_convolution
end FMPInverse
