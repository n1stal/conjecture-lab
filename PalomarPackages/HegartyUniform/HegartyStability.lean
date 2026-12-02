module

public import HegartyAsymptotic
public import HegartySideInjections
public import HegartyArithmetic

@[expose] public section

namespace HegartyStability
open Finset HegartyStabilityComb HegartyInitialCounts HegartyStage1Counts
open HegartySideInjections HegartyStep4 HegartyFinalCounts HegartyAsymptotic

/-- All the new finite quantitative part of the stability upgrade; the initial
    o(n) proximity (which follows from Hegarty–Ognissanti Theorem 1.2) is made
    explicit by the relative distance bound. -/
theorem local_stability (n : ℤ) (hn : 200000000000<n)
    (P N : Finset ℤ) (hp : P⊆Icc 1 n) (hm : N⊆Icc 1 n)
    (hf : FourFree (signed P N))
    (hclose : 1000*(symDist (signed P N) (template n):ℤ)≤n)
    (hsize : 33*n-64≤32*((P.card:ℤ)+(N.card:ℤ))) :
    symDist (signed P N) (template n) ≤ 13000000000000 := by
  obtain ⟨hPR,hNR,hMzero,hMne,hsmall⟩ := close_counts P N n (by omega) hp hm hf hclose
  have hP : ∀ x∈P,1≤x ∧ x≤n := fun x hx => Finset.mem_Icc.mp (hp hx)
  have hN : ∀ x∈N,1≤x ∧ x≤n := fun x hx => Finset.mem_Icc.mp (hm hx)
  have hMn : mc N n=0 := by unfold mc; simp [hMzero]
  let a := (P∩M n).min' hMne
  have ha : a∈P∩M n := Finset.min'_mem _ _
  have hamin : ∀ z∈P∩M n,a≤z := fun z hz => Finset.min'_le _ _ hz
  have han : n≤8*a := by have hh:=Finset.mem_Icc.mp (Finset.mem_inter.mp ha).2; omega
  have hPf := own_free hf
  have hNf := own_free (swap_free hf)
  obtain ⟨hmlow,hllow,hqlow⟩ :=
    initial_bounds P N n a (by omega) hP hN hf hPR hNR hMn ha hamin (by omega)
  have hmup := middle_bound_gamma P n a (by omega) hPf ha hamin
  have hTne : (P∩T n).Nonempty := (hPR 0 (by simp)).mono (Finset.filter_subset _ _)
  let s1 := (P∩T n).min' hTne
  let s2 := (P∩T n).max' hTne
  have h1 : s1∈P∩T n := Finset.min'_mem _ _
  have h2 : s2∈P∩T n := Finset.max'_mem _ _
  have hs1 : ∀ z∈P∩T n,s1≤z := fun z hz => Finset.min'_le _ _ hz
  have hs2 : ∀ z∈P∩T n,z≤s2 := fun z hz => Finset.le_max' _ _ hz
  have hs12 : s1≤s2 := hs1 s2 h2
  let g1 := gap1 P n s1
  let g2 := gap2 P n s1 s2
  let g3 := gap3 P n s2
  let g := gamma P n a
  have hsplit : gc P n=g1+g2+g3 := gap_split P n s1 s2 h1 h2 hs12
  have hgP : 0≤gc P n := Int.natCast_nonneg _
  have hgN : 0≤gc N n := Int.natCast_nonneg _
  have hg1 : 0≤g1 := Int.natCast_nonneg _
  have hg2 : 0≤g2 := Int.natCast_nonneg _
  have hg3 : 0≤g3 := Int.natCast_nonneg _
  have hg : 0≤g := Int.natCast_nonneg _
  have h3 : g3≤g := gamma_above P n a s2 (by omega) (Finset.mem_inter.mp ha).2 h2 hs2 hsmall (by omega)
  have hlP := left_pos_bound P N n s2 hf h2 hs2
  have hlN := left_neg_bound P N n s1 hf h1 hs1
  change lc P n≤gc N n+g3+2 at hlP
  change 4*lc N n≤4*gc N n+g1+5 at hlN
  obtain ⟨_hgnGamma,hgn,_hgamma,hg3up,haup,_hlPup,hg2up⟩ :=
    HegartyArithmetic.stage1 n 1000000 (gc P n) (gc N n) g1 g2 g3 (lc P n) (lc N n)
      (mc P n) a g (by decide) (by omega) hgP hgN hg1 hg2 hg3 hg hmlow hmup han hsplit h3
      (by omega) hllow (by omega)
  -- Exact conversion of interior holes to the dense interval hypothesis.
  have hs1eq : g1=s1-n/2-1 := gap1_exact P n s1 h1 hs1
  have hs2eq : g3=n-s2 := gap3_exact P n s2 h2 hs2
  have hA : P∩T n ⊆ Icc s1 s2 := fun z hz => Finset.mem_Icc.mpr ⟨hs1 z hz,hs2 z hz⟩
  have hholesEq : ((Icc s1 s2)\(P∩T n)) =
      (T n\P).filter (fun z=>s1<z ∧ z<s2) := by
    ext z
    have h1t := Finset.mem_Icc.mp (Finset.mem_inter.mp h1).2
    have h2t := Finset.mem_Icc.mp (Finset.mem_inter.mp h2).2
    simp only [Finset.mem_sdiff,Finset.mem_inter,Finset.mem_filter,T,Finset.mem_Icc]
    constructor
    · intro hz
      have hzt : n/2+1≤z ∧ z≤n := by omega
      have hzp : z∉P := fun hzP => hz.2 ⟨hzP,hzt⟩
      have hz1 : z≠s1 := fun heq => hzp (heq.symm ▸ (Finset.mem_inter.mp h1).1)
      have hz2 : z≠s2 := fun heq => hzp (heq.symm ▸ (Finset.mem_inter.mp h2).1)
      exact ⟨⟨hzt,hzp⟩,by omega⟩
    · intro hz
      exact ⟨by omega,fun hzp => hz.1.2 hzp.1⟩
  have hholes : (((Icc s1 s2)\(P∩T n)).card:ℤ)≤30000000 := by
    rw [hholesEq]
    change g2≤30000000
    omega
  have hB : g1-30000000≤2*((P∩Q n).card:ℤ) := by
    change g1-30000000≤2*qc P n
    omega
  have hlow := low_middle_bound P n 30000000 g1 s1 s2 (by omega) (by decide) hg1 hPf
    hA hholes (by omega) (by omega) (by omega) hB
  have hhm : n-30000000≤32*((P∩M n).card:ℤ) := by
    change n-30000000≤32*mc P n
    omega
  have hupper := step4_upper P n 30000000 g1 (by decide) hg1 (by omega) hPf hlow hhm
  change 128*mc P n≤32*gc P n+max 0 (4*n-24*g1)+60000800000 at hupper
  obtain ⟨_hg1tight,hg1up⟩ := HegartyArithmetic.stage2 n 1000000 60000800000 (gc P n)
    (gc N n) g1 (mc P n) (by decide) (by decide) (by omega) hgN hmlow hupper
  -- The final cardinal comparison with the exact source template.
  have hls := l_tradeoff P N n (by omega) hf hPR hNR
  have hqp := q_tradeoff P n (by omega) hPf hPR
  have hqn := q_tradeoff N n (by omega) hNf hNR
  let e : ℤ := ((P∩M n)\core n).card
  let h : ℤ := (core n\P).card
  let i : ℤ := (core n).card
  let d : ℤ := symDist (signed P N) (template n)
  have he := extra_middle P n a hPf ha
  change 32*e≤32*gc P n+8*a-n+32 at he
  have hi := (core_card_bounds n (by omega)).2
  change 32*i≤n+32 at hi
  have hh := inner_missing P n (by omega)
  change h=i-mc P n+e at hh
  have hd0 := template_dist P N n (by omega) hp hm hMzero
  have hd : d=gc P n+gc N n+lc P n+lc N n+qc P n+qc N n+e+h := by
    unfold d template gc lc qc e h
    exact_mod_cast hd0
  have hres := HegartyArithmetic.finish n 1000000 60000800000 (gc P n) (gc N n)
    g1 g2 g3 (lc P n) (lc N n) (qc P n) (qc N n) (mc P n) a e h i d
    (by decide) (by decide) hsplit hgn hg1up hg2up hg3up haup hgP hgN hmlow
    (by omega) (by omega) (by omega) (by omega) hh hd
  have hfinal : d≤13000000000000 := by omega
  change (symDist (signed P N) (template n):ℤ)≤13000000000000 at hfinal
  exact_mod_cast hfinal

/-- The full new bounded-error upgrade, conditional only on the established
    asymptotic proximity statement of the cited Theorem 1.2.
    This formalizes the mathematical corollary without pretending that the
    prior paper's long theorem itself is already in Lean. -/
theorem conjecture13_from_asymptotic (hA : AsymptoticInput) : Conjecture13 := by
  apply from_oriented hA 200000000001 13000000000000
  intro n hn hn' P N hp hm hf hc hs
  exact local_stability (n:ℤ) (by omega) P N hp hm hf hc hs

#print axioms local_stability
#print axioms conjecture13_from_asymptotic
end HegartyStability
