module
public import CentroidPerturbBasis
public import CentroidRootRecovery
public import CentroidEndpoints
@[expose] public section
noncomputable section

namespace Erdos1976Centroid
open Polynomial Finset
open scoped BigOperators Classical

private theorem smaller_root_interval {n : ℕ} (hn : 0<n) (x:Fin n→ℝ) (a b:ℝ)
    (hinside : ∀j,a<x j∧x j<b) :
    ∃ l u : ℝ, a<l ∧ l≤u ∧ u<b ∧ ∀j,l<x j∧x j<u := by
  have hne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0,hn⟩,Finset.mem_univ _⟩
  obtain ⟨i,hi,hmin⟩ := Finset.exists_min_image _ x hne
  obtain ⟨j,hj,hmax⟩ := Finset.exists_max_image _ x hne
  have hminmax := hmin j hj
  refine ⟨(a+x i)/2,(b+x j)/2,?_,?_,?_,?_⟩
  · linarith [(hinside i).1]
  · linarith [(hinside i).1,(hinside j).2]
  · linarith [(hinside j).2]
  · intro k
    have h₁:=hmin k (Finset.mem_univ k)
    have h₂:=hmax k (Finset.mem_univ k)
    constructor <;> linarith [(hinside i).1,(hinside j).2]

private theorem perturb_gap {p h:ℝ[X]} {l u : ℝ} (hlu:l≤u)
    (hp : ∀t∈Set.Icc l u, |p.eval t|≤1)
    (hin : ∀t∈Set.Icc l u, |p.eval t|=1 → p.eval t*h.eval t<0) :
    ∃ η:ℝ,0<η ∧ ∀ε:ℝ,0<ε→ε≤η→∀t∈Set.Icc l u,|(p+C ε*h).eval t|≤1 := by
  let K : Set ℝ := Set.Icc l u ∩ {t:ℝ | 0≤p.eval t*h.eval t}
  have hK : IsCompact K := isCompact_Icc.inter_right
    (isClosed_le continuous_const ((continuous_poly_eval p).mul (continuous_poly_eval h)))
  have hm : ∃M:ℝ,0≤M ∧ M<1 ∧ ∀t∈K, |p.eval t|≤M := by
    by_cases hne : K.Nonempty
    · obtain ⟨t,ht,hmx⟩ := hK.exists_isMaxOn hne (continuous_poly_eval p).abs.continuousOn
      refine ⟨|p.eval t|,abs_nonneg _,?_,?_⟩
      · apply lt_of_le_of_ne (hp t ht.1)
        intro he
        exact (not_lt_of_ge ht.2) (hin t ht.1 he)
      · exact isMaxOn_iff.mp hmx
    · exact ⟨0,le_rfl,zero_lt_one,fun t ht => False.elim (hne ⟨t,ht⟩)⟩
  obtain ⟨M,hM,hM1,hMmax⟩ := hm
  obtain ⟨t₀,ht₀,hmax⟩ :=
    (isCompact_Icc : IsCompact (Set.Icc l u)).exists_isMaxOn
      ⟨l,le_rfl,hlu⟩ (continuous_poly_eval h).abs.continuousOn
  let H : ℝ := |h.eval t₀|
  have hH : 0≤H := abs_nonneg _
  have hHmax (t:ℝ) (ht:t∈Set.Icc l u): |h.eval t|≤H :=
    isMaxOn_iff.mp hmax t ht
  let η : ℝ := (1-M)/(H+1)
  have hHp : 0<H+1 := by linarith
  have hη : 0<η := div_pos (sub_pos.mpr hM1) hHp
  refine ⟨η,hη,?_⟩
  intro ε hε hεη t ht
  have hεM : ε*(H+1)≤1-M := (le_div_iff₀ hHp).mp hεη
  have hεH : ε*H≤1-M := by linarith
  have heh : ε*|h.eval t|≤1-M :=
    (mul_le_mul_of_nonneg_left (hHmax t ht) hε.le).trans hεH
  have he1 : ε*|h.eval t|≤1 := heh.trans (by linarith)
  have hpt := hp t ht
  simp only [Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_C]
  by_cases hbad : t∈K
  · calc
      |p.eval t+ε*h.eval t|≤|p.eval t| + |ε*h.eval t| := abs_add_le _ _
      _ = |p.eval t| + ε*|h.eval t| := by rw [abs_mul,abs_of_pos hε]
      _ ≤ 1 := by linarith [hMmax t hbad]
  · have hneg : p.eval t*h.eval t<0 := by
      by_contra! hnn
      exact hbad ⟨ht,hnn⟩
    have hp' := abs_le.mp hpt
    have hh' : |ε*h.eval t|≤1 := by rwa [abs_mul,abs_of_pos hε]
    have hh'' := abs_le.mp hh'
    apply abs_le.mpr
    by_cases hsign : 0≤p.eval t
    · have hsign' : h.eval t≤0 := by
        by_contra! hpos
        exact (not_lt_of_ge (mul_nonneg hsign hpos.le)) hneg
      have hmul := mul_nonpos_of_nonneg_of_nonpos hε.le hsign'
      constructor <;> linarith
    · have hsign' : 0≤h.eval t := by
        by_contra! hneg'
        exact (not_lt_of_ge (mul_nonneg_of_nonpos_of_nonpos (le_of_not_ge hsign)
          hneg'.le)) hneg
      have hmul := mul_nonneg hε.le hsign'
      have hple : p.eval t≤0 := le_of_not_ge hsign
      constructor <;> linarith

theorem unsaturated_improves {n : ℕ} (hn : 2≤n)
    {x:Fin n→ℝ} {a b:ℝ} (hf:Feasible n x a b)
    (hinj:Function.Injective x) (hinside:∀i,a<x i∧x i<b)
    (hB:(rootPoly x).eval b=1)
    (c:Fin (n-1)→ℝ) (hc:StrictMono c)
    (hcIn:∀i,a<c i∧c i<b)
    (hcsign:∀i,0<(-1:ℝ)^(n-1-i.val)*(rootPoly x).eval (c i))
    (hcAll:∀t,(rootPoly x).derivative.eval t=0→∃j,t=c j)
    (i:Fin (n-1)) (hi:|(rootPoly x).eval (c i)|<1) :
    ∃y:Fin n→ℝ,∃l b':ℝ,b<b'∧Feasible n y l b' := by
  let q := rootPoly x
  obtain ⟨h,hdeg,hbneg,hcent⟩ :=
    inward_perturbation hn q c hc b (fun j => (hcIn j).2) hcsign i
  obtain ⟨l,u,hal,hlu,hub,hroot⟩ := smaller_root_interval (by omega) x a b hinside
  have hqBound (t:ℝ) (ht:t∈Set.Icc l u) : |q.eval t|≤1 :=
    hf.eval_bound ⟨hal.le.trans ht.1,ht.2.trans hub.le⟩
  have hqIn (t:ℝ) (ht:t∈Set.Icc l u) (he:|q.eval t|=1) :
      q.eval t*h.eval t<0 := by
    have hd : q.derivative.eval t=0 := abs_eval_one_derivative_zero q
      (fun z hz=>hf.eval_bound hz) (hal.trans_le ht.1) (lt_of_le_of_lt ht.2 hub) he
    obtain ⟨j,hj⟩ := hcAll t hd
    have hji : j≠i := by
      intro hji
      subst j
      rw [hj] at he
      exact (not_lt_of_ge (le_of_eq he.symm)) hi
    rw [hj]
    exact hcent j hji
  obtain ⟨δ,hδ,hδprop⟩:= perturb_gap hlu hqBound hqIn
  obtain ⟨η,hη,hηprop⟩ := perturbed_real_roots hn x hinj hf.mean_zero l u hroot h hdeg
  let ε : ℝ := min δ (η/2)
  have hε : 0<ε := lt_min hδ (by linarith)
  have hεδ : ε≤δ := min_le_left _ _
  have hεη : ε<η := (min_le_right _ _).trans_lt (by linarith)
  obtain ⟨y,hmean,hy,hyPoly⟩ := hηprop ε hε hεη
  have hyb : ∀j,y j<b := fun j => (hy j).2.trans hub
  have hBlt : distProd y b<1 := by
    have hnn := rootPoly_eval_nonneg_right y b (fun j => (hyb j).le)
    rw [←abs_eval_rootPoly,abs_of_nonneg hnn,hyPoly,Polynomial.eval_add,
      Polynomial.eval_mul,Polynomial.eval_C,hB]
    have hh := mul_neg_of_pos_of_neg hε hbneg
    linarith
  have hyF : Feasible n y l b := by
    refine ⟨hmean,hlu.trans hub.le,fun j => ⟨(hy j).1.le,(hyb j).le⟩,?_⟩
    intro t ht
    by_cases hu : t≤u
    · rw [←abs_eval_rootPoly,hyPoly]
      exact hδprop ε hε hεδ t ⟨ht.1,hu⟩
    · apply le_trans _ hBlt.le
      unfold distProd
      apply Finset.prod_le_prod₀ (fun j _ => abs_nonneg _)
      intro j _
      rw [abs_of_nonneg (by linarith [(hy j).2]),
        abs_of_nonneg (by linarith [hyb j])]
      linarith [ht.2]
  obtain ⟨b',hb',hf'⟩ := extend_right_of_lt hyF hBlt
  exact ⟨y,l,b',hb',hf'⟩

end Erdos1976Centroid
