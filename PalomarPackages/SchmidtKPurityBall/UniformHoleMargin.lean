module
public import ObliqueWitnessMargin
public import OrthogonalFrameSplit

@[expose] public section
open Finset Matrix Complex PPTBoundary SchmidtTwo QubitCollar
open scoped BigOperators ComplexConjugate ComplexOrder Matrix.Norms.Frobenius
namespace SchmidtCollar
noncomputable section
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.style.haveILetI false
set_option maxHeartbeats 900000
variable {A B:Type*}[Fintype A][Fintype B][DecidableEq A][DecidableEq B]

/-- All constants below depend only on the hole codimension. -/
def columnEta(k:ℕ):ℝ:=1/(33000000*((k:ℝ)+1))
def gapTau(k:ℕ):ℝ:=columnEta k^2/2
def entangledMargin(k:ℕ):ℝ:=(1/4:ℝ)^(4*k)*(gapTau k/2)^k/(52:ℝ)^(8*k)
def relativeMargin(k:ℕ):ℝ:=min (entangledMargin k) ((1/4:ℝ)^2/(2*(52:ℝ)^4))

theorem columnEta_pos(k:ℕ):0<columnEta k:=by unfold columnEta;positivity
theorem columnEta_small(k:ℕ):columnEta k≤1/1000:=by
  unfold columnEta
  apply (div_le_iff₀ (by positivity:0<33000000*((k:ℝ)+1))).mpr
  have h:0≤(k:ℝ):=Nat.cast_nonneg _
  nlinarith
theorem gapTau_pos(k:ℕ):0<gapTau k:=by unfold gapTau;positivity [columnEta_pos k]
theorem gapTau_lt_one(k:ℕ):gapTau k<1:=by
  unfold gapTau
  have h:columnEta k^2≤(1/1000:ℝ)^2:=
    (sq_le_sq₀ (columnEta_pos k).le (by norm_num)).mpr (columnEta_small k)
  nlinarith
theorem gapTau_sqrt(k:ℕ):Real.sqrt (2*gapTau k)=columnEta k:=by
  unfold gapTau
  rw [show 2*(columnEta k^2/2)=columnEta k^2 by ring,
    Real.sqrt_sq_eq_abs,abs_of_pos (columnEta_pos k)]
theorem relativeMargin_pos(k:ℕ):0<relativeMargin k:=by
  unfold relativeMargin entangledMargin
  apply lt_min
  · positivity [gapTau_pos k]
  · norm_num

theorem columnEta_frob(k:ℕ):Real.sqrt k*(33*columnEta k)≤(1/1000000:ℝ):=by
  have h:Real.sqrt k≤(k:ℝ)+1:=by
    apply (sq_le_sq₀ (Real.sqrt_nonneg _) (by positivity)).mp
    rw [Real.sq_sqrt (by positivity)]
    nlinarith [sq_nonneg (k:ℝ),Nat.cast_nonneg (α:=ℝ) k]
  calc
    _≤((k:ℝ)+1)*(33*columnEta k):=mul_le_mul_of_nonneg_right h (by positivity [columnEta_pos k])
    _=_:=by unfold columnEta;field_simp;ring

theorem approximate_hole_columns {k:ℕ}(Q:Matrix (A×B) (Fin k) ℂ)(hq:Qᴴ*Q=1)
    (hk:1≤k)(h:∀w:Fin k→ℂ,mass w=1→
      ¬((1-gapTau k) •(1:Matrix B B ℂ)-reducedB (Q*ᵥw)).PosSemidef):
    ∃P:Matrix (A×B) (Fin k) ℂ,CommonColumns P∧‖P-Q‖≤(1/1000000:ℝ):=by
  letI:Nonempty (Fin k):=⟨⟨0,by omega⟩⟩
  let q(i:Fin k):A×B→ℂ:=fun a=>Q a i
  have hcol:columnsOf q=Q:=by ext a i;rfl
  have hmass(i:Fin k):mass (q i)=1:=isometry_col_mass Q hq i
  have horth(i j:Fin k)(hne:i≠j):linf (q i) (q j)=0:=by
    exact (isometry_col_inner Q hq i j).trans (ite_eq_right hne)
  have hQ(i:Fin k):Q*ᵥ(Pi.single i 1)=q i:=by
    rw [Matrix.mulVec_single,MulOpposite.op_one,one_smul]
    funext a
    rfl
  have single(i:Fin k):∃a:A→ℂ,∃b:B→ℂ,eNorm a=1∧eNorm b=1∧
      eNorm (prodVec a b-q i)≤columnEta k:=by
    have hi:=h (Pi.single i 1) (unit_basis_mass i)
    rw [hQ i] at hi
    obtain ⟨a,b,ha,hb,hn⟩:=near_product_of_small_gap (q i) (hmass i)
      (gapTau_pos k).le (gapTau_lt_one k) hi
    rw [gapTau_sqrt,eNorm_sub_symm] at hn
    exact ⟨a,b,ha,hb,hn⟩
  choose a b ha hb hn using single
  have pairs(i j:Fin k)(hne:i≠j):
      ∃x:A→ℂ,∃y:B→ℂ,eNorm x=1∧eNorm y=1∧
        eNorm (holeFrameScale •(q i+q j)-prodVec x y)≤columnEta k:=by
    let w:=holeFrameScale •((Pi.single i 1:Fin k→ℂ)+Pi.single j 1)
    have mw:mass w=1:=paired_basis_mass i j hne
    have ew:Q*ᵥw=holeFrameScale •(q i+q j):=by
      unfold w
      rw [Matrix.mulVec_smul,Matrix.mulVec_add,hQ i,hQ j]
    obtain ⟨x,y,hx,hy,hxy⟩:=near_product_of_small_gap (Q*ᵥw) (by rw [isometry_mass Q hq,mw])
      (gapTau_pos k).le (gapTau_lt_one k) (h w mw)
    rw [gapTau_sqrt,ew] at hxy
    exact ⟨x,y,hx,hy,hxy⟩
  have hcf:=common_factor_family q a b (fun i=>eNorm_unit (hmass i)) ha hb horth
    (columnEta_pos k).le (columnEta_small k) hn pairs
  rcases hcf with ⟨a0,b0,hu,hd⟩|⟨a0,b0,hu,hd⟩
  · let P:=columnsOf (fun i=>prodVec a0 (b0 i))
    refine ⟨P,Or.inl ⟨a0,b0,rfl⟩,?_⟩
    have h1:=columnsDistance (fun i=>prodVec a0 (b0 i)) q (33*columnEta k)
      (by positivity [columnEta_pos k]) hd
    rw [hcol,Fintype.card_fin] at h1
    exact h1.trans (columnEta_frob k)
  · let P:=columnsOf (fun i=>prodVec (a0 i) b0)
    refine ⟨P,Or.inr ⟨a0,b0,rfl⟩,?_⟩
    have h1:=columnsDistance (fun i=>prodVec (a0 i) b0) q (33*columnEta k)
      (by positivity [columnEta_pos k]) hd
    rw [hcol,Fintype.card_fin] at h1
    exact h1.trans (columnEta_frob k)

/-- Uniform relative witness margin at EVERY codimension-k projection,
all finite complex bipartite dimensions, k≥2. No hidden common-factor
or Schmidt-spectrum hypothesis. -/
theorem all_holes_relative_margin {k:ℕ}(hk:2≤k)
    (Q:Matrix (A×B) (Fin k) ℂ)(hq:Qᴴ*Q=1)
    (H:Matrix (A×B) (A×B) ℂ)(hh:H.IsHermitian)
    (hs:H*orthoCompProj Q=H)(hp:relativeKPositive k (orthoCompProj Q) H):
    relativeMargin k*‖H‖≤H.trace.re:=by
  by_cases h:∃w:Fin k→ℂ,mass w=1∧
      ((1-gapTau k) •(1:Matrix B B ℂ)-reducedB (Q*ᵥw)).PosSemidef
  · obtain ⟨r,hr⟩:=Nat.exists_eq_succ_of_ne_zero (show k≠0 by omega)
    subst k
    obtain ⟨w,hw,hgap⟩:=h
    let q:=Q*ᵥw
    have hm:mass q=1:=by unfold q;rw [isometry_mass Q hq,hw]
    obtain ⟨L,hL,hLL,hproj⟩:=orth_frame_split Q hq w hw
    have hP:relativeCofactorPositive q L H:=by
      intro z hz hqz hLz
      have hfix:=cofactorProj_fixed q L z hqz hLz
      rw [hproj] at hfix
      exact hp z hfix hz
    have hS:H*cofactorProj q L=H:=by rw [hproj];exact hs
    have marg:=entangled_cofactor_margin q hm L hL hLL (gapTau (r+1)) (gapTau_pos _).le hgap H hh hS hP
    rw [←frob_sq_eFrob,Real.sqrt_sq_eq_abs,abs_of_nonneg (norm_nonneg H)] at marg
    have h1:entangledMargin (r+1)*‖H‖≤H.trace.re:=by
      unfold entangledMargin
      rw [div_mul_eq_mul_div]
      apply (div_le_iff₀ (by positivity)).mpr
      have e1:4*(r+1)=(r+1)*4:=by omega
      have e2:8*(r+1)=2*((r+1)*4):=by omega
      rw [e1,e2]
      simpa only [mul_comm ((52:ℝ)^(2*((r+1)*4))) H.trace.re] using marg
    exact (mul_le_mul_of_nonneg_right (min_le_left _ _) (norm_nonneg H)).trans h1
  · push Not at h
    obtain ⟨P,hp',hd⟩:=approximate_hole_columns Q hq (by omega) h
    have m:=common_factor_relative_margin hk Q P hq hp' hd H hh hs hp
    exact (mul_le_mul_of_nonneg_right (min_le_right _ _) (norm_nonneg H)).trans m
end
end SchmidtCollar
#print axioms SchmidtCollar.all_holes_relative_margin
