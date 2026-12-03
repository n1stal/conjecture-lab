module
public import VolumeGapBounds
public import Detector
public import ContactNecessity
public import Mathlib.Order.Interval.Finset.Fin
@[expose] public section
open Finset Matrix Complex
open scoped BigOperators ComplexConjugate ComplexOrder MatrixOrder Matrix.Norms.L2Operator
namespace AbsoluteVolume
noncomputable section
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.style.haveILetI false
set_option linter.unnecessarySimpa false
set_option maxHeartbeats 2400000

abbrev physDim(m n:ℕ):=Fintype.card (Fin m×Fin n)
abbrev Phys(m n:ℕ):=Bipartite (Fin m) (Fin n)
def coord(m n:ℕ):(Fin m×Fin n)≃Fin (physDim m n):=(Fintype.equivOfCardEq (Fintype.card_fin _)).symm
theorem dim_eq(m n:ℕ):physDim m n=m*n:=by simp

/-- Actual diagonal matrix of a spectrum, in a fixed identification
of the two physical factors with the sorted spectral labels. -/
def diagState{m n:ℕ}(x:Fin (physDim m n)→ℝ):Phys m n:=
  diagonal (fun p=>((x (coord m n p)):ℂ))
def absSep{m n:ℕ}(x:Fin (physDim m n)→ℝ):Prop:=
  ∀U:unitary (Phys m n),PPTBoundary.Separable ((U:Phys m n)*diagState x*(U:Phys m n)ᴴ)
def absPPT{m n:ℕ}(x:Fin (physDim m n)→ℝ):Prop:=
  ∀U:unitary (Phys m n),(HildebrandPhysical.pt ((U:Phys m n)*diagState x*(U:Phys m n)ᴴ)).PosSemidef

def gapSpectrum{D:ℕ}(b:ℝ)(g:Fin (D-1)→ℝ)(r:Fin D):ℝ:=
  b+∑i,if r.val<gapIndex i then g i else 0

theorem gapSpectrum_nonneg{D:ℕ}{b:ℝ}{g:Fin (D-1)→ℝ}(hb:0≤b)(hg:∀i,0≤g i):
    ∀r,0≤gapSpectrum b g r:=by
  intro r
  exact add_nonneg hb (sum_nonneg fun i _=>by split <;> simp_all)

theorem gapSpectrum_antitone{D:ℕ}{b:ℝ}{g:Fin (D-1)→ℝ}(hg:∀i,0≤g i):
    Antitone (gapSpectrum b g):=by
  intro r s h
  unfold gapSpectrum
  apply add_le_add (le_refl b)
  apply sum_le_sum
  intro i _
  by_cases hs:s.val<gapIndex i
  · have hr:r.val<gapIndex i:=lt_of_le_of_lt h hs
    simp [gapSpectrum,hs,hr]
  · rw [ite_eq_right hs]
    split <;> simp_all

def prefixDiag(m n k:ℕ):Phys m n:=diagonal (fun p=>if (coord m n p).val<k then 1 else 0)
def prefixProject{m n:ℕ}(U:unitary (Phys m n))(k:ℕ):Phys m n:=
  (U:Phys m n)*prefixDiag m n k*(U:Phys m n)ᴴ

theorem prefix_pos(m n k:ℕ):(prefixDiag m n k).PosSemidef:=by
  rw [prefixDiag,Matrix.posSemidef_diagonal_iff]
  intro i;split <;> simp
theorem prefix_le_one(m n k:ℕ):prefixDiag m n k≤1:=by
  apply Matrix.le_iff.mpr
  have e:(1:Phys m n)-prefixDiag m n k=diagonal (fun p=>1-(if (coord m n p).val<k then 1 else 0)):=by
    ext i j
    by_cases h:i=j <;> simp [prefixDiag,Matrix.one_apply,Matrix.diagonal_apply,h]
  rw [e,Matrix.posSemidef_diagonal_iff]
  intro i
  change 0≤(1:ℂ)-(if (coord m n i).val<k then 1 else 0)
  split <;> simp
theorem prefix_trace{m n k:ℕ}(hk:k<physDim m n):(prefixDiag m n k).trace.re=k:=by
  rw [prefixDiag,Matrix.trace_diagonal,Complex.re_sum]
  simp only [apply_ite Complex.re,Complex.zero_re,Complex.one_re]
  rw [Fintype.sum_equiv (coord m n) (fun p=>if (coord m n p).val<k then (1:ℝ) else 0)
    (fun i=>if i.val<k then (1:ℝ) else 0) (fun _=>rfl)]
  let c:Fin (physDim m n):=⟨k,hk⟩
  simp only [Finset.sum_boole]
  have e:univ.filter (fun i:Fin (physDim m n)=>i.val<k)=Iio c:=by ext i;simp [c,Fin.lt_def]
  rw [e,Fin.card_Iio]

theorem prefixProject_pos{m n:ℕ}(U:unitary (Phys m n))(k:ℕ):(prefixProject U k).PosSemidef:=
  (prefix_pos m n k).mul_mul_conjTranspose_same (U:Phys m n)
theorem prefixProject_le_one{m n:ℕ}(U:unitary (Phys m n))(k:ℕ):prefixProject U k≤1:=by
  have h:(1-prefixDiag m n k).PosSemidef:=Matrix.le_iff.mp (prefix_le_one m n k)
  apply Matrix.le_iff.mpr
  have uu:(U:Phys m n)*(U:Phys m n)ᴴ=1:=U.property.2
  simpa [prefixProject,Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_one,uu] using h.mul_mul_conjTranspose_same (U:Phys m n)
theorem prefixProject_trace{m n k:ℕ}(U:unitary (Phys m n))(hk:k<physDim m n):
    (prefixProject U k).trace.re=k:=by
  have uu:(U:Phys m n)ᴴ*(U:Phys m n)=1:=U.property.1
  rw [prefixProject,Matrix.trace_mul_cycle,uu,Matrix.one_mul]
  exact prefix_trace hk

theorem diagonal_gap{m n:ℕ}(b:ℝ)(g:Fin (physDim m n-1)→ℝ):
    diagState (gapSpectrum b g)=b • (1:Phys m n)+∑i,g i • prefixDiag m n (gapIndex i):=by
  ext p q
  by_cases h:p=q
  · subst q
    simp [diagState,prefixDiag,Matrix.one_apply,Matrix.diagonal_apply,gapSpectrum,Matrix.sum_apply,
      Matrix.smul_apply,Complex.real_smul,mul_ite,Complex.ofReal_sum,Complex.ofReal_add,Complex.ofReal_mul,apply_ite]
  · simp [diagState,prefixDiag,Matrix.one_apply,Matrix.diagonal_apply,Matrix.sum_apply,Matrix.smul_apply,h]

theorem orbit_gap{m n:ℕ}(U:unitary (Phys m n))(b:ℝ)(g:Fin (physDim m n-1)→ℝ):
    (U:Phys m n)*diagState (gapSpectrum b g)*(U:Phys m n)ᴴ=
      b • (1:Phys m n)+∑i,g i • prefixProject U (gapIndex i):=by
  have uu:(U:Phys m n)*(U:Phys m n)ᴴ=1:=U.property.2
  rw [diagonal_gap,Matrix.mul_add,Matrix.add_mul,Matrix.mul_sum,Matrix.sum_mul,
    Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_one,uu]
  simp only [Matrix.mul_smul,Matrix.smul_mul,prefixProject]

theorem diagState_psd{m n:ℕ}{x:Fin (physDim m n)→ℝ}(hx:∀i,0≤x i):
    (diagState x).PosSemidef:=by
  rw [diagState,Matrix.posSemidef_diagonal_iff]
  intro p
  exact Complex.nonneg_iff.mpr ⟨by simpa using hx (coord m n p),by simp⟩

theorem absSep_imp_absPPT{m n:ℕ}{x:Fin (physDim m n)→ℝ}(hx:absSep x):absPPT x:=by
  intro U
  obtain ⟨N,w,a,b,hw,h⟩:=PPTBoundary.pt_sep (hx U)
  rw [h]
  exact Matrix.posSemidef_sum univ (fun i _=>
    (Matrix.posSemidef_vecMulVec_self_star _).smul (hw i))

/-- Full physical sufficient absolute-separability criterion on the
ordered spectrum, with no witness family restriction. -/
theorem absoluteSep_gap_sufficient {m n:ℕ}(hm:2≤m)(b:ℝ)
    (g:Fin (physDim m n-1)→ℝ)(hg:∀i,0≤g i)(hb:0≤b)
    (hL:0<gapL m (physDim m n) g)
    (hbound:gapB m (physDim m n) g+8*(m:ℝ)^2*gapM m (physDim m n) g^2/
      gapL m (physDim m n) g≤b):absSep (gapSpectrum b g):=by
  intro U
  let X:Phys m n:=(U:Phys m n)*diagState (gapSpectrum b g)*(U:Phys m n)ᴴ
  have Xp:X.PosSemidef:=(diagState_psd (gapSpectrum_nonneg hb hg)).mul_mul_conjTranspose_same (U:Phys m n)
  by_contra h
  obtain ⟨W,hh,ht,hw,hn⟩:=PPTBoundary.normalized_detector_exists Xp h
  have ht':W.trace.re=1:=by rw [ht];norm_num
  have hm':2≤Fintype.card (Fin m):=by simpa using hm
  have l':0<gapL (Fintype.card (Fin m)) (physDim m n) g:=by simpa only [Fintype.card_fin] using hL
  have bound':gapB (Fintype.card (Fin m)) (physDim m n) g+8*(Fintype.card (Fin m):ℝ)^2*
      gapM (Fintype.card (Fin m)) (physDim m n) g^2/gapL (Fintype.card (Fin m)) (physDim m n) g≤b:=by
    simpa only [Fintype.card_fin] using hbound
  have hn':0≤(W*X).trace.re:=by
    unfold X
    rw [orbit_gap]
    exact normalized_gap_pair W hh hw ht' hm' b g hg (fun i=>prefixProject U (gapIndex i))
      (fun i=>prefixProject_pos U _) (fun i=>prefixProject_le_one U _)
      (fun i=>prefixProject_trace U (gapIndex_lt i)) l' bound'
  rw [Matrix.trace_mul_comm] at hn'
  linarith

#print axioms absoluteSep_gap_sufficient
#print axioms absSep_imp_absPPT
end
end AbsoluteVolume
