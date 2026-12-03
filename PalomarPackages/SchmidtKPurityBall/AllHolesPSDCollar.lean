module
public import NearestHoleProjection

@[expose] public section
open Finset Matrix Complex PPTBoundary SchmidtTwo SchmidtK QubitCollar
open scoped BigOperators ComplexConjugate ComplexOrder Matrix.Norms.Frobenius
namespace SchmidtCollar
noncomputable section
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option maxHeartbeats 900000
variable {K A B:Type*}[Fintype K][Fintype A][Fintype B][DecidableEq K][DecidableEq A][DecidableEq B]

theorem specM_add_real(U:unitary (Matrix K K ℂ))(f g:K→ℝ):
    specM U f+specM U g=specM U (fun i=>f i+g i):=by
  unfold specM
  rw [←Matrix.add_mul,←Matrix.mul_add]
  congr 1
  congr 1
  ext i j
  by_cases e:i=j <;> simp [Matrix.diagonal_apply,e,Complex.ofReal_add]

theorem specM_real_scale(U:unitary (Matrix K K ℂ))(f:K→ℝ)(c:ℝ):
    c •specM U f=specM U (fun i=>c*f i):=by
  unfold specM
  rw [←Matrix.smul_mul,←Matrix.mul_smul]
  congr 1
  congr 1
  ext i j
  by_cases e:i=j <;> simp [Matrix.diagonal_apply,e,Complex.real_smul,Complex.ofReal_mul]

theorem specM_psd_real(U:unitary (Matrix K K ℂ))(f:K→ℝ)(h:∀i,0≤f i):
    (specM U f).PosSemidef:=by
  have hd:(diagonal (fun i=>(f i:ℂ))).PosSemidef:=Matrix.PosSemidef.diagonal
    (fun i=>Complex.nonneg_iff.mpr ⟨by simp [h i],by simp⟩)
  exact hd.mul_mul_conjTranspose_same (U:Matrix K K ℂ)

theorem specM_distance_sq(U:unitary (Matrix K K ℂ))(f g:K→ℝ):
    ‖specM U f-specM U g‖^2=∑i,(f i-g i)^2:=by
  rw [specM_sub,frob_sq_eFrob,specM_frob]

theorem SNk_add_closed [Nonempty A][Nonempty B]{k:ℕ}(hk:1≤k){X Y:Mat A B}
    (hx:schmidtK k X)(hy:schmidtK k Y):schmidtK k (X+Y):=
  (radial_iff_SNk hk _).mp (radialK_add hk ((radial_iff_SNk hk _).mpr hx) ((radial_iff_SNk hk _).mpr hy))

def projectionCollar(k:ℕ):ℝ:=min 1 (relativeMargin k/2)
theorem projectionCollar_pos(k:ℕ):0<projectionCollar k:=by
  unfold projectionCollar
  exact lt_min zero_lt_one (div_pos (relativeMargin_pos k) (by norm_num))

/-- Uniform full PSD-relative collar about EVERY codimension-k
orthogonal projection, all physical local dimensions. This is stronger
than a supported-face ball and includes arbitrary singular orientations.
No claim that this alone completes the strict radius-k enlargement. -/
theorem all_holes_psd_collar [Nonempty A][Nonempty B]{k:ℕ}(hk:2≤k)
    (hcard:k≤Fintype.card (A×B))
    (Q:Matrix (A×B) (Fin k) ℂ)(hq:Qᴴ*Q=1)
    (X:Mat A B)(hx:X.PosSemidef)(hd:‖X-orthoCompProj Q‖≤projectionCollar k):
    schmidtK k X:=by
  let hh:=hx.isHermitian
  let U:=hh.eigenvectorUnitary
  let f:=hh.eigenvalues
  have hX:X=specM U f:=by
    simpa [specM,U,f,Matrix.star_eq_conjTranspose,Unitary.conjStarAlgAut_apply,Function.comp_def,hh] using hh.spectral_theorem
  obtain ⟨w,R,hw,hR,hproj,hnear⟩:=nearest_hole_projection X hh Q hq hcard
  let S:=orthoCompProj R
  let b(i:A×B):ℝ:=if i∈w then 0 else 1
  have hSb:S=specM U b:=hproj
  have hno:‖X-S‖≤projectionCollar k:=hnear.trans hd
  have hno1:‖X-S‖≤1:=hno.trans (min_le_left _ _)
  have hdist:∑i,(f i-b i)^2=‖X-S‖^2:=by
    rw [hX,hSb,specM_distance_sq]
  have hbot(i:A×B)(hi:i∈w):f i≤1:=by
    have h1:(f i-b i)^2≤∑j,(f j-b j)^2:=
      single_le_sum (f:=fun j=>(f j-b j)^2) (fun _ _=>sq_nonneg _) (mem_univ i)
    rw [hdist,show b i=0 by simp [b,hi],sub_zero] at h1
    have h2:‖X-S‖^2≤1:=(sq_le_sq₀ (norm_nonneg _) zero_le_one).mpr hno1 |>.trans (by norm_num)
    apply (sq_le_sq₀ (hx.eigenvalues_nonneg i) zero_le_one).mp
    simpa only [one_pow] using h1.trans h2
  let a1(i:A×B):ℝ:=if i∈w then 2*f i else 1
  let a2(i:A×B):ℝ:=if i∈w then 0 else 2*f i-1
  let X1:=specM U a1
  let X2:=specM U a2
  have xp:X1.PosSemidef:=by
    apply specM_psd_real
    intro i
    by_cases hi:i∈w
    · simp [a1,hi,hx.eigenvalues_nonneg i,f,hh]
    · simp [a1,hi]
  have h1:eFrob (X1-1)≤(k:ℝ):=by
    unfold X1
    rw [specM_dev]
    calc
      _=∑i∈w,(2*f i-1)^2:=by
        have e(i:A×B):(a1 i-1)^2=if i∈w then (2*f i-1)^2 else 0:=by
          by_cases hi:i∈w <;> simp [a1,hi]
        simp_rw [e]
        rw [←sum_filter]
        simp
      _≤∑i∈w,(1:ℝ):=by
        apply sum_le_sum
        intro i hi
        have hn:0≤f i:=hx.eigenvalues_nonneg i
        nlinarith [mul_nonneg hn (sub_nonneg.mpr (hbot i hi))]
      _=_:=by simp [hw]
  have h2:X2*S=X2:=by
    unfold X2
    rw [hSb,specM_mul]
    congr 1
    funext i
    by_cases hi:i∈w <;> simp [a2,b,hi]
  have d2:‖X2-S‖≤2*‖X-S‖:=by
    apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (by norm_num) (norm_nonneg _))).mp
    unfold X2
    rw [mul_pow,←hdist,hSb,specM_distance_sq]
    rw [Finset.mul_sum]
    apply sum_le_sum
    intro i _
    by_cases hi:i∈w
    · simp [a2,b,hi]
      positivity
    · simp [a2,b,hi]
      ring_nf
      exact le_rfl
  have d3:‖X2-S‖≤relativeMargin k:=by
    have h:=hno.trans (min_le_right _ _)
    linarith
  have sk1:=schmidtK_frobenius_radius k (by omega) X1 xp h1
  have sk2:schmidtK k X2:=relative_margin_ball (by omega) S (orthoCompProj_hermitian R)
    (orthoCompProj_idem R hR) (relativeMargin k) (fun H hH hS hP=>all_holes_relative_margin hk R hR H hH hS hP)
    X2 (specM_herm U a2) h2 d3
  have ave:X=(1/2:ℝ) •(X1+X2):=by
    rw [hX,show X1=specM U a1 from rfl,show X2=specM U a2 from rfl,
      specM_add_real,specM_real_scale]
    congr 1
    funext i
    by_cases hi:i∈w <;> simp [a1,a2,hi]
  rw [ave]
  exact SNk_smul (SNk_add_closed (by omega) sk1 sk2) _ (by norm_num)
end
end SchmidtCollar
#print axioms SchmidtCollar.all_holes_psd_collar
