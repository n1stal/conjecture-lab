module
public import BaxterSignMoments
public import Mathlib.Algebra.Order.Floor.Semiring
public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Analysis.Complex.Basic

@[expose] public section
noncomputable section
namespace BaxterNLFT
open scoped BigOperators
set_option maxRecDepth 4096
set_option maxHeartbeats 8000000
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySimpa false
set_option linter.unnecessarySeqFocus false

abbrev Grid (L:ℕ) := Fin (2*L+1)×Fin (2*L+1)
def gridCoord (L:ℕ)(i:Fin (2*L+1)):ℝ := ((i.val:ℝ)-(L:ℝ))/(L:ℝ)
def rawGrid (L:ℕ)(p:Grid L):ℂ := ⟨gridCoord L p.1,gridCoord L p.2⟩
def circleGrid (L:ℕ)(p:Grid L):ℂ :=
  if ‖rawGrid L p‖=0 then 1 else rawGrid L p/(‖rawGrid L p‖:ℂ)

lemma circleGrid_unit (L:ℕ)(p:Grid L):‖circleGrid L p‖=1 := by
  unfold circleGrid
  by_cases h:‖rawGrid L p‖=0
  · simp [h]
  · rw [ite_eq_right h,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (norm_nonneg _)]
    exact div_self h

lemma coordinate_near (L:ℕ)(hL:0<L)(x:ℝ)(hx:|x|≤1):
    ∃ i:Fin (2*L+1),|x-gridCoord L i|≤1/(L:ℝ) := by
  have hLR:(0:ℝ)<L:=by exact_mod_cast hL
  have hxmin:0≤x+1:=by linarith [(abs_le.mp hx).1]
  have hxmax:(x+1)*(L:ℝ)≤(2*L:ℕ):=by
    push_cast
    nlinarith [(abs_le.mp hx).2]
  let v:=⌊(x+1)*(L:ℝ)⌋₊
  have hv:v≤2*L:=Nat.floor_le_of_le hxmax
  let i:Fin (2*L+1):=⟨v,by omega⟩
  refine ⟨i,?_⟩
  have h0:0≤(x+1)*(L:ℝ)-(v:ℝ):=by
    have h:=Nat.floor_le (show 0≤(x+1)*(L:ℝ) by positivity)
    change (v:ℝ)≤_ at h
    linarith
  have h1:(x+1)*(L:ℝ)-(v:ℝ)≤1:=by
    have h:=Nat.lt_floor_add_one ((x+1)*(L:ℝ))
    change _ < (v:ℝ)+1 at h
    linarith
  have he:x-gridCoord L i=((x+1)*(L:ℝ)-(v:ℝ))/(L:ℝ):=by
    unfold gridCoord
    change x-((v:ℝ)-(L:ℝ))/(L:ℝ)=_
    field_simp
    ring
  rw [he,abs_of_nonneg (div_nonneg h0 hLR.le)]
  exact div_le_div_of_nonneg_right h1 hLR.le

/-- An explicitly finite rational square grid, normalized onto the
circle, is a 4/L net. This avoids angular conventions and numerical
sampling. -/
theorem circle_grid_near (L:ℕ)(hL:4≤L)(z:ℂ)(hz:‖z‖=1):
    ∃ p:Grid L,‖z-circleGrid L p‖≤4/(L:ℝ) := by
  have hLR:(4:ℝ)≤L:=by exact_mod_cast hL
  have hLp:(0:ℝ)<L:=by linarith
  obtain ⟨i,hi⟩:=coordinate_near L (by omega) z.re
    (by rw [←hz];exact Complex.abs_re_le_norm _)
  obtain ⟨j,hj⟩:=coordinate_near L (by omega) z.im
    (by rw [←hz];exact Complex.abs_im_le_norm _)
  let p:Grid L:=(i,j)
  let w:=rawGrid L p
  have hw:‖z-w‖≤2/(L:ℝ):=by
    calc
      _ ≤ |(z-w).re|+|(z-w).im|:=Complex.norm_le_abs_re_add_abs_im _
      _ = |z.re-gridCoord L i|+|z.im-gridCoord L j|:=rfl
      _ ≤ 1/(L:ℝ)+1/(L:ℝ):=add_le_add hi hj
      _ = _ := by ring
  have hnon:‖w‖≠0:=by
    intro h
    have hzero:w=0:=norm_eq_zero.mp h
    rw [hzero,sub_zero,hz] at hw
    have hlt:2/(L:ℝ)<1:=(div_lt_iff₀ hLp).mpr (by linarith)
    linarith
  have hstar:‖w-circleGrid L p‖=|‖w‖-1|:=by
    unfold circleGrid
    rw [ite_eq_right hnon]
    change ‖w-w/(‖w‖:ℂ)‖=_
    have he:w-w/(‖w‖:ℂ)=(((‖w‖-1)/‖w‖:ℝ):ℂ)*w:=by
      push_cast
      field_simp [show (‖w‖:ℂ)≠0 by exact_mod_cast hnon]
    rw [he,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_div,abs_of_nonneg (norm_nonneg w)]
    field_simp
  have hdiff:|‖w‖-1|≤‖z-w‖:=by
    have h:=abs_norm_sub_norm_le w z
    rwa [hz,norm_sub_rev] at h
  refine ⟨p,?_⟩
  calc
    _ ≤ ‖z-w‖+‖w-circleGrid L p‖:=by
      simpa only [sub_add_sub_cancel] using norm_add_le (z-w) (w-circleGrid L p)
    _ ≤ ‖z-w‖+‖z-w‖:=by rw [hstar];linarith
    _ ≤ 2/(L:ℝ)+2/(L:ℝ):=add_le_add hw hw
    _ = _:=by ring

lemma unit_pow_lipschitz (z w:ℂ)(hz:‖z‖=1)(hw:‖w‖=1)(a:ℕ):
    ‖z^a-w^a‖≤(a:ℝ)*‖z-w‖ := by
  induction a with
  | zero => simp
  | succ a ih =>
    have he:z^(a+1)-w^(a+1)=(z^a-w^a)*z+w^a*(z-w):=by
      rw [pow_succ,pow_succ]
      ring
    rw [he]
    calc
      _ ≤ ‖(z^a-w^a)*z‖+‖w^a*(z-w)‖:=norm_add_le _ _
      _ = ‖z^a-w^a‖+‖z-w‖:=by rw [norm_mul,norm_mul,norm_pow,hz,hw,one_pow,mul_one,one_mul]
      _ ≤ _ := by push_cast;linarith

def signPoly {m:ℕ}(a:Fin m→ℕ)(σ:Signs m)(z:ℂ):ℂ :=
  ∑ i,(sign (σ i):ℂ)*z^(a i)

lemma signPoly_lipschitz {m D:ℕ}(a:Fin m→ℕ)(ha:∀i,a i≤D)
    (σ:Signs m)(z w:ℂ)(hz:‖z‖=1)(hw:‖w‖=1):
    ‖signPoly a σ z-signPoly a σ w‖≤(m:ℝ)*(D:ℝ)*‖z-w‖ := by
  unfold signPoly
  rw [←Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ i:Fin m,‖(sign (σ i):ℂ)*z^a i-(sign (σ i):ℂ)*w^a i‖:=
      norm_sum_le _ _
    _ ≤ ∑ i:Fin m,(D:ℝ)*‖z-w‖:=by
      apply Finset.sum_le_sum
      intro i hi
      rw [←mul_sub,norm_mul,Complex.norm_real,Real.norm_eq_abs,sign_abs,one_mul]
      apply (unit_pow_lipschitz z w hz hw (a i)).trans
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast ha i) (norm_nonneg _)
    _ = _:=by simp [nsmul_eq_mul,mul_assoc]

def gridTest {m:ℕ}(a:Fin m→ℕ)(L:ℕ)(j:Grid L×Bool)(i:Fin m):ℝ :=
  if j.2 then ((circleGrid L j.1)^(a i)).im else ((circleGrid L j.1)^(a i)).re

lemma gridTest_bound {m:ℕ}(a:Fin m→ℕ)(L:ℕ)(j:Grid L×Bool)(i:Fin m):
    |gridTest a L j i|≤1:=by
  unfold gridTest
  have hn:‖(circleGrid L j.1)^(a i)‖=1:=by rw [norm_pow,circleGrid_unit,one_pow]
  split_ifs
  · rw [←hn];exact Complex.abs_im_le_norm _
  · rw [←hn];exact Complex.abs_re_le_norm _

lemma signPoly_re {m:ℕ}(a:Fin m→ℕ)(σ:Signs m)(z:ℂ):
    (signPoly a σ z).re=signedSum (fun i=>(z^(a i)).re) σ := by
  unfold signPoly signedSum
  change Complex.reAddGroupHom (∑ i,(sign (σ i):ℂ)*z^(a i))=_
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro i hi
  simp [Complex.mul_re]

lemma signPoly_im {m:ℕ}(a:Fin m→ℕ)(σ:Signs m)(z:ℂ):
    (signPoly a σ z).im=signedSum (fun i=>(z^(a i)).im) σ := by
  unfold signPoly signedSum
  change Complex.imAddGroupHom (∑ i,(sign (σ i):ℂ)*z^(a i))=_
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro i hi
  simp [Complex.mul_im]

/-- Transfer a finite moment-selected sign vector on the exact circle
net to a uniform bound on the entire unit circle. -/
theorem grid_to_circle {m D:ℕ}(hm:0<m)(hD:0<D)(a:Fin m→ℕ)
    (ha:∀i,a i≤D)(σ:Signs m)(T:ℝ)(hT:1≤T)
    (hgrid:∀ j:Grid (4*m*D+4)×Bool,
      |signedSum (gridTest a (4*m*D+4) j) σ|≤T/2):
    ∀z:ℂ,‖z‖=1→‖signPoly a σ z‖≤2*T := by
  intro z hz
  let L:=4*m*D+4
  have hL:4≤L:=by unfold L;omega
  obtain ⟨p,hp⟩:=circle_grid_near L hL z hz
  have hunit:=circleGrid_unit L p
  have hreal:|(signPoly a σ (circleGrid L p)).re|≤T/2:=by
    rw [signPoly_re]
    exact hgrid (p,false)
  have him:|(signPoly a σ (circleGrid L p)).im|≤T/2:=by
    rw [signPoly_im]
    exact hgrid (p,true)
  have hg:‖signPoly a σ (circleGrid L p)‖≤T:=by
    exact (Complex.norm_le_abs_re_add_abs_im _).trans (by linarith)
  have he:‖signPoly a σ z-signPoly a σ (circleGrid L p)‖≤1:=by
    have h:=signPoly_lipschitz a ha σ z (circleGrid L p) hz hunit
    have hLR:(0:ℝ)<L:=by exact_mod_cast (show 0<L by omega)
    calc
      _ ≤ (m:ℝ)*(D:ℝ)*‖z-circleGrid L p‖:=h
      _ ≤ (m:ℝ)*(D:ℝ)*(4/(L:ℝ)):=
        mul_le_mul_of_nonneg_left hp (by positivity)
      _ ≤ 1:=by
        rw [show (m:ℝ)*(D:ℝ)*(4/(L:ℝ))=(4*(m:ℝ)*(D:ℝ))/(L:ℝ) by ring]
        apply (div_le_iff₀ hLR).mpr
        unfold L
        push_cast
        linarith
  calc
    _ ≤ ‖signPoly a σ z-signPoly a σ (circleGrid L p)‖+
      ‖signPoly a σ (circleGrid L p)‖:=by
        simpa only [sub_add_cancel] using norm_add_le
          (signPoly a σ z-signPoly a σ (circleGrid L p)) (signPoly a σ (circleGrid L p))
    _ ≤ _:=by linarith

#print axioms circle_grid_near
#print axioms grid_to_circle
end BaxterNLFT
