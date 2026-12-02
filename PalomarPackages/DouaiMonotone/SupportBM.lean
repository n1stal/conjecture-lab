module
public import Isoperimetric.BrunnMinkowski

@[expose] public section

open Set MeasureTheory Finset
open scoped Pointwise
namespace DouaiSharp
/-- Polyhedron specified by its support heights along the given normals. -/
def supportBody {I:Type*} {n:ℕ} (u:I→Fin n→ℝ) (h:I→ℝ) : Set (Fin n→ℝ) :=
  {z | ∀ i, ∑ k, u i k * z k ≤ h i}
theorem support_closed {I:Type*} {n:ℕ} (u:I→Fin n→ℝ) (h:I→ℝ) :
    IsClosed (supportBody u h) := by
  have he : supportBody u h = ⋂ i, {z : Fin n→ℝ | ∑ k, u i k * z k ≤ h i} := by
    ext z; simp [supportBody]
  rw [he]; apply isClosed_iInter; intro i
  exact isClosed_le (by fun_prop) continuous_const
theorem support_double {I:Type*} {n:ℕ} (u:I→Fin n→ℝ) (h y:I→ℝ) (t:ℝ) :
    supportBody u (fun i=>h i - t*y i) + supportBody u (fun i=>h i + t*y i) ⊆
      (2:ℝ) • supportBody u h := by
  rintro _ ⟨p,hp,q,hq,rfl⟩
  refine ⟨(2:ℝ)⁻¹ • (p+q), ?_, by simp [smul_smul]⟩
  intro i
  have eq : (∑k, u i k * ((2:ℝ)⁻¹ • (p+q)) k) =
        ((∑k, u i k*p k)+(∑k, u i k*q k))/2 := by
    simp only [Pi.smul_apply, smul_eq_mul, Pi.add_apply]
    rw [← sum_add_distrib, sum_div]; apply sum_congr rfl
    intro k _; ring
  rw [eq]; linarith [hp i,hq i]

/-- At the midpoint of a quasiconcave function, a vanishing directional first
coefficient forces the second directional Taylor coefficient to be nonpositive. -/
theorem quasiconcave_peano_nonpos (F:ℝ→ℝ) (Q:ℝ)
    (mid : ∃ d:ℝ, 0<d ∧ ∀t:ℝ, |t|<d → min (F (-t)) (F t) ≤ F 0)
    (expansion : ∀e:ℝ,0<e→∃d:ℝ,0<d ∧ ∀t:ℝ,|t|<d →
        |F t-F 0-t^2*Q|≤e*t^2) : Q≤0 := by
  by_contra! h
  obtain ⟨d,hd,hm⟩:=mid
  obtain ⟨g,hg,he⟩:=expansion (Q/2) (by linarith)
  let t:=min d g / 2
  have ht:0<t:=by dsimp [t]; positivity
  have htd:t<d:=by dsimp [t]; linarith [min_le_left d g,lt_min hd hg]
  have htg:t<g:=by dsimp [t]; linarith [min_le_right d g,lt_min hd hg]
  have hr:=hm t (by rwa [abs_of_pos ht])
  have hp: F 0 < F t := by
    have hh := (abs_le.mp (he t (by rwa [abs_of_pos ht]))).1
    nlinarith [mul_pos (sq_pos_of_pos ht) h]
  have hn: F 0 < F (-t) := by
    have hh := (abs_le.mp (he (-t) (by rwa [abs_neg,abs_of_pos ht]))).1
    nlinarith [mul_pos (sq_pos_of_pos ht) h]
  exact (not_lt_of_ge hr) (lt_min hn hp)

/-- The actual Lebesgue volume of compact support polyhedra is midpoint quasiconcave.
The analytic input is Ho's formal proof of Brunn–Minkowski, not a local hypothesis. -/
theorem support_midpoint_volume {I:Type*} {d:ℕ} (u:I→Fin (d+1)→ℝ) (h y:I→ℝ) (t:ℝ)
    (hC:IsCompact (supportBody u h))
    (hA:IsCompact (supportBody u (fun i=>h i - t*y i)))
    (hB:IsCompact (supportBody u (fun i=>h i + t*y i))) :
    min (volume (supportBody u (fun i=>h i-t*y i))).toReal
        (volume (supportBody u (fun i=>h i+t*y i))).toReal ≤
       (volume (supportBody u h)).toReal := by
  let A:=supportBody u (fun i=>h i-t*y i)
  let B:=supportBody u (fun i=>h i+t*y i)
  let C:=supportBody u h
  change min (volume A).toReal (volume B).toReal ≤ (volume C).toReal
  change IsCompact A at hA; change IsCompact B at hB; change IsCompact C at hC
  rcases A.eq_empty_or_nonempty with hAe|hAe
  · simp [hAe,ENNReal.toReal_nonneg]
  rcases B.eq_empty_or_nonempty with hBe|hBe
  · simp [hBe,ENNReal.toReal_nonneg]
  let e:ℝ:=((d:ℝ)+1)⁻¹
  have he:0<e:=by dsimp [e];positivity
  have bm:=brunn_minkowski hAe hA.measurableSet hBe hB.measurableSet (hA.add hB).measurableSet
  have incl:A+B⊆(2:ℝ) • C:=support_double u h y t
  have bound:=ENNReal.rpow_le_rpow (measure_mono (μ:=volume) incl) he.le
  rw [MeasureTheory.Measure.addHaar_smul_of_nonneg volume (by norm_num:0≤(2:ℝ)), Module.finrank_pi, Fintype.card_fin,
      ENNReal.ofReal_pow (by norm_num:0≤(2:ℝ)), ENNReal.ofReal_ofNat, ENNReal.mul_rpow_of_nonneg _ _ he.le] at bound
  have factor:((2:ENNReal)^(d+1))^e=2:=by
    rw [←ENNReal.rpow_natCast,←ENNReal.rpow_mul];dsimp [e];push_cast;rw [mul_inv_cancel₀ (by positivity),ENNReal.rpow_one]
  rw [factor,two_mul] at bound
  by_contra! hbad
  have hab:=lt_min_iff.mp hbad
  have hca:volume C<volume A:=(ENNReal.toReal_lt_toReal hC.measure_lt_top.ne hA.measure_lt_top.ne).mp hab.1
  have hcb:volume C<volume B:=(ENNReal.toReal_lt_toReal hC.measure_lt_top.ne hB.measure_lt_top.ne).mp hab.2
  exact (not_lt_of_ge (bm.trans bound)) (ENNReal.add_lt_add
      ((ENNReal.rpow_lt_rpow_iff he).mpr hca) ((ENNReal.rpow_lt_rpow_iff he).mpr hcb))


/-- Boundedness at the all-ones vector bounds every finite support perturbation.
This works for nonsimple polytopes as well. -/
theorem compact_support {I:Type*} [Fintype I] {d:ℕ} (u:I→Fin d→ℝ)
    (base:IsCompact (supportBody u (fun _=>1))) (h:I→ℝ) :
    IsCompact (supportBody u h) := by
  classical
  let R:=1+∑i,|h i|
  have hR:0<R:=by dsimp [R]; linarith [sum_nonneg (s:=univ) (fun (i:I) _=>abs_nonneg (h i))]
  have big:IsCompact (R • supportBody u (fun _=>1)):=base.image (continuous_const_smul R)
  apply big.of_isClosed_subset (support_closed u h)
  intro x hx
  refine ⟨R⁻¹ • x,?_,by simp [smul_smul,hR.ne']⟩
  intro i
  have hl:h i ≤ R:=by
    have hh: |h i| ≤∑j,|h j|:=single_le_sum (f:=fun j=>|h j|) (fun j _=>abs_nonneg _) (mem_univ i)
    dsimp [R];linarith [le_abs_self (h i)]
  have he:(∑k,u i k*(R⁻¹ • x) k) = R⁻¹ * (∑k,u i k*x k):=by
    rw [mul_sum];apply sum_congr rfl;intro k _;simp [Pi.smul_apply]; ring
  rw [he,←div_eq_inv_mul,(div_le_iff₀ hR)];simpa using (hx i).trans hl

/-- Sign of the normalized second coefficient along any fixed direction having
zero first derivative of the actual support volume. -/
theorem support_second_variation {I:Type*} [Fintype I] {d:ℕ}
    (u:I→Fin (d+1)→ℝ) (base:IsCompact (supportBody u (fun _=>1)))
    (y:I→ℝ) (Q:ℝ)
    (expansion : ∀e:ℝ,0<e→∃g:ℝ,0<g ∧ ∀t:ℝ,|t|<g →
      |(volume (supportBody u (fun i=>1+t*y i))).toReal -
       (volume (supportBody u (fun _=>1))).toReal - t^2*Q| ≤ e*t^2) : Q≤0 := by
  let F:=fun t:ℝ=>(volume (supportBody u (fun i=>1+t*y i))).toReal
  apply quasiconcave_peano_nonpos F Q
  · refine ⟨1,by norm_num,fun t _=>?_⟩
    simpa [F,sub_eq_add_neg] using support_midpoint_volume u (fun _=>1) y t
      base (compact_support u base _) (compact_support u base _)
  · simpa only [F,zero_mul,add_zero] using expansion

/-- The normalized support Hessian satisfies the complete quadratic inequality
used by the sharp lattice theorem. Inputs specify its symmetric coefficients,
row sums, and their precise second-order Taylor interpretation; no
Brunn–Minkowski, Hessian-sign or matrix-inertia hypothesis is supplied. -/
theorem support_hessian_quadratic {I:Type*} [Fintype I] {d:ℕ}
    (u:I→Fin (d+1)→ℝ) (base:IsCompact (supportBody u (fun _=>1)))
    (a:I→ℝ) (M:I→I→ℝ) (mass:∑i,a i=1)
    (symm:∀i j,M i j=M j i) (row:∀i,∑j,M i j=a i)
    (c:ℝ) (hc:0<c)
    (expansion : ∀y:I→ℝ,(∑i,a i*y i)=0 → ∀e:ℝ,0<e→∃g:ℝ,0<g ∧ ∀t:ℝ,|t|<g →
      |(volume (supportBody u (fun i=>1+t*y i))).toReal -
       (volume (supportBody u (fun _=>1))).toReal - t^2*(c*(∑i,∑j,M i j*(y i*y j)))| ≤ e*t^2)
    (x:I→ℝ) : ∑i,∑j,M i j*(x i*x j) ≤ (∑i,a i*x i)^2 := by
  let m:=∑i,a i*x i
  let y:=fun i=>x i-m
  have bal:(∑i,a i*y i)=0:=by
    simp only [y,mul_sub,sum_sub_distrib,←sum_mul,mass,one_mul,m,sub_self]
  have sign:=support_second_variation u base y _ (expansion y bal)
  have nonpos:(∑i,∑j,M i j*(y i*y j))≤0:=by by_contra! h; exact (not_lt_of_ge sign) (mul_pos hc h)
  have col:∀j,∑i,M i j=a j:=by intro j;simpa only [fun i=>symm i j] using row j
  have v1:(∑i,∑j,M i j*x i*m)=m*m:=by
    simp only [←sum_mul,row,m]
  have v2:(∑i,∑j,M i j*x j*m)=m*m:=by
    rw [sum_comm];simp only [←sum_mul,col,m]
  have v3:(∑i,∑j,M i j*m*m)=m*m:=by
    simp only [←sum_mul,row,mass,one_mul]
  have he: ∀i j,M i j*(y i*y j)= M i j*(x i*x j)-M i j*x i*m-M i j*x j*m+M i j*m*m:=by
    intro i j;dsimp [y];ring
  simp only [he,sum_add_distrib,sum_sub_distrib,v1,v2,v3] at nonpos
  change _≤m^2
  linarith [sq m]
end DouaiSharp
#print axioms DouaiSharp.support_hessian_quadratic
#print axioms DouaiSharp.support_second_variation
