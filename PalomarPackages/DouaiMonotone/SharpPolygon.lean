module
public import SharpResidue
public import Mathlib.Analysis.Complex.Norm
public import Mathlib.Basic.Complex.BigOperators
public import Mathlib.Analysis.Normed.Field.Basic
@[expose] public section
namespace DouaiSharp
private theorem complex_norm_one_fix:‖(1:ℂ)‖=1:=by
  change ‖((1:ℝ):ℂ)‖=1
  rw [Complex.norm_real,Real.norm_eq_abs,abs_one]
open Finset
/-- The triangle inequalities are sufficient even when a side is zero. -/
theorem complex_two_sides {u h r:ℝ} (hu:0≤u) (hh:0≤h) (hr:0≤r)
    (h1:u≤r+h) (h2:h≤r+u) (h3:r≤u+h) :
    ∃ z w:ℂ, ‖z‖=u ∧ ‖w‖=h ∧ z+w=(r:ℂ) := by
  by_cases hz:r=0
  · have eq:u=h := by linarith
    refine ⟨(u:ℂ),-(u:ℂ),?_,?_,?_⟩ <;> simp [Complex.norm_real,Real.norm_eq_abs,eq,hz,abs_of_nonneg hh]
  have hr':0<r := lt_of_le_of_ne hr (Ne.symm hz)
  let x := (r^2+u^2-h^2)/(2*r)
  have he : x*(2*r)=r^2+u^2-h^2 := by dsimp [x]; field_simp
  have hx₁: 0≤u-x := by
    have H := mul_nonneg (show 0≤h+(r-u) by linarith) (show 0≤h-(r-u) by linarith)
    apply nonneg_of_mul_nonneg_left (b:=2*r) _ (by positivity)
    nlinarith
  have hx₂:0≤u+x := by
    have H:=mul_nonneg (show 0≤r+u-h by linarith) (show 0≤r+u+h by linarith)
    apply nonneg_of_mul_nonneg_left (b:=2*r) _ (by positivity)
    nlinarith
  let y:=Real.sqrt (u^2-x^2)
  have hy : y^2=u^2-x^2 := Real.sq_sqrt (by nlinarith [mul_nonneg hx₁ hx₂])
  let z : ℂ := ⟨x,y⟩
  let w : ℂ := ⟨r-x,-y⟩
  refine ⟨z,w,?_,?_,?_⟩
  · apply (sq_eq_sq₀ (norm_nonneg _) hu).mp
    rw [Complex.sq_norm,Complex.normSq_apply]; dsimp [z]; nlinarith
  · apply (sq_eq_sq₀ (norm_nonneg _) hh).mp
    rw [Complex.sq_norm,Complex.normSq_apply]; dsimp [w]; nlinarith
  · apply Complex.ext <;> simp [z,w]

variable {I:Type*} [DecidableEq I]
/-- Construct planar vectors with prescribed lengths and any feasible resultant
length, including the case of a zero resultant. The final resultant points
along the real axis. -/
theorem polygon_realize (A:Finset I) (b:I→ℝ) (r:ℝ)
    (hb:∀i∈A,0≤b i) (hr:0≤r) (hq:r≤∑i∈A,b i)
    (hl:∀i∈A, 2*b i-(∑j∈A,b j)≤r) :
    ∃ z:I→ℂ,(∀i∈A,‖z i‖=b i) ∧ (∑i∈A,z i)=(r:ℂ) := by
  classical
  induction A using Finset.induction_on generalizing r with
  | empty =>
    simp at hq; have he:r=0 := by linarith
    exact ⟨fun _=>0,by simp,by simp [he]⟩
  | @insert a A ha ih =>
    rw [sum_insert ha] at hq
    simp only [sum_insert ha] at hl
    let q:=∑i∈A,b i
    let u:=min q (r+b a)
    have hba:=hb a (mem_insert_self _ _)
    have hq0:0≤q := sum_nonneg (fun i hi=>hb i (mem_insert_of_mem hi))
    have hu:0≤u := le_min hq0 (by linarith)
    have hm:=hl a (mem_insert_self _ _)
    have htri₁ : u≤r+b a := min_le_right _ _
    have htri₂ : b a≤r+u := by dsimp [u]; rw [add_min]; apply le_min <;> dsimp [q] at * <;> linarith
    have htri₃ : r≤u+b a := by dsimp [u]; rw [min_add]; apply le_min <;> dsimp [q] at * <;> linarith
    have hfeas (i:I) (hi:i∈A) : 2*b i-q≤u := by
      apply le_min
      · have := single_le_sum (f:=b) (fun j hj=>hb j (mem_insert_of_mem hj)) hi
        dsimp [q];linarith
      · dsimp [q]; linarith [hl i (mem_insert_of_mem hi)]
    obtain ⟨zo,hzo,hzs⟩ := ih u (fun i hi=>hb _ (mem_insert_of_mem hi)) hu (min_le_left _ _) hfeas
    obtain ⟨z,w,hzu,hwh,hsum⟩:=complex_two_sides hu hba hr htri₁ htri₂ htri₃
    let v:ℂ := if u=0 then 1 else z/(u:ℂ)
    have hv:‖v‖=1 := by
      by_cases h0:u=0
      · simp [v,h0,complex_norm_one_fix]
      · simp [v,h0,hzu,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hu]
    have hvz : v*(u:ℂ)=z := by
      by_cases h0:u=0
      · have hz: z=0 := norm_eq_zero.mp (hzu.trans h0)
        simp [v,h0,hz]
      · simp [v,h0]
    refine ⟨fun i=>if i=a then w else v*zo i,?_,?_⟩
    · intro i hi
      by_cases he:i=a
      · simpa [he] using hwh
      · simp [he,hv,hzo i ((mem_insert.mp hi).resolve_left he)]
    · rw [sum_insert ha]
      simp only [ite_true]
      have he : (∑i∈A, if i=a then w else v*zo i)=∑i∈A,v*zo i := by
        apply sum_congr rfl; intro i hi; simp [show i≠a by rintro rfl;exact ha hi]
      rw [he,←mul_sum,hzs,hvz,add_comm,hsum]

theorem residual_vectors (A:Finset I) (b:I→ℝ) (hb:∀i∈A,0≤b i) :
    ∃ z:I→ℂ, (∀i∈A,‖z i‖=1) ∧ (∑i∈A, (b i:ℂ)*z i)=(residual A b:ℂ) := by
  classical
  obtain ⟨y,hy,hs⟩:=polygon_realize A b (residual A b) hb (residual_nonneg A b) (by
    by_cases hn:A.Nonempty
    · obtain ⟨m,hm,he⟩:=exists_mem_eq_sup' hn b
      rw [residual,dite_eq_left hn,he]
      exact max_le (sum_nonneg hb) (by linarith [single_le_sum hb hm])
    · simp [residual,not_nonempty_iff_eq_empty.mp hn]) (fun i hi=>lower_residual b hi)
  let z:=fun i=>if b i=0 then (1:ℂ) else y i/(b i:ℂ)
  refine ⟨z,?_,?_⟩
  · intro i hi; by_cases h:b i=0
    · simp [z,h,complex_norm_one_fix]
    · simp [z,h,hy i hi,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (hb i hi)]
  · rw [←hs]; apply sum_congr rfl; intro i hi; by_cases h:b i=0
    · have h':y i=0 := norm_eq_zero.mp ((hy i hi).trans h)
      simp [z,h,h']
    · simp [z,h,mul_comm (b i:ℂ)]

variable {C:Type*} [DecidableEq C]
omit [DecidableEq I] in
/-- The Gram test on a generic finite family of real coordinate vectors. -/
theorem gram_test {T:Type*} (A:Finset I) (R:Finset T) (M:I→I→ℝ) (a:I→ℝ)
    (f:T→I→ℝ) (psd:∀x:I→ℝ,(∑ i∈A, ∑ j∈A, M i j*(x i*x j)) ≤ (∑i∈A,a i*x i)^2) :
    (∑ i∈A, ∑ j∈A, M i j*(∑ r∈R,f r i*f r j)) ≤
      ∑r∈R,(∑i∈A,a i*f r i)^2 := by
  calc
    _ = ∑ r∈R,∑ i∈A,∑ j∈A,M i j*(f r i*f r j) := by
      simp_rw [mul_sum]
      conv_lhs => arg 2;ext i;rw [sum_comm]
      rw [sum_comm]
    _ ≤ _ := sum_le_sum (fun r _=>psd (f r))

/-- The geometric Hessian coupling needs only its normalized total, the
Brunn–Minkowski quadratic-form inequality and the elementary lattice edge
length constraints, not a resultant or optimized embedding hypothesis. -/
theorem variance_ge_one_sub_penalty (A:Finset I) (c:I→C) (a:I→ℝ) (M L:I→I→ℝ)
    (ha:∀i∈A,0≤a i) (hm:∀i∈A,∀j∈A,i≠j→0≤M i j)
    (mass:(∑i∈A,∑j∈A,M i j)=1)
    (psd:∀x:I→ℝ,(∑ i∈A,∑ j∈A,M i j*(x i*x j))≤(∑i∈A,a i*x i)^2)
    (lengths:∀i∈A,∀j∈A,i≠j→0<M i j→(if c i=c j then 2 else 1)≤(L i j)^2) :
    1-penalty A c a ≤ ∑i∈A,∑j∈A,if i=j then 0 else M i j*(L i j)^2 := by
  classical
  let R:=A.image c
  let F:=fun r=>A.filter (c · = r)
  have ex (r:C) := residual_vectors (F r) a (fun i hi=>ha _ (mem_filter.mp hi).1)
  choose Z normZ sumZ using ex
  let f:=fun r i=>if c i=r then (Z r i).re else 0
  let g:=fun r i=>if c i=r then (Z r i).im else 0
  let G:=fun i j=> (∑r∈R,f r i*f r j)+(∑r∈R,g r i*g r j)
  have ef (r:C) : (∑i∈A,a i*f r i)=residual (F r) a := by
    have hr:=congrArg Complex.re (sumZ r)
    simp only [Complex.re_sum,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero] at hr
    rw [←hr,sum_filter];apply sum_congr rfl;intro i hi; dsimp [f];split <;> simp
  have eg (r:C) : (∑i∈A,a i*g r i)=0 := by
    have hr:=congrArg Complex.im (sumZ r)
    simp only [Complex.im_sum,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,add_zero] at hr
    rw [←hr,sum_filter];apply sum_congr rfl;intro i hi;dsimp [g];split <;> simp
  have eG : (∑i∈A,∑j∈A,M i j*G i j)≤penalty A c a := by
    have h1:=gram_test A R M a f psd
    have h2:=gram_test A R M a g psd
    simp_rw [ef] at h1; simp_rw [eg] at h2; simp only [zero_pow (by decide : 2≠0),sum_const_zero] at h2
    dsimp [G];simp_rw [mul_add,sum_add_distrib]
    change _ ≤ ∑r∈R,(residual (F r) a)^2
    linarith
  have Gij (i j:I) (hi:i∈A) :
    G i j = if c i=c j then (Z (c i) i).re*(Z (c i) j).re+(Z (c i) i).im*(Z (c i) j).im else 0 := by
    dsimp [G];rw [sum_eq_single (c i),sum_eq_single (c i)]
    · by_cases eq:c i=c j
      · simp [f,g,eq]
      · simp [f,g,eq,Ne.symm eq] 
    · intro r hr hn; simp [g,Ne.symm hn]
    · intro h; exact False.elim (h (mem_image_of_mem c hi))
    · intro r hr hn; simp [f,Ne.symm hn]
    · intro h;exact False.elim (h (mem_image_of_mem c hi))
  have normsq (r:C) (i:I) (hi:i∈F r) : (Z r i).re^2+(Z r i).im^2=1 := by
    have h:=Complex.sq_norm (Z r i);rw [normZ r i hi,Complex.normSq_apply] at h;nlinarith
  have bound : (∑i∈A,∑j∈A,M i j*(1-G i j)) ≤ ∑i∈A,∑j∈A,if i=j then 0 else M i j*(L i j)^2 := by
    apply sum_le_sum;intro i hi;apply sum_le_sum;intro j hj
    have ei:=normsq (c i) i (mem_filter.mpr ⟨hi,rfl⟩)
    by_cases same:i=j
    · subst j; rw [Gij _ _ hi];simp only [ite_true,←sq,ei,sub_self,mul_zero,le_refl]
    · simp [same]
      have hM:=hm i hi j hj same
      by_cases zero:M i j=0
      · simp [zero]
      have he:=lengths i hi j hj same (lt_of_le_of_ne hM (Ne.symm zero))
      apply mul_le_mul_of_nonneg_left _ hM
      rw [Gij _ _ hi]
      by_cases eq:c i=c j
      · simp only [eq,ite_true] at he ⊢
        rw [←eq]
        have ej:=normsq (c i) j (mem_filter.mpr ⟨hj,eq.symm⟩)
        nlinarith [sq_nonneg ((Z (c i) i).re+(Z (c i) j).re),sq_nonneg ((Z (c i) i).im+(Z (c i) j).im)]
      · simpa [eq] using he
  simp_rw [mul_sub,mul_one,sum_sub_distrib] at bound
  rw [mass] at bound;linarith

end DouaiSharp
#print axioms DouaiSharp.residual_vectors

#print axioms DouaiSharp.variance_ge_one_sub_penalty