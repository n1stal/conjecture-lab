module
public import UniCesaroKernelIdentity

@[expose] public section
noncomputable section
namespace Erdos1991Cesaro.Uniform
open Finset Polynomial Set Real
open scoped BigOperators Classical Polynomial

def cosMultiplicity {n : ℕ} (k : Fin n) : ℝ :=
  if k.val=0 then 1 else 2

theorem dctWeight_eq {n:ℕ} (k:Fin n) :
    dctWeight k=cosMultiplicity k/(n:ℝ) := by
  by_cases h:k.val=0 <;> simp [dctWeight,cosMultiplicity,h]

theorem symm_int_sum_even {n:ℕ} (hn:0<n) (F:ℤ→ℝ)
    (heven:∀ k,F (-k)=F k) :
    ∑ k∈Finset.Ioo (-(n:ℤ)) (n:ℤ),F k =
      ∑ k:Fin n,cosMultiplicity k*F (k.val:ℤ) := by
  let P := Finset.Ico (0:ℤ) (n:ℤ)
  let Q := Finset.Ioo (-(n:ℤ)) (0:ℤ)
  let e : ℤ ↪ ℤ := ⟨Neg.neg,neg_injective⟩
  have hu : Finset.Ioo (-(n:ℤ)) (n:ℤ)=P∪Q := by
    ext i
    simp [P,Q]
    omega
  have hd : Disjoint P Q := by
    apply Finset.disjoint_left.mpr
    intro i hi hj
    simp only [P,Q,Finset.mem_Ico,Finset.mem_Ioo] at hi hj
    omega
  have hmap : Q.map e=P.erase 0 := by
    ext i
    constructor
    · intro hi
      obtain ⟨j,hj,hji⟩:=Finset.mem_map.mp hi
      change -j=i at hji
      simp only [P,Q,Finset.mem_erase,Finset.mem_Ico,Finset.mem_Ioo] at hj ⊢
      omega
    · intro hi
      apply Finset.mem_map.mpr
      refine ⟨-i,?_,by simp [e]⟩
      simp only [P,Q,Finset.mem_erase,Finset.mem_Ico,Finset.mem_Ioo] at hi ⊢
      omega
  have hsQ : ∑ k∈Q,F k=∑ k∈P.erase 0,F k := by
    rw [←hmap,Finset.sum_map]
    apply Finset.sum_congr rfl
    intro i _
    exact (heven i).symm
  rw [hu,Finset.sum_union hd,hsQ]
  have h0 : (0:ℤ)∈P := by simp [P,hn]
  have he : ∑ k∈P,F k + ∑ k∈P.erase 0,F k =
      ∑k∈P,(if k=0 then 1 else 2:ℝ)*F k := by
    have hf : ∑k∈P.erase 0,F k = ∑k∈P,if k=0 then 0 else F k := by
      calc
        _=∑k∈P.filter (fun k=>k≠0),F k := by
          congr 1
          ext i
          simp [and_comm]
        _=_ := by
          rw [Finset.sum_filter]
          apply Finset.sum_congr rfl
          intro k _
          by_cases hk:k=0 <;> simp [hk]
    rw [hf,←Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro k _
    by_cases hk:k=0 <;> simp [hk] <;> ring
  rw [he]
  unfold P
  rw [sum_int_Ico_fin]
  apply Finset.sum_congr rfl
  intro k _
  simp [cosMultiplicity]

theorem circlePhase_re (x:ℝ) : (circlePhase x).re=Real.cos x := by
  unfold circlePhase
  rw [mul_comm]
  exact Complex.exp_ofReal_mul_I_re x

theorem bumpHat_as_real {a:ℝ} (w:SmoothBump a) (u:ℝ) :
    bumpHat w u=((bumpHat w u).re:ℂ) := by
  apply Complex.ext
  · simp
  · simp [bumpHat_im_zero]

theorem phase_div_hat_re {a:ℝ} (w:SmoothBump a) (u v:ℝ) :
    (circlePhase u/bumpHat w v).re=Real.cos u/(bumpHat w v).re := by
  rw [bumpHat_as_real,div_eq_mul_inv,←Complex.ofReal_inv,Complex.mul_re,
    Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero,circlePhase_re]
  simp [div_eq_mul_inv]

theorem localKernel_re {a:ℝ} (w:SmoothBump a)
    {n:ℕ}(hn:0<n)(θ φ:ℝ) :
    (localKernel w n θ φ).re =
      ∑j:Fin n,w.w ((n:ℝ)*(φ-chebAngle j)/Real.pi)*
       ∑ k:Fin n,cosMultiplicity k*
        (Real.cos ((k.val:ℝ)*(θ-chebAngle j))/hatReal w k) := by
  unfold localKernel
  simp only [Complex.re_sum,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,
    phase_div_hat_re]
  apply Finset.sum_congr rfl
  intro j _
  apply congrArg (fun r:ℝ => w.w ((n:ℝ)*(φ-chebAngle j)/Real.pi)*r)
  have heven : ∀ k:ℤ,
      Real.cos ((-(k:ℝ))*(θ-chebAngle j))/(bumpHat w (-(k:ℝ)/(n:ℝ))).re =
      Real.cos ((k:ℝ)*(θ-chebAngle j))/(bumpHat w ((k:ℝ)/(n:ℝ))).re := by
    intro k
    rw [neg_mul,Real.cos_neg,neg_div,bumpHat_even]
  rw [symm_int_sum_even hn (fun k:ℤ=>Real.cos ((k:ℝ)*(θ-chebAngle j))/
      (bumpHat w ((k:ℝ)/(n:ℝ))).re)]
  · simp [hatReal]
  · intro k
    push_cast
    exact heven k

def cosKernel {a:ℝ}(w:SmoothBump a)(n:ℕ)(θ φ:ℝ):ℝ :=
  ∑ j:Fin n,w.w ((n:ℝ)*(φ-chebAngle j)/Real.pi)*
    ∑ k:Fin n,cosMultiplicity k*
      (Real.cos ((k.val:ℝ)*θ)*dctEntry j k/hatReal w k)

/-- Reflection is in target, so no reflection of the actual pool is needed. -/
theorem localKernel_reflect {a:ℝ}(w:SmoothBump a)
    {n:ℕ}(hn:0<n)(θ φ:ℝ) :
    (localKernel w n θ φ + localKernel w n (-θ) φ).re =
      2*cosKernel w n θ φ := by
  rw [Complex.add_re,localKernel_re w hn,localKernel_re w hn]
  unfold cosKernel
  rw [←Finset.sum_add_distrib,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [←mul_add,←Finset.sum_add_distrib]
  have he : (∑ k:Fin n,(cosMultiplicity k*
          (Real.cos ((k.val:ℝ)*(θ-chebAngle j))/hatReal w k)+
        cosMultiplicity k*(Real.cos ((k.val:ℝ)*(-θ-chebAngle j))/hatReal w k)))
      = 2*∑ k:Fin n,cosMultiplicity k*
        (Real.cos ((k.val:ℝ)*θ)*dctEntry j k/hatReal w k) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    unfold dctEntry
    rw [mul_sub,mul_sub,mul_neg,Real.cos_sub,Real.cos_sub,Real.cos_neg,Real.sin_neg]
    ring
  rw [he]
  ring

/-- Exact evaluated ideal discrete DCT operator in the common pool. -/
theorem idealEval_cosKernel {a:ℝ} (w:SmoothBump a)
    {n M:ℕ}(hn:0<n)(hM:0<M)(f:Fin M→ℝ)(θ:ℝ) :
    idealEval w (bumpQ w n M) f θ =
      (1/(M:ℝ))*∑ b:Fin M,f b*cosKernel w n θ (chebAngle b) := by
  have hnR : (n:ℝ)≠0 := by exact_mod_cast hn.ne'
  have hMR : (M:ℝ)≠0 := by exact_mod_cast hM.ne'
  simp only [idealEval,idealCoeff,dctCoeff,momentData,dctWeight_eq]
  -- The three finite indices are simply reordered.
  let F : Fin n→Fin n→Fin M→ℝ := fun k j b=>
    (1/(M:ℝ))*(f b*w.w ((n:ℝ)*(chebAngle b-chebAngle j)/Real.pi)*
      (cosMultiplicity k*(Real.cos ((k.val:ℝ)*θ)*dctEntry j k/hatReal w k)))
  have hl : (∑ k:Fin n,(cosMultiplicity k/(n:ℝ)*
        ∑j:Fin n,dctEntry j k*(∑b:Fin M,bumpQ w n M j b*f b))/
          hatReal w k*Real.cos ((k.val:ℝ)*θ)) =
      ∑ k:Fin n,∑ j:Fin n,∑ b:Fin M,F k j b := by
    simp_rw [Finset.mul_sum,Finset.sum_div,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro k _
    apply Finset.sum_congr rfl
    intro j _
    apply Finset.sum_congr rfl
    intro b _
    unfold F bumpQ
    by_cases hh:hatReal w k=0
    · simp [hh]
    · field_simp [hnR,hMR,hh] <;> ring
  have hswap : (∑ k:Fin n,∑j:Fin n,∑b:Fin M,F k j b)=
      ∑ b:Fin M,∑ j:Fin n,∑k:Fin n,F k j b := by
    calc
      _=∑j:Fin n,∑k:Fin n,∑b:Fin M,F k j b := Finset.sum_comm
      _=∑j:Fin n,∑b:Fin M,∑k:Fin n,F k j b := by
        apply Finset.sum_congr rfl
        intro j _
        exact Finset.sum_comm
      _=_ := Finset.sum_comm
  change (∑ k:Fin n,(cosMultiplicity k/(n:ℝ)*
        ∑j:Fin n,dctEntry j k*(∑b:Fin M,bumpQ w n M j b*f b))/
          hatReal w k*Real.cos ((k.val:ℝ)*θ))=_
  rw [hl,hswap]
  unfold cosKernel
  simp_rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro b _
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro k _
  unfold F
  ring

theorem idealEval_localKernel {a:ℝ}(w:SmoothBump a)
    {n M:ℕ}(hn:0<n)(hM:0<M)(f:Fin M→ℝ)(θ:ℝ) :
    idealEval w (bumpQ w n M) f θ =
     (1/(2*(M:ℝ)))*∑ b:Fin M,f b*
       (localKernel w n θ (chebAngle b)+localKernel w n (-θ) (chebAngle b)).re := by
  rw [idealEval_cosKernel w hn hM]
  simp_rw [localKernel_reflect w hn]
  have he : (∑b:Fin M,f b*(2*cosKernel w n θ (chebAngle b)))=
      2*∑b:Fin M,f b*cosKernel w n θ (chebAngle b) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro b _
    ring
  rw [he]
  have hm : (M:ℝ)≠0 := by exact_mod_cast hM.ne'
  field_simp [hm] <;> ring

#print axioms idealEval_localKernel
end Erdos1991Cesaro.Uniform
