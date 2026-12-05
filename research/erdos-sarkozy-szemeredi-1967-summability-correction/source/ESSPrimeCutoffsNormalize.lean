module
public import ESSPrimeCutoffs

@[expose] public section
namespace ESS1967
open Finset BenkoskiErdos1974
open scoped Classical BigOperators
set_option maxHeartbeats 500000

theorem essCutoff_loglog {T m q:ℕ} (D:CutoffData T m q)
    (hT:100≤T) (j:ℕ) :
    |essL D.Y j-(essTime m q j:ℝ)-Real.log (Real.log (T:ℝ))-Real.log 21|≤7 := by
  have hTa : 2≤T := by omega
  have hy : 2≤D.Y j := hTa.trans (D.above j).le
  have hsplit:=primeWindow_mass_split (D.above j).le
  change harmMass (allPrimeSet T)+harmMass (essPrefix T D.Y j)=
    harmMass (allPrimeSet (D.Y j)) at hsplit
  have h1:=harmonic_full_lower T hTa
  have h2:=harmonic_full_lower (D.Y j) hy
  have h3:=full_prime_reciprocal_upper T hTa
  have h4:=full_prime_reciprocal_upper (D.Y j) hy
  change harmMass (allPrimeSet T)≤Real.log (Real.log (T:ℝ))+5 at h3
  change harmMass (allPrimeSet (D.Y j))≤Real.log (Real.log (D.Y j:ℝ))+5 at h4
  have hlog2 : Real.log 2<1 := by linarith only [Real.log_two_lt_d9]
  have hTR : (1:ℝ)≤T := by exact_mod_cast (show 1≤T by omega)
  have hdiv : 1/(T:ℝ)≤1 := (div_le_one (by linarith : (0:ℝ)<T)).2 hTR
  have hylog : 0<Real.log (D.Y j:ℝ) :=
    Real.log_pos (by exact_mod_cast (show 1<D.Y j by omega))
  have hEq : essL D.Y j=Real.log 21+Real.log (Real.log (D.Y j:ℝ)) := by
    unfold essL essCutoff
    rw [Nat.cast_pow,Real.log_pow]
    change Real.log ((21:ℝ)*Real.log (D.Y j:ℝ))=_
    rw [Real.log_mul (by norm_num) hylog.ne']
  have hmass:=D.mass j
  rw [hEq,abs_le]
  constructor <;> linarith only [h1,h2,h3,h4,hsplit,hmass.1,hmass.2,hlog2,hdiv]

theorem essLoglogT_nonneg {T:ℕ} (hT:100≤T) :
    0≤Real.log (Real.log (T:ℝ)) := by
  have hT4 : (4:ℝ)≤T := by exact_mod_cast (show 4≤T by omega)
  have hlog4:=Real.log_le_log (by norm_num : (0:ℝ)<4) hT4
  have h4 : Real.log 4=2*Real.log 2 := by
    rw [show (4:ℝ)=2^2 by norm_num,Real.log_pow]
    norm_num
  have h2 : (0.69:ℝ)<Real.log 2 := by linarith only [Real.log_two_gt_d9]
  exact Real.log_nonneg (by linarith only [hlog4,h4,h2])

theorem essL_lower {T m q:ℕ} (D:CutoffData T m q) (hT:100≤T) (j:ℕ) :
    (essTime m q j:ℝ)-7≤essL D.Y j := by
  have h:=(abs_le.mp (essCutoff_loglog D hT j)).1
  have h1:=essLoglogT_nonneg hT
  have h2 : 0≤Real.log 21 := Real.log_nonneg (by norm_num)
  linarith only [h,h1,h2]

theorem essL_upper {T m q:ℕ} (D:CutoffData T m q) (hT:100≤T) (j:ℕ) :
    essL D.Y j≤(essTime m q j:ℝ)+Real.log (Real.log (T:ℝ))+Real.log 21+7 := by
  have h:=(abs_le.mp (essCutoff_loglog D hT j)).2
  linarith only [h]

theorem essL_gap {T m q:ℕ} (D:CutoffData T m q) (hT:100≤T) (j:ℕ) :
    (essDelta q:ℝ)-14≤essL D.Y (j+1)-essL D.Y j := by
  have h1:=(abs_le.mp (essCutoff_loglog D hT (j+1))).1
  have h2:=(abs_le.mp (essCutoff_loglog D hT j)).2
  rw [essTime_succ,Nat.cast_add] at h1
  linarith only [h1,h2]

theorem essL_sqrt_lower {T m q:ℕ} (D:CutoffData T m q) (hT:100≤T)
    (hX:14≤essX m q) (j:ℕ) :
    ((m*q:ℕ):ℝ)/2≤Real.sqrt (essL D.Y j) := by
  have h1:=essL_lower D hT j
  have h2 : essX m q≤essTime m q j := by unfold essTime;omega
  have hXR : (14:ℝ)≤(essX m q:ℝ) := by exact_mod_cast hX
  have h2R : (essX m q:ℝ)≤(essTime m q j:ℝ) := by exact_mod_cast h2
  have hL : (essX m q:ℝ)/2≤essL D.Y j := by linarith only [h1,hXR,h2R]
  have hL0 : 0≤essL D.Y j := by linarith only [hL,hXR]
  apply (Real.le_sqrt (by positivity) hL0).2
  have hEq : (essX m q:ℝ)=((m*q:ℕ):ℝ)^2 := by simp only [essX,Nat.cast_pow]
  rw [hEq] at hL
  nlinarith only [hL,sq_nonneg ((m*q:ℕ):ℝ)]

theorem essL_epoch_envelope {T m q:ℕ} (D:CutoffData T m q) (hT:100≤T)
    (hX:14≤essX m q)
    (hroom:Real.log (Real.log (T:ℝ))+Real.log 21+7≤(essX m q:ℝ))
    {j:ℕ} (hj:j≤essSteps m) :
    (essX m q:ℝ)/2≤essL D.Y j ∧
    essL D.Y j≤(2*(2^20+1)*(essX m q:ℝ)) := by
  have h1:=essL_lower D hT j
  have h2:=essL_upper D hT j
  have hmin : essX m q≤essTime m q j := by unfold essTime;omega
  have hmax : essTime m q j≤essTime m q (essSteps m) := by
    unfold essTime
    exact Nat.add_le_add_left (Nat.mul_le_mul_right _ hj) _
  rw [essTime_end] at hmax
  have hminR : (essX m q:ℝ)≤(essTime m q j:ℝ) := by exact_mod_cast hmin
  have hmaxR : (essTime m q j:ℝ)≤(essX m q:ℝ)+(2:ℝ)^20*(essX m q:ℝ) := by
    exact_mod_cast hmax
  have hXR : (14:ℝ)≤(essX m q:ℝ) := by exact_mod_cast hX
  constructor <;> norm_num at hmaxR ⊢ <;>
    linarith only [h1,h2,hminR,hmaxR,hXR,hroom]

theorem essPrime_partition {T y:ℕ} (hy:T≤y) :
    allPrimeSet T ∪ primeWindow T y=allPrimeSet y := by
  ext p
  simp only [allPrimeSet,primeWindow,Finset.mem_union,Finset.mem_filter,Finset.mem_Icc]
  constructor
  · rintro (h|h)
    · exact ⟨⟨h.1.1,h.1.2.trans hy⟩,h.2⟩
    · exact ⟨⟨by omega,h.1.2⟩,h.2⟩
  · intro h
    by_cases hp:p≤T
    · exact Or.inl ⟨⟨h.1.1,hp⟩,h.2⟩
    · exact Or.inr ⟨⟨by omega,h.1.2⟩,h.2⟩

theorem essPrime_partition_disjoint (T y:ℕ) :
    Disjoint (allPrimeSet T) (primeWindow T y) := by
  refine Finset.disjoint_left.mpr ?_
  intro p hp hq
  exact (not_lt_of_ge (allPrimeSet_mem hp).2) (primeWindow_members hq).1

theorem essEuler_split {T y:ℕ} (hy:T≤y) :
    primeEulerProduct (allPrimeSet T)*primeEulerProduct (primeWindow T y)=
    primeEulerProduct (allPrimeSet y) := by
  unfold primeEulerProduct
  rw [←Finset.prod_union (essPrime_partition_disjoint T y),essPrime_partition hy]

theorem essEuler_nonneg (P:Finset ℕ) : 0≤primeEulerProduct P := by
  unfold primeEulerProduct
  exact Finset.prod_nonneg (fun _ _=>by positivity)

theorem essEuler_lower {T y:ℕ} (hT:100≤T) (hy:T≤y) :
    Real.log (y:ℝ)≤(4+16*Real.log (T:ℝ))*primeEulerProduct (primeWindow T y) := by
  have hy2 : 2≤y := (show 2≤T by omega).trans hy
  have hlog : Real.log (y:ℝ)≤Real.log ((y:ℝ)+1) :=
    Real.log_le_log (by exact_mod_cast (show 0<y by omega)) (by linarith)
  have hh : Real.log ((y:ℝ)+1)≤∑ n∈Icc 1 y,(n:ℝ)⁻¹ := by
    simpa only [Nat.cast_add,Nat.cast_one,harmonic_eq_sum_Icc,Rat.cast_sum,Rat.cast_inv,
      Rat.cast_natCast] using log_add_one_le_harmonic y
  have hsum:=harmonic_le_squarefree_product y
  change (∑ n∈Icc 1 y,(n:ℝ)⁻¹)≤2*primeEulerProduct (allPrimeSet y) at hsum
  have hEq:=essEuler_split hy
  have hTbound:=primeEulerProduct_upper T (show 2≤T by omega)
  have hZ0:=essEuler_nonneg (primeWindow T y)
  have hmul:=mul_le_mul_of_nonneg_right hTbound hZ0
  calc
    _≤Real.log ((y:ℝ)+1) := hlog
    _≤∑ n∈Icc 1 y,(n:ℝ)⁻¹ := hh
    _≤2*primeEulerProduct (allPrimeSet y) := hsum
    _=2*(primeEulerProduct (allPrimeSet T)*primeEulerProduct (primeWindow T y)) := by rw [hEq]
    _≤_ := by nlinarith only [hmul]

theorem essCutoff_log {T m q:ℕ} (D:CutoffData T m q) (j:ℕ) :
    Real.log (essCutoff D.Y j:ℝ)=21*Real.log (D.Y j:ℝ) := by
  unfold essCutoff
  rw [Nat.cast_pow,Real.log_pow]
  norm_num

theorem essCutoff_strict {T m q:ℕ} (D:CutoffData T m q) :
    StrictMono (essCutoff D.Y) := by
  intro i j hij
  unfold essCutoff
  exact pow_lt_pow_left₀ (D.strict hij) (Nat.zero_le _) (by norm_num)

theorem ess_normalized_good_lower {T m q:ℕ} (D:CutoffData T m q)
    (hT:100≤T) (hX:14≤essX m q) (j:ℕ)
    {P R:ℝ} (hP:0≤P)
    (hR:primeEulerProduct (essPrefix T D.Y j)*P≤R) :
    ((m*q:ℕ):ℝ)/(42*(4+16*Real.log (T:ℝ)))*P≤
    Real.sqrt (essL D.Y j)/Real.log (essCutoff D.Y j:ℝ)*R := by
  have hlogT : 0≤Real.log (T:ℝ) :=
    Real.log_nonneg (by exact_mod_cast (show 1≤T by omega))
  let K:ℝ:=4+16*Real.log (T:ℝ)
  let Z:ℝ:=primeEulerProduct (essPrefix T D.Y j)
  have hK : 0<K := by dsimp [K];linarith only [hlogT]
  have hZ:=essEuler_nonneg (essPrefix T D.Y j)
  have hZ0 : 0≤Z := hZ
  have hylog : 0<Real.log (D.Y j:ℝ) :=
    Real.log_pos (by exact_mod_cast (show 1<D.Y j from lt_of_lt_of_le (by omega : 1<T) (D.above j).le))
  have hclog:=essCutoff_log D j
  have hclog0 : 0<Real.log (essCutoff D.Y j:ℝ) := by linarith only [hclog,hylog]
  have hEuler:=essEuler_lower hT (D.above j).le
  change Real.log (D.Y j:ℝ)≤K*Z at hEuler
  have hratio : 1/(21*K)≤Z/Real.log (essCutoff D.Y j:ℝ) := by
    apply (div_le_div_iff₀ (by positivity) hclog0).2
    rw [hclog]
    nlinarith only [hEuler]
  have hroot:=essL_sqrt_lower D hT hX j
  have h1:=mul_le_mul hroot hratio (show 0≤1/(21*K) by positivity) (Real.sqrt_nonneg _)
  have h2:=mul_le_mul_of_nonneg_right h1 hP
  have h3:=mul_le_mul_of_nonneg_left hR (show 0≤Real.sqrt (essL D.Y j)/Real.log (essCutoff D.Y j:ℝ) by positivity)
  change ((m*q:ℕ):ℝ)/(42*K)*P≤_
  calc
    _=(((m*q:ℕ):ℝ)/2*(1/(21*K)))*P := by ring
    _≤(Real.sqrt (essL D.Y j)*(Z/Real.log (essCutoff D.Y j:ℝ)))*P := h2
    _=Real.sqrt (essL D.Y j)/Real.log (essCutoff D.Y j:ℝ)*(Z*P) := by ring
    _≤_ := h3

end ESS1967
