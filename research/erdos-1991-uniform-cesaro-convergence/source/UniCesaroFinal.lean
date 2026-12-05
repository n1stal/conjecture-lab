module
public import UniCesaroBlock
public import CesaroChebGlobal
public import Mathlib.Data.Nat.Log

@[expose] public section
noncomputable section
namespace Erdos1991Cesaro.Uniform
open Finset Set Polynomial Real Filter
open scoped BigOperators Classical Topology Polynomial

theorem chebNode_interior {n:ℕ}(i:Fin n) : |node (chebRow n) i|<1 := by
  rw [chebRow_node]
  have h1 := Real.cos_lt_cos_of_nonneg_of_le_pi (show 0≤(0:ℝ) by norm_num)
    (chebAngle_lt_pi i).le (chebAngle_pos i)
  have h2 := Real.cos_lt_cos_of_nonneg_of_le_pi (chebAngle_pos i).le le_rfl (chebAngle_lt_pi i)
  rw [Real.cos_zero] at h1
  rw [Real.cos_pi] at h2
  exact abs_lt.mpr ⟨h2,h1⟩

theorem all_actual_blocks :
    ∃ K:ℝ,0<K ∧ ∀ N:ℕ,0<N→∃ X:blockRows N,
      (∀i:Fin N,∀j:Fin (N+i.val),|node (X i) j|<1) ∧
      ∀ T:ℕ,T≤N→∀ f:C(Domain,ℝ),∀ x:Domain,
      |blockPrefix X T f x|≤K*(N:ℝ)*‖f‖ := by
  obtain ⟨K,hK,N₀,hbig⟩:=exists_actual_blocks
  let K₀:ℝ:=max K (100*(2*(N₀:ℝ)+1))
  refine ⟨K₀,(lt_of_lt_of_le hK (le_max_left _ _)),?_⟩
  intro N hN
  by_cases h:N₀≤N
  · obtain ⟨X,hX,hbound⟩:=hbig N h
    exact ⟨X,hX,fun T hT f x=>(hbound T hT f x).trans
       (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)) (norm_nonneg f))⟩
  let X:blockRows N:=fun i=>chebRow (N+i.val)
  refine ⟨X,fun i j=>chebNode_interior j,?_⟩
  intro T hT f x
  unfold blockPrefix
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _≤∑i∈(Finset.univ:Finset (Fin N)).filter (fun i=>i.val<T),
      K₀*‖f‖ := by
      apply Finset.sum_le_sum
      intro i _
      have hi:N+i.val≤2*N₀ := by omega
      have hsq:(N+i.val).sqrt≤2*N₀ := (Nat.sqrt_le_self _).trans hi
      have he : leb (chebRow (N+i.val)) x≤K₀ := by
        have hh : ((N+i.val).sqrt:ℝ)≤2*(N₀:ℝ) := by exact_mod_cast hsq
        have hsmall : 100*(((N+i.val).sqrt:ℝ)+1)≤100*(2*(N₀:ℝ)+1) := by linarith
        exact (cheb_leb_bound _ _).trans (hsmall.trans (le_max_right _ _))
      exact (interpEval_norm_le _ _ _).trans (by
        rw [mul_comm K₀]
        exact mul_le_mul_of_nonneg_left he (norm_nonneg _))
    _≤_ := by
      simp only [Finset.sum_const,nsmul_eq_mul]
      have hcard : (((Finset.univ:Finset (Fin N)).filter (fun i=>i.val<T)).card:ℝ)≤N := by
        exact_mod_cast block_prefix_card_le hT
      have hh := mul_le_mul_of_nonneg_right hcard (show 0≤K₀*‖f‖ by positivity)
      convert hh using 1 <;> ring

/-- The actual row in a specified containing dyadic block. -/
def dyadicAtBlock (B:∀r:ℕ,blockRows (2^r)) (r n:ℕ)
    (hlo:2^r≤n) (hhi:n<2*(2^r)) : Row n :=
  let i : Fin (2^r) := ⟨n-2^r,by omega⟩
  cast (congrArg Row (show 2^r+i.val=n by dsimp [i]; omega)) (B r i)

/-- Canonical actual row at its unique dyadic block. -/
def dyadicArray (B:∀r:ℕ,blockRows (2^r)) (n:ℕ) : Row n :=
  if hn:0<n then
    let r:=Nat.log 2 n
    let N:=2^r
    let hlo : N≤n := Nat.pow_log_le_self 2 hn.ne'
    let hhi : n<2*N := by
      have h:=Nat.lt_pow_succ_log_self (b:=2) (by norm_num) n
      simpa [r,N,pow_succ,mul_comm] using h
    dyadicAtBlock B r n hlo hhi
  else chebRow n

theorem dyadicArray_block (B:∀r:ℕ,blockRows (2^r)) (r:ℕ)(i:Fin (2^r)) :
    dyadicArray B (2^r+i.val)=B r i := by
  have hp:0<2^r := pow_pos (by norm_num) _
  have hlog : Nat.log 2 (2^r+i.val)=r := by
    apply Nat.log_eq_of_pow_le_of_lt_pow
    · omega
    · rw [pow_succ]
      omega
  have hF (r' : ℕ) (hr : r'=r) (hlo : 2^r'≤2^r+i.val)
      (hhi : 2^r+i.val<2*(2^r')) : dyadicAtBlock B r' (2^r+i.val) hlo hhi=B r i := by
    subst r'
    let j : Fin (2^r) := ⟨2^r+i.val-2^r,by omega⟩
    have hj : j=i := by
      apply Fin.ext
      change 2^r+i.val-2^r=i.val
      omega
    have hb : HEq (B r j) (B r i) := by rw [hj]
    unfold dyadicAtBlock
    apply eq_of_heq
    exact (cast_heq _ (B r j)).trans hb
  unfold dyadicArray
  rw [dite_eq_left (show 0<2^r+i.val by omega)]
  exact hF _ hlog _ _

theorem dyadicArray_interior (B:∀r:ℕ,blockRows (2^r))
    (hB:∀r i j,|node (B r i) j|<1) (n:ℕ)(j:Fin n) :
    |node (dyadicArray B n) j|<1 := by
  have hn:0<n:=Nat.zero_lt_of_lt j.isLt
  let r:=Nat.log 2 n
  have hlo:2^r≤n:=Nat.pow_log_le_self 2 hn.ne'
  have hhi:n<2^r*2:=by
    simpa [r,pow_succ] using Nat.lt_pow_succ_log_self (b:=2) (by norm_num) n
  let i:Fin (2^r):=⟨n-2^r,by omega⟩
  have he : 2^r+i.val=n := by dsimp[i];omega
  have h : ∀j:Fin (2^r+i.val),|node (dyadicArray B (2^r+i.val)) j|<1 := by
    rw [dyadicArray_block]
    exact hB r i
  rw [he] at h
  exact h j

def prefixSum (X:(n:ℕ)→Row n)(T:ℕ)(f:Domain→ℝ)(x:Domain):ℝ :=
  ∑ n∈Finset.Icc 1 T,interpEval (X n) f x

def arrayMean (X:(n:ℕ)→Row n)(T:ℕ)(f:Domain→ℝ)(x:Domain):ℝ :=
  prefixSum X T f x/(T:ℝ)

theorem dyadic_block_eq (B:∀r:ℕ,blockRows (2^r))(r T:ℕ)
    (hTp:0<T)(hT:T≤2^r)(f:Domain→ℝ)(x:Domain) :
    ∑ n∈Finset.Icc (2^r) (2^r+T-1),interpEval (dyadicArray B n) f x =
      blockPrefix (B r) T f x := by
  rw [←block_index_sum hTp hT]
  unfold blockPrefix
  apply Finset.sum_congr rfl
  intro i _
  rw [dyadicArray_block]

theorem prefix_split (X:(n:ℕ)→Row n){N T:ℕ}(hN:0<N)(hT:N-1≤T)
    (f:Domain→ℝ)(x:Domain) :
    prefixSum X T f x=prefixSum X (N-1) f x+
      ∑n∈Finset.Icc N T,interpEval (X n) f x := by
  unfold prefixSum
  have he : Finset.Icc 1 T=Finset.Icc 1 (N-1) ∪ Finset.Icc N T := by
    ext n; simp only [Finset.mem_Icc,Finset.mem_union];omega
  have hd : Disjoint (Finset.Icc 1 (N-1)) (Finset.Icc N T) := by
    apply Finset.disjoint_left.mpr
    intro n h1 h2
    simp only [Finset.mem_Icc] at h1 h2
    omega
  rw [he,Finset.sum_union hd]

theorem dyadic_full_bound (B:∀r:ℕ,blockRows (2^r))(K:ℝ)(hK:0<K)
    (hB:∀r T,T≤2^r→∀ f:C(Domain,ℝ),∀ x:Domain,
       |blockPrefix (B r) T f x|≤K*(2^r:ℕ)*‖f‖)
    (f:C(Domain,ℝ))(x:Domain)(r:ℕ) :
    |prefixSum (dyadicArray B) (2^r-1) f x|≤K*((2^r-1:ℕ):ℝ)*‖f‖ := by
  induction r with
  | zero => simp [prefixSum]
  | succ r ih =>
    have hp:0<(2^r:ℕ):=pow_pos (by norm_num) _
    have hEq : (2^(r+1):ℕ)-1=2^r+2^r-1 := by rw [pow_succ];omega
    rw [hEq,prefix_split _ hp (by omega)]
    rw [dyadic_block_eq B r (2^r) hp le_rfl f x]
    have h:=hB r (2^r) le_rfl f x
    have hcast : ((2^r+2^r-1:ℕ):ℝ)=((2^r-1:ℕ):ℝ)+(2^r:ℕ) := by
      have he : 2^r+2^r-1=(2^r-1)+2^r := by omega
      rw [he,Nat.cast_add]
    rw [hcast]
    exact (abs_add_le _ _).trans (by nlinarith only [ih,h])

theorem dyadic_prefix_bound (B:∀r:ℕ,blockRows (2^r))(K:ℝ)(hK:0<K)
    (hB:∀r T,T≤2^r→∀ f:C(Domain,ℝ),∀ x:Domain,
       |blockPrefix (B r) T f x|≤K*(2^r:ℕ)*‖f‖)
    (T:ℕ)(f:C(Domain,ℝ))(x:Domain) :
    |prefixSum (dyadicArray B) T f x|≤(2*K)*(T:ℝ)*‖f‖ := by
  by_cases ht:T=0
  · simp [ht,prefixSum]
  let r:=Nat.log 2 T
  let N:=2^r
  have hN:0<N:=pow_pos (by norm_num) _
  have hlo:N≤T:=Nat.pow_log_le_self 2 ht
  have hhi:T<2*N:=by
    simpa [N,r,pow_succ,mul_comm] using Nat.lt_pow_succ_log_self (b:=2) (by norm_num) T
  let s:=T-N+1
  have hs:0<s:=by dsimp[s];omega
  have hsN:s≤N:=by dsimp[s];omega
  have he:N+s-1=T:=by dsimp[s];omega
  rw [prefix_split _ hN (by omega)]
  have hblock : ∑n∈Finset.Icc N T,interpEval (dyadicArray B n) f x =
      blockPrefix (B r) s f x := by
    rw [←he]
    exact dyadic_block_eq B r s hs hsN f x
  rw [hblock]
  have hfull:=dyadic_full_bound B K hK hB f x r
  have hpart:=hB r s hsN f x
  refine (abs_add_le _ _).trans ?_
  have hNcast : (N:ℝ)≤(T:ℝ):=by exact_mod_cast hlo
  have hNsub : ((N-1:ℕ):ℝ)≤(T:ℝ):=by exact_mod_cast (show N-1≤T by omega)
  have hsum := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (add_le_add hNsub hNcast) hK.le) (norm_nonneg f)
  dsimp [N] at hNcast hNsub hsum
  nlinarith only [hfull,hpart,hsum]

theorem exists_uniformly_bounded_array :
    ∃ X:(n:ℕ)→Row n,∃ K:ℝ,0<K ∧
      (∀n (j:Fin n),|node (X n) j|<1) ∧
      ∀ T:ℕ,∀ f:C(Domain,ℝ),∀ x:Domain,
        |prefixSum X T f x|≤K*(T:ℝ)*‖f‖ := by
  obtain ⟨K,hK,h⟩:=all_actual_blocks
  have hchoose : ∀r:ℕ,∃ B:blockRows (2^r),
      (∀i j,|node (B i) j|<1) ∧
      ∀ T:ℕ,T≤2^r→∀ f:C(Domain,ℝ),∀ x:Domain,
        |blockPrefix B T f x|≤K*(2^r:ℕ)*‖f‖ :=
    fun r=>h (2^r) (pow_pos (by norm_num) _)
  choose B hB using hchoose
  refine ⟨dyadicArray B,2*K,by positivity,?_,?_⟩
  · exact dyadicArray_interior B (fun r=>(hB r).1)
  · exact fun T f x=>dyadic_prefix_bound B K hK (fun r=>(hB r).2) T f x

theorem arrayMean_sub (X:(n:ℕ)→Row n)(T:ℕ)(f g:C(Domain,ℝ))(x:Domain) :
    arrayMean X T (fun y=>f y-g y) x = arrayMean X T f x-arrayMean X T g x := by
  unfold arrayMean prefixSum
  simp_rw [interpEval_sub,Finset.sum_sub_distrib,sub_div]

theorem arrayMean_bound {X:(n:ℕ)→Row n}{K:ℝ}
    (hK:∀T:ℕ,∀f:C(Domain,ℝ),∀x:Domain,
      |prefixSum X T f x|≤K*(T:ℝ)*‖f‖)
    {T:ℕ}(hT:0<T)(f:C(Domain,ℝ))(x:Domain) :
    |arrayMean X T f x|≤K*‖f‖ := by
  have hTR:0<(T:ℝ):=by positivity
  unfold arrayMean
  rw [abs_div,abs_of_pos hTR]
  apply (div_le_iff₀ hTR).2
  convert hK T f x using 1 <;> ring

theorem polynomial_mean_error {X:(n:ℕ)→Row n}{K:ℝ}
    (hK:0<K)(hBound:∀T:ℕ,∀ f:C(Domain,ℝ),∀ x:Domain,
    |prefixSum X T f x|≤K*(T:ℝ)*‖f‖)
    (p:ℝ[X]){T:ℕ}(hT:0<T)(hd:p.natDegree≤T)(x:Domain) :
    |arrayMean X T (polyFn p) x-polyFn p x|≤
      (K+1)*(p.natDegree:ℝ)*‖polyFn p‖/(T:ℝ) := by
  let d:=p.natDegree
  have hTR:0<(T:ℝ):=by positivity
  have hs:=prefix_split X (N:=d+1) (T:=T) (by omega) (by simpa [d] using hd) (polyFn p) x
  have hh : (∑n∈Finset.Icc (d+1) T,interpEval (X n) (polyFn p) x)=
      ((T-d:ℕ):ℝ)*polyFn p x := by
    calc
      _=∑n∈Finset.Icc (d+1) T,polyFn p x := by
        apply Finset.sum_congr rfl
        intro n hn
        exact interpEval_exact (X n) p (by have := (Finset.mem_Icc.mp hn).1;omega) x
      _=_ := by simp [Nat.card_Icc]
  have hpre : prefixSum X T (polyFn p) x=
      prefixSum X d (polyFn p) x+((T-d:ℕ):ℝ)*polyFn p x := by
    simpa [hh] using hs
  have hdiff : arrayMean X T (polyFn p) x-polyFn p x =
      (prefixSum X d (polyFn p) x-(d:ℝ)*polyFn p x)/(T:ℝ) := by
    unfold arrayMean
    rw [hpre,Nat.cast_sub hd]
    field_simp [hTR.ne']
    ring
  rw [hdiff,abs_div,abs_of_pos hTR]
  apply div_le_div_of_nonneg_right _ hTR.le
  have h1:=hBound d (polyFn p) x
  have h2 : |polyFn p x|≤‖polyFn p‖ := by
    simpa [Real.norm_eq_abs] using ContinuousMap.norm_coe_le_norm (polyFn p) x
  have hh := mul_le_mul_of_nonneg_left h2 (show 0≤(d:ℝ) by positivity)
  have h:=abs_add_le (prefixSum X d (polyFn p) x) (-((d:ℝ)*polyFn p x))
  rw [←sub_eq_add_neg,abs_neg,abs_mul,abs_of_nonneg (by positivity:(0:ℝ)≤d)] at h
  nlinarith only [h,h1,hh]

/-- Literal strongest negative answer to the 1991 varying-row arithmetic
means question: one actual array, all continuous real functions, uniform
convergence across the entire interval. -/
theorem erdos1991_uniform_cesaro :
    ∃ X:(n:ℕ)→Row n,
      (∀n (j:Fin n),|node (X n) j|<1) ∧
      ∀ f:C(Domain,ℝ),∀ ε:ℝ,0<ε→∃ T₀:ℕ,∀ T≥T₀,∀ x:Domain,
        |arrayMean X T f x-f x|<ε := by
  obtain ⟨X,K,hK,hX,hBound⟩:=exists_uniformly_bounded_array
  refine ⟨X,hX,?_⟩
  intro f ε hε
  let η:=ε/(4*(K+1))
  have hη:0<η := by dsimp[η];positivity
  obtain ⟨p,hp⟩:=exists_poly_near f η hη
  let B:ℝ:=(K+1)*(p.natDegree:ℝ)*‖polyFn p‖
  obtain ⟨T₁,hT₁⟩:=exists_nat_gt (2*B/ε)
  refine ⟨max 1 (max T₁ p.natDegree),?_⟩
  intro T hT x
  have hTp:0<T := by omega
  have hTd:p.natDegree≤T := by omega
  have ht : (2*B/ε)<(T:ℝ) := hT₁.trans_le (by exact_mod_cast (show T₁≤T by omega))
  have hpoly:=polynomial_mean_error hK hBound p hTp hTd x
  have hpoly' : |arrayMean X T (polyFn p) x-polyFn p x|< ε/2 := by
    refine hpoly.trans_lt ?_
    change B/(T:ℝ)<ε/2
    apply (div_lt_iff₀ (by positivity:(0:ℝ)<T)).2
    have hh := (div_lt_iff₀ hε).mp ht
    nlinarith only [hh]
  have hdiff:=arrayMean_bound hBound hTp (f-polyFn p) x
  change |arrayMean X T (fun y=>f y-polyFn p y) x|≤K*‖f-polyFn p‖ at hdiff
  rw [arrayMean_sub] at hdiff
  have hx : |polyFn p x-f x|≤‖f-polyFn p‖ := by
    rw [abs_sub_comm]
    simpa [ContinuousMap.sub_apply,Real.norm_eq_abs] using
      ContinuousMap.norm_coe_le_norm (f-polyFn p) x
  have hsum : |arrayMean X T f x-f x|≤
      |arrayMean X T f x-arrayMean X T (polyFn p) x|+
      |arrayMean X T (polyFn p) x-polyFn p x|+|polyFn p x-f x| := by
    have he:arrayMean X T f x-f x=
      (arrayMean X T f x-arrayMean X T (polyFn p) x+
      (arrayMean X T (polyFn p) x-polyFn p x))+(polyFn p x-f x) := by ring
    rw [he]
    exact (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
  have hsmall : (K+1)*‖f-polyFn p‖<ε/4 := by
    have hh:=mul_lt_mul_of_pos_left hp (by linarith:0<K+1)
    refine hh.trans_eq ?_
    dsimp[η]
    field_simp [show K+1≠0 by linarith] <;> ring
  nlinarith only [hsum,hdiff,hpoly',hx,hsmall,hε]

/-- In particular, the universally quantified almost-everywhere divergence
assertion fails even at every single point on the witness array. -/
theorem erdos1991_no_universal_divergence :
    ∃ X:(n:ℕ)→Row n,∀ f:C(Domain,ℝ),∀ x:Domain,
      Tendsto (fun T:ℕ=>arrayMean X T f x) atTop (𝓝 (f x)) := by
  obtain ⟨X,hX,h⟩:=erdos1991_uniform_cesaro
  refine ⟨X,?_⟩
  intro f x
  apply Metric.tendsto_atTop.mpr
  intro ε hε
  obtain ⟨T₀,hT₀⟩:=h f ε hε
  refine ⟨T₀,fun T hT=>?_⟩
  simpa [Real.dist_eq] using hT₀ T hT x

#print axioms exists_uniformly_bounded_array
#print axioms erdos1991_uniform_cesaro
#print axioms erdos1991_no_universal_divergence
end Erdos1991Cesaro.Uniform
