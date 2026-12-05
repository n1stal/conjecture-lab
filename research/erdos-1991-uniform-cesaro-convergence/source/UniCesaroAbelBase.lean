module
public import UniCesaroPhase

@[expose] public section
noncomputable section
namespace Erdos1991Cesaro.Uniform
open Finset Set Real
open scoped BigOperators Classical
set_option maxHeartbeats 500000

def finiteAbelSum (c:ℕ→ℂ)(q:ℂ)(m:ℕ):ℂ:=
  ∑j∈range m,c j*q^j

def abelDiff (c:ℕ→ℂ)(j:ℕ):ℂ:=c (j+1)-c j

lemma finiteAbel_succ (c:ℕ→ℂ)(q:ℂ)(m:ℕ):
    finiteAbelSum c q (m+1)=finiteAbelSum c q m+c m*q^m:=by
  unfold finiteAbelSum
  rw [Finset.sum_range_succ]

/-- Exact first finite summation by parts, including both true endpoint
coefficients. -/
theorem finiteAbel (c:ℕ→ℂ)(q:ℂ)(K:ℕ):
    (1-q)*finiteAbelSum c q (K+1)=
      c 0-c K*q^(K+1)+q*finiteAbelSum (abelDiff c) q K:=by
  induction K with
  | zero => simp [finiteAbelSum];ring
  | succ K ih =>
    rw [finiteAbel_succ c,finiteAbel_succ (abelDiff c),mul_add,ih]
    simp only [abelDiff,pow_succ]
    ring

lemma norm_unit_sub (q:ℂ)(hq:‖q‖=1):‖1-q‖≤2:=by
  exact (norm_sub_le _ _).trans_eq (by rw [norm_one,hq];norm_num)

lemma finiteAbelSum_norm_le (c:ℕ→ℂ){q:ℂ}(hq:‖q‖=1)(m:ℕ)
    {B:ℝ}(hB:0≤B)(hc:∀j<m,‖c j‖≤B):
    ‖finiteAbelSum c q m‖≤(m:ℝ)*B:=by
  unfold finiteAbelSum
  refine (norm_sum_le _ _).trans ?_
  calc
    _≤∑j∈range m,B:=by
      apply Finset.sum_le_sum
      intro j hj
      rw [norm_mul,norm_pow,hq,one_pow,mul_one]
      exact hc j (Finset.mem_range.mp hj)
    _=_:=by simp

/-- Second finite Abel bound. First and second differences are used at
their actual finite indices, and endpoint replacement is explicit. -/
theorem finiteAbel_twice {n K:ℕ}(hn:0<n)(hK:0<K)(hK':K≤2*n)
    (c:ℕ→ℂ){q:ℂ}(hq:‖q‖=1){L:ℝ}(hL:0≤L)
    (e0 e1:ℂ)
    (he0:‖c 0-e0‖≤L/(n:ℝ))(he1:‖c K-e1‖≤L/(n:ℝ))
    (hD:∀j<K,‖abelDiff c j‖≤L/(n:ℝ))
    (hDD:∀j<K-1,‖abelDiff (abelDiff c) j‖≤L/(n:ℝ)^2):
    ‖(1-q)^2*finiteAbelSum c q (K+1)-
      (1-q)*(e0-e1*q^(K+1))‖≤8*L/(n:ℝ):=by
  let d:=abelDiff c
  have hn0:0<(n:ℝ):=by exact_mod_cast (show 0<n by omega)
  have hK0:(K-1)+1=K:=Nat.sub_add_cancel (by omega)
  have hsecond:‖(1-q)*finiteAbelSum d q K‖≤4*L/(n:ℝ):=by
    have hA:=finiteAbel d q (K-1)
    rw [hK0] at hA
    rw [hA]
    have hD0:‖d 0‖≤L/(n:ℝ):=hD 0 hK
    have hDK:‖d (K-1)‖≤L/(n:ℝ):=hD _ (by omega)
    have hDDsum:=finiteAbelSum_norm_le (abelDiff d) hq (K-1)
      (show 0≤L/(n:ℝ)^2 by positivity) hDD
    refine (norm_add_le _ _).trans ?_
    have h1:‖d 0-d (K-1)*q^K‖≤2*L/(n:ℝ):=by
      refine (norm_sub_le _ _).trans ?_
      rw [norm_mul,norm_pow,hq,one_pow,mul_one]
      exact (add_le_add hD0 hDK).trans_eq (by ring)
    have h2:‖q*finiteAbelSum (abelDiff d) q (K-1)‖≤2*L/(n:ℝ):=by
      rw [norm_mul,hq,one_mul]
      refine hDDsum.trans ?_
      have hKreal:((K-1:ℕ):ℝ)≤2*(n:ℝ):=by
        exact_mod_cast (show K-1≤2*n by omega)
      have hmul:=mul_le_mul_of_nonneg_right hKreal (show 0≤L/(n:ℝ)^2 by positivity)
      convert hmul using 1
      field_simp [hn0.ne'] <;> ring
    exact (add_le_add h1 h2).trans_eq (by ring)
  have he:(1-q)^2*finiteAbelSum c q (K+1)-
      (1-q)*(e0-e1*q^(K+1))=
      (1-q)*((c 0-e0)-(c K-e1)*q^(K+1))+
        q*((1-q)*finiteAbelSum d q K):=by
    calc
      _=(1-q)*((1-q)*finiteAbelSum c q (K+1))-
        (1-q)*(e0-e1*q^(K+1)):=by ring
      _=_:=by rw [finiteAbel];dsimp [d];ring
  have hfirst:‖(1-q)*((c 0-e0)-(c K-e1)*q^(K+1))‖≤4*L/(n:ℝ):=by
    rw [norm_mul]
    have hs:=norm_sub_le (c 0-e0) ((c K-e1)*q^(K+1))
    rw [norm_mul,norm_pow,hq,one_pow,mul_one] at hs
    have hnorm:‖(c 0-e0)-(c K-e1)*q^(K+1)‖≤2*L/(n:ℝ):=
      hs.trans ((add_le_add he0 he1).trans_eq (by ring))
    have h:=mul_le_mul (norm_unit_sub q hq) hnorm (norm_nonneg _) (by norm_num:0≤(2:ℝ))
    convert h using 1 <;> ring
  rw [he]
  refine (norm_add_le _ _).trans ?_
  have hthird:‖q*((1-q)*finiteAbelSum d q K)‖≤4*L/(n:ℝ):=by
    rw [norm_mul,hq,one_mul]
    exact hsecond
  exact (add_le_add hfirst hthird).trans_eq (by ring)

def aliasKernel (n:ℕ)(a:ℝ→ℂ)(u:ℝ):ℂ:=
  ∑k∈Finset.Ioo (-(n:ℤ)) (n:ℤ),a ((k:ℝ)/(n:ℝ))*circlePhase ((k:ℝ)*u)

def aliasRow (n:ℕ)(ℓ:ℤ)(a:ℝ→ℂ)(θ φ:ℝ):ℂ:=
  circlePhase (-2*(ℓ:ℝ)*(n:ℝ)*φ)*aliasKernel n a (θ-φ)

lemma circlePhase_nat_mul (x:ℝ)(m:ℕ):circlePhase ((m:ℝ)*x)=circlePhase x^m:=by
  unfold circlePhase
  rw [show Complex.I*(((m:ℝ)*x:ℝ):ℂ)=(m:ℂ)*(Complex.I*(x:ℂ)) by push_cast;ring,
    Complex.exp_nat_mul]

lemma circlePhase_int_mul (x:ℝ)(m:ℤ):circlePhase ((m:ℝ)*x)=circlePhase x^m:=by
  unfold circlePhase
  rw [show Complex.I*(((m:ℝ)*x:ℝ):ℂ)=(m:ℂ)*(Complex.I*(x:ℂ)) by push_cast;ring,
    Complex.exp_int_mul]

lemma circlePhase_int_wrap (x:ℝ)(m:ℤ):
    circlePhase ((m:ℝ)*wrapAngle x)=circlePhase ((m:ℝ)*x):=by
  rw [circlePhase_int_mul,circlePhase_int_mul,circlePhase_wrap]

lemma aliasKernel_wrap (n:ℕ)(a:ℝ→ℂ)(u:ℝ):
    aliasKernel n a (wrapAngle u)=aliasKernel n a u:=by
  unfold aliasKernel
  apply Finset.sum_congr rfl
  intro k hk
  rw [circlePhase_int_wrap]

/-- Reindex the literal signed-frequency interval to one contiguous
natural range, retaining both endpoint sample locations. -/
theorem aliasKernel_reindex {n:ℕ}(hn:0<n)(a:ℝ→ℂ)(u:ℝ):
    aliasKernel n a u=circlePhase ((1-(n:ℝ))*u)*
      finiteAbelSum (fun j=>a (((j:ℝ)+1-(n:ℝ))/(n:ℝ)))
      (circlePhase u) (2*n-1):=by
  unfold aliasKernel finiteAbelSum
  rw [Int.Ioo_eq_finset_map,Finset.sum_map,Finset.mul_sum]
  have he:((n:ℤ)-(-(n:ℤ))-1).toNat=2*n-1:=by omega
  rw [he]
  apply Finset.sum_congr rfl
  intro j hj
  simp only [Function.Embedding.trans_apply,Nat.castEmbedding_apply,addLeftEmbedding_apply]
  push_cast
  have hpos: (-(n:ℝ)+1+(j:ℝ))*u=(1-(n:ℝ))*u+(j:ℝ)*u:=by ring
  rw [show -(n:ℝ)+1+(j:ℝ)=(j:ℝ)+1-(n:ℝ) by ring,
    show ((j:ℝ)+1-(n:ℝ))*u=(1-(n:ℝ))*u+(j:ℝ)*u by ring,
    circlePhase_add,circlePhase_nat_mul]
  ring

#print axioms finiteAbel_twice
#print axioms aliasKernel_reindex
end Erdos1991Cesaro.Uniform
