import RecoveredGramCID
import EntropyAdaptiveLowerWF
open scoped BigOperators
open Real
noncomputable section
set_option linter.unusedSectionVars false
set_option linter.unusedTactic false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 2500000
namespace FranklEntropy
attribute [local instance] Classical.propDecidable

def nativeDefect {n:ℕ}(P:Law (Fin n→Bool))(i:Fin n):ℝ:=
  ∑a,∑b,(histLaw P id i).mass a*(histLaw P id i).mass b*
    entropyDefect (native P id i a) (native P id i b)

def nativeFeatureMean {n:ℕ}(P:Law (Fin n→Bool))(i:Fin n)(f:ℝ→ℝ):ℝ:=
  ∑a,(histLaw P id i).mass a*f (native P id i a)

theorem nativeDefect_truncate {n:ℕ}(P:Law (Fin (n+1)→Bool))(i:Fin n):
    nativeDefect (truncate P) i=nativeDefect P i.castSucc:=by
  unfold nativeDefect
  rw [histLaw_truncate]
  simp_rw [native_truncate]
  rfl

theorem nativeFeatureMean_truncate {n:ℕ}(P:Law (Fin (n+1)→Bool))(i:Fin n)(f:ℝ→ℝ):
    nativeFeatureMean (truncate P) i f=nativeFeatureMean P i.castSucc f:=by
  unfold nativeFeatureMean
  rw [histLaw_truncate]
  simp_rw [native_truncate]
  rfl

theorem native_independent_identity {n:ℕ}(P:Law (Fin n→Bool))(i:Fin n):
    nativeDefect P i+independentBase P id i=2*nativeMu P i*nativeH P i:=by
  let R:=histLaw P id i
  let x:=native P id i
  unfold nativeDefect independentBase nativeMu nativeH
  change (∑a,∑b,R.mass a*R.mass b*entropyDefect (x a) (x b))+
    (∑a,∑b,R.mass a*R.mass b*binEntropy (x a*x b))=
      2*(∑a,R.mass a*x a)*(∑a,R.mass a*binEntropy (x a))
  rw [←Finset.sum_add_distrib]
  simp_rw [←Finset.sum_add_distrib]
  have E(a b:Fin i.val→Bool):
      R.mass a*R.mass b*entropyDefect (x a) (x b)+R.mass a*R.mass b*binEntropy (x a*x b)=
        (R.mass a*x a)*(R.mass b*binEntropy (x b))+
          (R.mass a*binEntropy (x a))*(R.mass b*x b):=by
    unfold entropyDefect
    ring
  simp_rw [E,Finset.sum_add_distrib,←Finset.mul_sum,←Finset.sum_mul]
  ring

/-- Last-coordinate finite kernel minorant with independent entropy defect,
coherent product square, and a single additive core-only error. -/
theorem recovered_adaptive_last_budget {n:ℕ}(P:Law (Fin (n+1)→Bool))(D:Fin (n+1)→Perturbation)
    (c err q:ℝ)(hc:0≤c)(hq:0≤q)(f:ℝ→ℝ)
    (hk:∀s t:ℝ,0≤s→s≤1→0≤t→t≤1→
      c*entropyDefect s t+f s*f t-err≤q*binEntropy (adaptiveZero (D (Fin.last n)) s t)):
    c*nativeDefect P (Fin.last n)+(nativeFeatureMean P (Fin.last n) f)^2-err≤
      q*condH (adaptivePair (n+1) D P) (bit (unionBits id) (Fin.last n))
        (history (unionBits id) (Fin.last n)):=by
  let R:=adaptivePair n (fun i=>D i.castSucc) (truncate P)
  let x:=native P id (Fin.last n)
  have hL:leftMarg R=histLaw P id (Fin.last n):=by
    rw [←truncate_eq_hist]
    exact adaptivePair_left _ _ _
  have hCID:CID R:=adaptivePair_CID _ _ _
  have hD:=recovered_CID_defect R hCID x
    (fun a=>native_nonneg P id (Fin.last n) a) (fun a=>native_le_one P id (Fin.last n) a)
  have hD':nativeDefect P (Fin.last n)≤∑ab,R.mass ab*entropyDefect (x ab.1) (x ab.2):=by
    rw [hL] at hD
    change nativeDefect P (Fin.last n)≤_
    have E:nativeDefect P (Fin.last n)=
        ∑ab,(independent (histLaw P id (Fin.last n)) (histLaw P id (Fin.last n))).mass ab*
          entropyDefect (x ab.1) (x ab.2):=by
      rw [Fintype.sum_prod_type]
      rfl
    rwa [E]
  have hF:=CID_product_ge R hCID (fun a=>f (x a))
  rw [hL] at hF
  have hF':(nativeFeatureMean P (Fin.last n) f)^2≤∑ab,R.mass ab*(f (x ab.1)*f (x ab.2)):=by
    rw [Fintype.sum_prod_type]
    unfold nativeFeatureMean
    convert hF using 1
    · rfl
    · apply Finset.sum_congr rfl
      intro a _
      apply Finset.sum_congr rfl
      intro b _
      ring
  have hK:(∑ab,R.mass ab*(c*entropyDefect (x ab.1) (x ab.2)+f (x ab.1)*f (x ab.2)-err))≤
      ∑ab,R.mass ab*(q*binEntropy (adaptiveZero (D (Fin.last n)) (x ab.1) (x ab.2))):=
    Finset.sum_le_sum (fun ab _=>mul_le_mul_of_nonneg_left
      (hk _ _ (native_nonneg _ _ _ _) (native_le_one _ _ _ _) (native_nonneg _ _ _ _) (native_le_one _ _ _ _)) (R.nonneg ab))
  let d(uv:(Fin n→Bool)×(Fin n→Bool)):=R.mass uv*entropyDefect (x uv.1) (x uv.2)
  let F(uv:(Fin n→Bool)×(Fin n→Bool)):=R.mass uv*(f (x uv.1)*f (x uv.2))
  let G(uv:(Fin n→Bool)×(Fin n→Bool)):=R.mass uv*binEntropy (adaptiveZero (D (Fin.last n)) (x uv.1) (x uv.2))
  have esum:(∑ab,R.mass ab*(c*entropyDefect (x ab.1) (x ab.2)+f (x ab.1)*f (x ab.2)-err))=
      c*(∑ab,d ab)+∑ab,F ab-err:=by
    calc
      _=∑ab,(c*d ab+F ab-R.mass ab*err):=by
        apply Finset.sum_congr rfl
        intro a _
        dsimp [d,F]
        ring
      _=_:=by simp_rw [Finset.sum_sub_distrib,Finset.sum_add_distrib,←Finset.mul_sum,←Finset.sum_mul,R.total,one_mul]
  have gsum:(∑ab,R.mass ab*(q*binEntropy (adaptiveZero (D (Fin.last n)) (x ab.1) (x ab.2))))=
      q*(∑ab,G ab):=by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro a _
    dsimp [G]
    ring
  rw [esum,gsum] at hK
  have hDmul:=mul_le_mul_of_nonneg_left hD' hc
  change c*nativeDefect P (Fin.last n)≤c*(∑ab,d ab) at hDmul
  change (nativeFeatureMean P (Fin.last n) f)^2≤∑ab,F ab at hF'
  have lower:c*nativeDefect P (Fin.last n)+(nativeFeatureMean P (Fin.last n) f)^2-err≤q*(∑ab,G ab):=by
    linarith only [hDmul,hF',hK]
  have hg:(∑ab,G ab)=
      condH (adaptivePair (n+1) D P) (bit (unionBits id) (Fin.last n)) truncatePairMap:=by
    rw [adaptive_last_pair_cond]
  rw [hg] at lower
  have E:history (unionBits id) (Fin.last n)=
      (fun uv:(Fin n→Bool)×(Fin n→Bool)=>fun j=>uv.1 j||uv.2 j)∘truncatePairMap:=rfl
  rw [E]
  exact lower.trans (mul_le_mul_of_nonneg_left (condH_reduce _ _ _ _) hq)

def nativeCIDLower {n:ℕ}(P:Law (Fin n→Bool))(c err:Fin n→ℝ)(f:Fin n→ℝ→ℝ)(i:Fin n):ℝ:=
  c i*nativeDefect P i+(nativeFeatureMean P i (f i))^2-err i

/-- Actual coherent full-vector entropy bound. Coefficients are native
per-coordinate data; no assumption of independent coordinate choices. -/
theorem recovered_adaptive_CID_entropy (n:ℕ)(P:Law (Fin n→Bool))(D:Fin n→Perturbation)
    (c err:Fin n→ℝ)(f:Fin n→ℝ→ℝ)(q:ℝ)(hq:0≤q)(hc:∀i,0≤c i)
    (hk:∀i (s t:ℝ),0≤s→s≤1→0≤t→t≤1→
      c i*entropyDefect s t+f i s*f i t-err i≤q*binEntropy (adaptiveZero (D i) s t)):
    (∑i:Fin n,nativeCIDLower P c err f i)≤q*H (push (adaptivePair n D P) (unionBits id)):=by
  induction n with
  | zero=>simp only [Finset.sum_empty,Finset.univ_eq_empty];exact mul_nonneg hq (H_nonneg _)
  | succ m ih=>
    rw [Fin.sum_univ_castSucc,entropy_last_split,mul_add]
    have hp:(fun ω:(Fin (m+1)→Bool)×(Fin (m+1)→Bool)=>truncateMap (unionBits id ω))=
        (unionBits id)∘truncatePairMap:=rfl
    rw [hp,←push_comp,adaptivePair_prefix]
    have h1:=ih (truncate P) (fun i=>D i.castSucc) (fun i=>c i.castSucc) (fun i=>err i.castSucc)
      (fun i=>f i.castSucc) (fun i=>hc i.castSucc) (fun i s t s0 s1 t0 t1=>hk i.castSucc s t s0 s1 t0 t1)
    have E(i:Fin m):nativeCIDLower (truncate P) (fun i=>c i.castSucc) (fun i=>err i.castSucc)
        (fun i=>f i.castSucc) i=nativeCIDLower P c err f i.castSucc:=by
      unfold nativeCIDLower
      rw [nativeDefect_truncate,nativeFeatureMean_truncate]
    simp_rw [E] at h1
    exact add_le_add h1 (recovered_adaptive_last_budget P D (c (Fin.last m)) (err (Fin.last m))
      q (hc _) hq (f (Fin.last m)) (hk (Fin.last m)))

#print axioms native_independent_identity
#print axioms recovered_adaptive_CID_entropy
end FranklEntropy
