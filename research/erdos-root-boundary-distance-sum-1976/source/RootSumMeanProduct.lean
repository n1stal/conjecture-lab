module
public import RootSumLevelProducts
public import RootSumTangent
public import Mathlib.Algebra.BigOperators.Field

@[expose] public section
noncomputable section
namespace Erdos1976RootSum
open Real Finset
open scoped BigOperators

/-- Exact identity for one factor, avoiding square roots by retaining the
squared matched-product estimate. -/
theorem factor_exp_identity {n : ℕ} (hn : 0<n) {m b : ℝ}
    (hm : 0<m) (hb : 0<b) :
    distanceFactor b^2*radial b^(n-1)*sinhRatio n b*
      sinhRatio n (m*adaptive (b/m)) =
    4*exp (2*(n:ℝ)*b)*exp (2*factorLog m ((n:ℝ)*m) adaptive (b/m)) := by
  let T := (n:ℝ)*m
  let x := b/m
  let μ := m*adaptive x
  have hn0 : (0:ℝ)<n := by exact_mod_cast hn
  have hT : 0<T := mul_pos hn0 hm
  have hx : 0<x := div_pos hb hm
  have hu : 0<adaptive x := adaptive_pos hx
  have hμ : 0<μ := mul_pos hm hu
  have hmx : m*x=b := by dsimp [x]; field_simp [hm.ne']
  have hTx : T*x=(n:ℝ)*b := by dsimp [T,x]; field_simp [hm.ne']
  have hTu : T*adaptive x=(n:ℝ)*μ := by dsimp [T,μ]; ring
  have hF := factorLog_eq hm hT hx hu
  rw [hmx,hTx,hTu] at hF
  change factorLog m T adaptive x =
    (log (sinh b)+log (sinh ((n:ℝ)*b))+log (sinh ((n:ℝ)*μ))-log (sinh μ))/2 at hF
  have hS1 := sinh_pos_iff.mpr hb
  have hS2 := sinh_pos_iff.mpr (mul_pos hn0 hb)
  have hS3 := sinh_pos_iff.mpr (mul_pos hn0 hμ)
  have hS4 := sinh_pos_iff.mpr hμ
  have hE : exp (2*factorLog m T adaptive x)=
      sinh b*sinh ((n:ℝ)*b)*sinh ((n:ℝ)*μ)/sinh μ := by
    rw [hF,show 2*((log (sinh b)+log (sinh ((n:ℝ)*b))+
        log (sinh ((n:ℝ)*μ))-log (sinh μ))/2)=
        log (sinh b)+log (sinh ((n:ℝ)*b))+log (sinh ((n:ℝ)*μ))-log (sinh μ) by ring,
      Real.exp_sub,Real.exp_add,Real.exp_add,Real.exp_log hS1,
      Real.exp_log hS2,Real.exp_log hS3,Real.exp_log hS4]
  have hR : exp b^2*radial b^(n-1)=exp (2*(n:ℝ)*b) := by
    unfold radial
    rw [←Real.exp_nat_mul b 2,←Real.exp_nat_mul (2*b) (n-1),←Real.exp_add,
      Nat.cast_sub (show 1≤n by omega),Nat.cast_one]
    congr 1
    norm_num
    ring
  change distanceFactor b^2*radial b^(n-1)*sinhRatio n b*sinhRatio n μ =
    4*exp (2*(n:ℝ)*b)*exp (2*factorLog m T adaptive x)
  rw [hE,←hR]
  unfold distanceFactor sinhRatio
  field_simp [hS1.ne',hS4.ne'] <;> ring

theorem mean_factor_product {n : ℕ} (hn : 0<n) (β : Fin n→ℝ) (hβ : ∀i,0<β i)
    (T : ℝ) (hT : T = ∑ i : Fin n, β i) (hT0 : 0<T) (hTm : T<7/20) (hTsq : T^2<1/8) :
    let m := T/(n:ℝ)
    (∏ i : Fin n, distanceFactor (β i)^2*radial (β i)^(n-1)*
      sinhRatio n (β i)*sinhRatio n (m*adaptive (β i/m)))≤
      (2*exp T*sinh T)^(2*n) := by
  let m := T/(n:ℝ)
  let x : Fin n→ℝ := fun i=>β i/m
  have hn0 : (0:ℝ)<n := by exact_mod_cast hn
  have hn1 : (1:ℝ)≤n := by exact_mod_cast (show 1≤n by omega)
  have hm : 0<m := div_pos hT0 hn0
  have hmT : m≤T := by dsimp [m]; exact div_le_self hT0.le hn1
  have hnm : (n:ℝ)*m=T := by dsimp [m]; field_simp [hn0.ne']
  have hX (i : Fin n) : 0<x i := div_pos (hβ i) hm
  have hsumx : (∑ i : Fin n, x i)=(n:ℝ) := by
    dsimp [x]
    rw [←Finset.sum_div,←hT]
    dsimp [m]
    field_simp [hT0.ne',hn0.ne']
  have hsumF : (∑ i : Fin n, factorLog m T adaptive (x i))≤(n:ℝ)*log (sinh T) := by
    have hh := sum_le_sum (s:=univ) (fun i _=>adaptive_tangent hm hmT hTm hTsq (hX i))
    rw [sum_add_distrib,←mul_sum,sum_sub_distrib,hsumx] at hh
    simpa [Finset.sum_const,nsmul_eq_mul,mul_comm] using hh
  have hP : (∏ i : Fin n, distanceFactor (β i)^2*radial (β i)^(n-1)*
      sinhRatio n (β i)*sinhRatio n (m*adaptive (β i/m))) =
      (4:ℝ)^n*exp (2*(n:ℝ)*T)*exp (2*(∑ i : Fin n, factorLog m T adaptive (x i))) := by
    calc
      _ = ∏ i : Fin n, (4*exp (2*(n:ℝ)*β i)*exp (2*factorLog m T adaptive (x i))) := by
        apply prod_congr rfl
        intro i _
        rw [factor_exp_identity hn hm (hβ i),hnm]
      _ = _ := by
        simp only [prod_mul_distrib,prod_const,card_univ,Fintype.card_fin,
          ←exp_sum,←mul_sum,←hT]
  have hE : exp (2*(∑ i : Fin n, factorLog m T adaptive (x i)))≤
      exp (2*(n:ℝ)*log (sinh T)) :=
    Real.exp_le_exp.mpr (by linarith)
  have hR : (2*exp T*sinh T)^(2*n) =
      (4:ℝ)^n*exp (2*(n:ℝ)*T)*exp (2*(n:ℝ)*log (sinh T)) := by
    have he1 : exp T^(2*n)=exp (2*(n:ℝ)*T) := by
      rw [←Real.exp_nat_mul]; congr 1; push_cast; ring
    have he2 : sinh T^(2*n)=exp (2*(n:ℝ)*log (sinh T)) := by
      calc
        _ = (exp (log (sinh T)))^(2*n) := by rw [exp_log (sinh_pos_iff.mpr hT0)]
        _ = _ := by rw [←Real.exp_nat_mul]; congr 1; push_cast; ring
    rw [mul_pow,mul_pow,pow_mul (2:ℝ) 2 n,show (2:ℝ)^2=4 by norm_num,he1,he2]
  dsimp only
  rw [hP,hR]
  exact mul_le_mul_of_nonneg_left hE (by positivity)

theorem level_bound_if_small_log {n : ℕ} (hn : 0<n) (a b : Fin n→ℂ)
    (β : Fin n→ℝ) (hβ : ∀i,0<β i) (t : ℝ) (ht : 0<t)
    (ha : ∀i,‖a i‖≤1) (hdis : ∀i,‖b i-a i‖=distanceFactor (β i))
    (hlevel : ∀i,(∏ j : Fin n, ‖b i-a j‖)=t)
    (hsmall : (∑ i : Fin n, β i)<7/20) :
    t≤exp (2*(∑ i : Fin n, β i))-1 ∧
      (2≤n→(∃i,‖a i‖<1)→t<exp (2*(∑ i : Fin n, β i))-1) := by
  let T := ∑ i : Fin n, β i
  have hT : 0<T := sum_pos (fun i _=>hβ i)
    (Finset.univ_nonempty_iff.mpr ⟨⟨0,hn⟩⟩)
  have hTsq : T^2<1/8 := by
    have h := pow_lt_pow_left₀ (show T<7/20 from hsmall) hT.le (n:=2) (by decide)
    norm_num at h
    linarith
  let m := T/(n:ℝ)
  have hm : 0<m := div_pos hT (by exact_mod_cast hn)
  have hlev := level_factor_bound hn a b β m t hm hβ ha hdis hlevel
  have hP := mean_factor_product hn β hβ T rfl hT hsmall hTsq
  have hsid : 2*exp T*sinh T=exp (2*T)-1 :=
    distanceFactor_eq_radial T
  have hpos : 0<2*exp T*sinh T := by
    have hs := sinh_pos_iff.mpr hT
    positivity
  have hne : 2*n≠0 := by omega
  constructor
  · rw [←hsid]
    exact (pow_le_pow_iff_left₀ ht.le hpos.le hne).mp (hlev.1.trans hP)
  · intro hN hi
    rw [←hsid]
    exact (pow_lt_pow_iff_left₀ ht.le hpos.le hne).mp ((hlev.2 hN hi).trans_le hP)

#print axioms level_bound_if_small_log

end Erdos1976RootSum
