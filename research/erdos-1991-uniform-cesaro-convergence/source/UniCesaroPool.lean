module
public import UniCesaroIdeal
public import UniCesaroBumpQuadrature
public import Mathlib.Algebra.Order.Floor.Semiring
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section
noncomputable section
namespace Erdos1991Cesaro.Uniform
open Finset Set Real Filter
open scoped BigOperators Classical Topology

def poolSize (N:ℕ) : ℕ := Nat.ceil ((N:ℝ)^(9/8:ℝ))

theorem poolSize_bounds {N:ℕ}(hN:1≤N) :
    N≤poolSize N ∧ (N:ℝ)^(9/8:ℝ)≤(poolSize N:ℝ) ∧
    (poolSize N:ℝ)≤2*(N:ℝ)^(9/8:ℝ) := by
  have hNR:1≤(N:ℝ) := by exact_mod_cast hN
  have hp : (N:ℝ)≤(N:ℝ)^(9/8:ℝ) := by
    simpa using Real.rpow_le_rpow_of_exponent_le hNR (by norm_num:(1:ℝ)≤9/8)
  have hc := Nat.le_ceil ((N:ℝ)^(9/8:ℝ))
  refine ⟨by exact_mod_cast hp.trans hc,hc,?_⟩
  have hq : ((Nat.ceil ((N:ℝ)^(9/8:ℝ))):ℝ)≤(N:ℝ)^(9/8:ℝ)+1 := by
    have h := Nat.ceil_le_floor_add_one ((N:ℝ)^(9/8:ℝ))
    have h' : ((Nat.ceil ((N:ℝ)^(9/8:ℝ))):ℝ)≤
        (Nat.floor ((N:ℝ)^(9/8:ℝ)):ℝ)+1 := by exact_mod_cast h
    exact h'.trans (add_le_add (Nat.floor_le (by positivity)) le_rfl)
  change ((Nat.ceil ((N:ℝ)^(9/8:ℝ))):ℝ)≤_
  linarith

theorem pool_ratio_bound {N n:ℕ}(hN:1≤N)(hn:n<2*N) :
    (n:ℝ)/(poolSize N:ℝ)≤2/(N:ℝ)^(1/8:ℝ) := by
  obtain ⟨hNM,hlo,_⟩:=poolSize_bounds hN
  have hNR:0<(N:ℝ) := by positivity
  have hMR:0<(poolSize N:ℝ) := by exact_mod_cast (show 0<poolSize N by omega)
  have hdiv : 0<(N:ℝ)^(1/8:ℝ) := Real.rpow_pos_of_pos hNR _
  have hpow : (N:ℝ)^(9/8:ℝ)=(N:ℝ)*(N:ℝ)^(1/8:ℝ) := by
    rw [show (9/8:ℝ)=1+1/8 by norm_num,Real.rpow_add hNR,Real.rpow_one]
  rw [hpow] at hlo
  have hlo' : (n:ℝ)≤2*(N:ℝ) := by exact_mod_cast hn.le
  apply (div_le_div_iff₀ hMR hdiv).2
  exact (mul_le_mul_of_nonneg_right hlo' hdiv.le).trans (by nlinarith [hlo])

theorem pool_ratio_pow32 {N n:ℕ}(hN:1≤N)(hn:n<2*N) :
    ((n:ℝ)/(poolSize N:ℝ))^32≤(2:ℝ)^32/(N:ℝ)^4 := by
  have hNR:0<(N:ℝ) := by positivity
  have hh := pow_le_pow_left₀ (by positivity:(0:ℝ)≤(n:ℝ)/(poolSize N:ℝ)) (pool_ratio_bound hN hn) 32
  refine hh.trans_eq ?_
  rw [div_pow]
  congr 1
  rw [←Real.rpow_natCast,←Real.rpow_mul hNR.le]
  norm_num [Real.rpow_natCast]

/-- Every narrow cell contains a pool point with strictly positive bump
weight once the mesh is finer by the indicated factor. -/
theorem bumpQ_row_pos {a:ℝ}(w:SmoothBump a){n M:ℕ}
    (hn:0<n)(hM:0<M)(hmesh:(n:ℝ)/(M:ℝ)<a)(j:Fin n) :
    ∃ b:Fin M,0<bumpQ w n M j b := by
  have hNR:0<(n:ℝ) := by positivity
  have hMR:0<(M:ℝ) := by positivity
  let y:ℝ := (M:ℝ)*chebAngle j/Real.pi
  have hy0:0≤y := div_nonneg (mul_nonneg hMR.le (chebAngle_pos j).le) Real.pi_pos.le
  have hyM:y<(M:ℝ) := by
    dsimp [y]
    apply (div_lt_iff₀ Real.pi_pos).2
    exact mul_lt_mul_of_pos_left (chebAngle_lt_pi j) hMR
  let b:Fin M := ⟨Nat.floor y,by
    have h : (Nat.floor y:ℝ)<(M:ℝ) := (Nat.floor_le hy0).trans_lt hyM
    exact_mod_cast h⟩
  have hlow : (b.val:ℝ)≤y := Nat.floor_le hy0
  have hhi : y<(b.val:ℝ)+1 := Nat.lt_floor_add_one y
  have habs : |(b.val:ℝ)+1/2-y|≤1/2 := abs_le.mpr ⟨by linarith,by linarith⟩
  have he : (n:ℝ)*(chebAngle b-chebAngle j)/Real.pi =
       ((n:ℝ)/(M:ℝ))*((b.val:ℝ)+1/2-y) := by
    dsimp [y]
    unfold chebAngle
    field_simp [hNR.ne',hMR.ne',Real.pi_ne_zero] <;> ring
  have harg : |(n:ℝ)*(chebAngle b-chebAngle j)/Real.pi|<a/2 := by
    rw [he,abs_mul,abs_of_nonneg (by positivity)]
    refine (mul_le_mul_of_nonneg_left habs (by positivity)).trans_lt ?_
    linarith
  exact ⟨b,mul_pos (by positivity) (w.positive _ harg)⟩

/-- One eventual pool threshold handles all rows in a block and the literal
32nd-power quadrature error. -/
theorem pool_eventual {a:ℝ}(w:SmoothBump a)(ha:0<a)(ha':a<1/4) :
    ∃ Q:ℝ,0<Q ∧ ∃ N₀:ℕ,∀ N≥N₀,∀ n:ℕ,N≤n→n<2*N→
      2≤n ∧ 2*n≤poolSize N ∧ (n:ℝ)/(poolSize N:ℝ)<a ∧
      let δ:=Q*((n:ℝ)/(poolSize N:ℝ))^32
      0≤δ ∧ δ≤1 ∧ 4*(n:ℝ)*δ≤Real.cos (Real.pi*a) ∧
       16*(n:ℝ)^2*δ≤(Real.cos (Real.pi*a))^2 ∧
       (∀j k:Fin n,|(∑ b:Fin (poolSize N),bumpQ w n (poolSize N) j b*
         Real.cos ((k.val:ℝ)*chebAngle b)) -dctEntry j k*hatReal w k|≤δ) := by
  obtain ⟨Q,hQ,hquad⟩ := bump_quadrature w ha'
  let H := Real.cos (Real.pi*a)
  have hH:0<H := by
    dsimp [H]
    apply Real.cos_pos_of_mem_Ioo
    constructor <;> nlinarith [Real.pi_pos,mul_pos Real.pi_pos ha,
      mul_lt_mul_of_pos_left ha' Real.pi_pos]
  let K:ℝ:=10+(4/a+4)^8+(2:ℝ)^40*Q*(1+1/H+1/H^2)
  obtain ⟨N₀,hN₀⟩:=exists_nat_gt K
  refine ⟨Q,hQ,N₀,?_⟩
  intro N hN n hnn hn2
  have hKN : K<(N:ℝ) := hN₀.trans_le (by exact_mod_cast hN)
  have hK10:10≤K := by
    dsimp[K]
    nlinarith [show 0≤(4/a+4)^8 by positivity,show 0≤(2:ℝ)^40*Q*(1+1/H+1/H^2) by positivity]
  have hN2 : 2≤N := by
    have : (2:ℝ)<(N:ℝ) := by linarith
    exact_mod_cast this.le
  have hN1 : 1≤N := by omega
  have hNR:0<(N:ℝ) := by positivity
  have hNpow : (4/a+4)^8 < (N:ℝ) := by
    dsimp [K] at hKN
    nlinarith [show 0≤(2:ℝ)^40*Q*(1+1/H+1/H^2) by positivity]
  have hp : 4/a+4 < (N:ℝ)^(1/8:ℝ) := by
    have h := Real.rpow_lt_rpow (show 0≤(4/a+4)^8 by positivity) hNpow
      (by norm_num:(0:ℝ)<1/8)
    rw [←Real.rpow_natCast,←Real.rpow_mul (show 0≤4/a+4 by positivity)] at h
    norm_num at h
    exact h
  have hpr := pool_ratio_bound hN1 hn2
  have hpowp : 0<(N:ℝ)^(1/8:ℝ) := Real.rpow_pos_of_pos hNR _
  have hratio : (n:ℝ)/(poolSize N:ℝ)<a := hpr.trans_lt (by
    apply (div_lt_iff₀ hpowp).2
    have hh := mul_lt_mul_of_pos_left hp ha
    have he : a*(4/a+4)=4+4*a := by field_simp [ha.ne'] <;> ring
    rw [he] at hh
    linarith)
  have hratio2 : (n:ℝ)/(poolSize N:ℝ)≤1/2 := hpr.trans (by
    apply (div_le_iff₀ hpowp).2
    linarith [show 0<4/a by positivity])
  have hM : 0<(poolSize N:ℝ) := by exact_mod_cast (show 0<poolSize N from
    lt_of_lt_of_le (by omega) (poolSize_bounds hN1).1)
  have hnM : 2*n≤poolSize N := by
    have hle := (div_le_iff₀ hM).mp hratio2
    have hh : 2*(n:ℝ)≤(poolSize N:ℝ) := by linarith
    exact_mod_cast hh
  refine ⟨by omega,hnM,hratio,?_⟩
  dsimp
  let δ:=Q*((n:ℝ)/(poolSize N:ℝ))^32
  have hδ:0≤δ := by dsimp[δ];positivity
  have hδbound : δ≤Q*((2:ℝ)^32/(N:ℝ)^4) :=
    mul_le_mul_of_nonneg_left (pool_ratio_pow32 hN1 hn2) hQ.le
  have hnR : 1≤(n:ℝ) := by exact_mod_cast (show 1≤n by omega)
  have hnR2 : (n:ℝ)≤2*(N:ℝ) := by exact_mod_cast hn2.le
  have hprod : (n:ℝ)^2*δ≤(2:ℝ)^34*Q/(N:ℝ)^2 := by
    calc
      _≤(2*(N:ℝ))^2*(Q*((2:ℝ)^32/(N:ℝ)^4)) := by gcongr
      _=_ := by field_simp [hNR.ne'] <;> ring
  have hbase : (2:ℝ)^40*Q*(1+1/H+1/H^2)<(N:ℝ) := by
    dsimp [K] at hKN
    linarith [show 0≤(4/a+4)^8 by positivity]
  have hbase' : (2:ℝ)^40*Q + (2:ℝ)^40*Q/H + (2:ℝ)^40*Q/H^2 < (N:ℝ) := by
    convert hbase using 1 <;> ring
  have hq1 : (2:ℝ)^40*Q<(N:ℝ) := by
    linarith only [hbase',show 0≤(2:ℝ)^40*Q/H by positivity,show 0≤(2:ℝ)^40*Q/H^2 by positivity]
  have hqH : (2:ℝ)^40*Q/H < (N:ℝ) := by
    linarith only [hbase',show 0≤(2:ℝ)^40*Q by positivity,show 0≤(2:ℝ)^40*Q/H^2 by positivity]
  have hqH2 : (2:ℝ)^40*Q/H^2 < (N:ℝ) := by
    linarith only [hbase',show 0≤(2:ℝ)^40*Q by positivity,show 0≤(2:ℝ)^40*Q/H by positivity]
  have hNge:1≤(N:ℝ) := by exact_mod_cast hN1
  have hprod' : (n:ℝ)^2*δ≤(2:ℝ)^34*Q/(N:ℝ) := hprod.trans (by
    apply div_le_div_of_nonneg_left (by positivity) hNR
    nlinarith)
  have hp1 : (n:ℝ)^2*δ≤1 := by
    apply hprod'.trans
    apply (div_le_iff₀ hNR).2
    nlinarith only [hq1,hQ]
  have hpH : 4*(n:ℝ)^2*δ≤H := by
    have hh := (div_lt_iff₀ hH).mp hqH
    have hprod'' := mul_le_mul_of_nonneg_left hprod' (by norm_num:0≤(4:ℝ))
    rw [mul_assoc]
    apply hprod''.trans
    rw [←mul_div_assoc]
    apply (div_le_iff₀ hNR).2
    nlinarith only [hh,hQ]
  have hpH2 : 16*(n:ℝ)^2*δ≤H^2 := by
    have hh := (div_lt_iff₀ (sq_pos_of_pos hH)).mp hqH2
    have hprod'' := mul_le_mul_of_nonneg_left hprod' (by norm_num:0≤(16:ℝ))
    rw [mul_assoc]
    apply hprod''.trans
    rw [←mul_div_assoc]
    apply (div_le_iff₀ hNR).2
    nlinarith only [hh,hQ]
  have hd1 : δ≤1 := by
    have h := mul_le_mul_of_nonneg_right (show (1:ℝ)≤(n:ℝ)^2 by nlinarith) hδ
    nlinarith only [h,hp1]
  have hdH : 4*(n:ℝ)*δ≤H := by
    have h := mul_le_mul_of_nonneg_right (show (n:ℝ)≤(n:ℝ)^2 by nlinarith) hδ
    nlinarith only [h,hpH]
  refine ⟨hδ,hd1,hdH,hpH2,?_⟩
  intro j k
  simpa [bumpQ,dctEntry,hatReal,δ] using hquad n (poolSize N) (by omega) hnM j k

end Erdos1991Cesaro.Uniform
