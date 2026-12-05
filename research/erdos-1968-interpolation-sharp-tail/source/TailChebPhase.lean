module
public import TailChebStrip
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Algebra.Order.Floor.Semiring

@[expose] public section
noncomputable section
namespace Erdos1968Tail
open Set Filter Finset Polynomial MeasureTheory Complex Metric
open scoped BigOperators Classical ENNReal Topology Polynomial

theorem chebCells_cover {n:ℕ} (hn:0<n) {θ:ℝ} (hθ:θ∈Set.Ioc (0:ℝ) (2*Real.pi)) :
    ∃ i:Fin (n+n), θ∈chebCell n i.val := by
  have hh:=chebH_pos hn
  let k:=⌈θ/chebH n⌉₊
  have hk:0<k:=Nat.ceil_pos.mpr (div_pos hθ.1 hh)
  have htop : k≤n+n := Nat.ceil_le.mpr ((div_le_iff₀ hh).mpr (by
    rw [←chebGrid_end hn] at hθ; exact hθ.2))
  let i:Fin (n+n):=⟨k-1,by omega⟩
  have hL : ((k-1:ℕ):ℝ)<θ/chebH n:=Nat.lt_ceil.mp (by omega)
  have hU : θ/chebH n≤(k:ℝ):=Nat.le_ceil _
  refine ⟨i,?_⟩
  change chebGrid n (k-1)<θ ∧ θ≤chebGrid n (k-1+1)
  rw [show k-1+1=k by omega]
  exact ⟨(lt_div_iff₀ hh).mp hL,(div_le_iff₀ hh).mp hU⟩

theorem thetaMass_cell {n:ℕ} (hn:0<n) (i:Fin (n+n)) :
    thetaMass (chebCell n i.val)=chebH n := by
  have hcell:MeasurableSet (chebCell n i.val):=measurableSet_Ioc
  rw [thetaMass_of_measurable hcell,Set.inter_eq_left.mpr (chebCell_subset_circle hn i)]
  unfold chebCell
  rw [Real.volume_real_Ioc_of_le (chebGrid_mono hn (Nat.le_succ _)),chebGrid_succ]
  ring

private theorem thetaMass_Icc_le (a b:ℝ) (hab:a≤b) :
    thetaMass (Set.Icc a b)≤b-a := by
  rw [thetaMass_of_measurable measurableSet_Icc,←Real.volume_real_Icc_of_le hab]
  exact measureReal_mono Set.inter_subset_left (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top)

theorem tail_cos_quadratic {v:ℝ} (hv0:0≤v) (hv1:v≤Real.pi/2) :
    2*(v/Real.pi)^2≤1-Real.cos v := by
  have he:=Real.mul_le_sin (show 0≤v/2 by linarith) (show v/2≤Real.pi/2 by linarith)
  have hh : v/Real.pi ≤ Real.sin (v/2) := by
    have he' : 2/Real.pi*(v/2)=v/Real.pi:=by ring
    rwa [he'] at he
  have hsq:=pow_le_pow_left₀ (div_nonneg hv0 Real.pi_pos.le) hh 2
  have hc : Real.cos v=1-2*(Real.sin (v/2))^2 := by
    rw [← Real.cos_two_mul_eq_one_sub]
    congr 1
    ring
  linarith

/-- Exact per-cell oscillatory phase restriction; the square-root is
the genuine quadratic peak behavior, not an assumed phase distribution. -/
theorem chebPhase_cell {n:ℕ} (hn:0<n) (i:Fin (n+n)) {B V:ℝ}
    (hB:0<B) (hV:0≤V) :
    thetaMass {θ:ℝ | θ∈chebCell n i.val ∧ B<V*|Real.cos ((n:ℝ)*θ)| }≤
      2*chebH n/Real.sqrt B*Real.sqrt (max 0 (V-B)) := by
  have hh:=chebH_pos hn
  have hnR:(0:ℝ)<n:=by exact_mod_cast hn
  by_cases hVB:V≤B
  · have hempty : {θ:ℝ | θ∈chebCell n i.val ∧ B<V*|Real.cos ((n:ℝ)*θ)| }=∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      intro θ hθ
      have he:=mul_le_mul_of_nonneg_left (Real.abs_cos_le_one ((n:ℝ)*θ)) hV
      linarith [hθ.2]
    rw [hempty]
    simp [thetaMass,max_eq_left (sub_nonpos.mpr hVB)]
  have hVB':B<V:=lt_of_not_ge hVB
  have hpos:0<V-B:=sub_pos.mpr hVB'
  let a:=chebGrid n i.val
  let b:=chebGrid n (i.val+1)
  let d:=chebH n*(Real.sqrt (V-B)/Real.sqrt B)
  have hd:0≤d:=by dsimp [d]; positivity
  have hnd : (n:ℝ)*d=Real.pi*(Real.sqrt (V-B)/Real.sqrt B) := by
    dsimp [d,chebH]
    field_simp [hnR.ne',(Real.sqrt_pos.2 hB).ne'] <;> ring
  have hsub : {θ:ℝ | θ∈chebCell n i.val ∧ B<V*|Real.cos ((n:ℝ)*θ)| }⊆
      Set.Icc a (a+d)∪Set.Icc (b-d) b := by
    intro θ hθ
    have hθa:a<θ:=hθ.1.1
    have hθb:θ≤b:=hθ.1.2
    let u:=(n:ℝ)*(θ-a)
    have hu0:0≤u:=mul_nonneg hnR.le (sub_nonneg.mpr hθa.le)
    have hab:b-a=chebH n:=by dsimp [a,b]; rw [chebGrid_succ]; ring
    have hnh:(n:ℝ)*chebH n=Real.pi:=by unfold chebH; field_simp [hnR.ne']
    have hu1:u≤Real.pi:=by
      rw [←hnh]
      dsimp [u]
      exact mul_le_mul_of_nonneg_left (by linarith) hnR.le
    have hphase : |Real.cos ((n:ℝ)*θ)|=|Real.cos u| := by
      have he : (n:ℝ)*θ=u+(i.val:ℝ)*Real.pi := by
        dsimp [u,a,chebGrid,chebH]
        field_simp [hnR.ne'] <;> ring
      rw [he,Real.cos_add_nat_mul_pi,abs_mul,abs_pow]
      norm_num
    let v:=min u (Real.pi-u)
    have hv0:0≤v:=le_min hu0 (sub_nonneg.mpr hu1)
    have hv1:v≤Real.pi/2:=by
      dsimp [v]
      rcases le_or_gt u (Real.pi/2) with h|h
      · exact (min_le_left _ _).trans h
      · exact (min_le_right _ _).trans (by linarith)
    have hcos : Real.cos v=|Real.cos u| := by
      dsimp [v]
      rcases le_or_gt u (Real.pi/2) with h|h
      · rw [min_eq_left (by linarith),abs_of_nonneg (Real.cos_nonneg_of_mem_Icc ⟨by linarith, h⟩)]
      · rw [min_eq_right (by linarith),Real.cos_pi_sub]
        have hneg:Real.cos u≤0:=by
          have h' := Real.cos_nonneg_of_mem_Icc (x:=Real.pi-u) ⟨by linarith,by linarith⟩
          rw [Real.cos_pi_sub] at h'
          linarith
        rw [abs_of_nonpos hneg]
    have hθ' : B<V*Real.cos v := by rw [hcos,←hphase]; exact hθ.2
    have hquad:=tail_cos_quadratic hv0 hv1
    have hcpos : 0≤1-Real.cos v:=sub_nonneg.mpr (Real.cos_le_one _)
    have hBC : B*(1-Real.cos v)≤V-B := by
      have he:=mul_le_mul_of_nonneg_right hVB'.le hcpos
      linarith
    have hr : (v/Real.pi)^2≤(V-B)/B := by
      apply (le_div_iff₀ hB).2
      have he:=mul_le_mul_of_nonneg_left hquad hB.le
      nlinarith [sq_nonneg (v/Real.pi)]
    have hsq : (Real.sqrt (V-B)/Real.sqrt B)^2=(V-B)/B := by
      rw [div_pow,Real.sq_sqrt hpos.le,Real.sq_sqrt hB.le]
    have hvle : v≤Real.pi*(Real.sqrt (V-B)/Real.sqrt B) := by
      rw [mul_comm Real.pi]
      apply (div_le_iff₀ Real.pi_pos).mp
      rw [←hsq] at hr
      exact le_of_pow_le_pow_left₀ (by norm_num : (2:ℕ)≠0) (by positivity : 0≤Real.sqrt (V-B)/Real.sqrt B) hr
    rw [←hnd] at hvle
    rcases le_or_gt u (Real.pi-u) with h|h
    · have he : u≤(n:ℝ)*d := by simpa [v,min_eq_left h] using hvle
      left
      refine ⟨hθa.le,?_⟩
      have h' := le_of_mul_le_mul_left he hnR
      linarith
    · have he : Real.pi-u≤(n:ℝ)*d := by simpa [v,min_eq_right h.le] using hvle
      have he' : Real.pi-u=(n:ℝ)*(b-θ) := by dsimp [u]; rw [←hnh,←hab]; ring
      rw [he'] at he
      right
      exact ⟨by linarith [le_of_mul_le_mul_left he hnR],hθb⟩
  calc
    _≤thetaMass (Set.Icc a (a+d)∪Set.Icc (b-d) b):=thetaMass_mono hsub
    _≤thetaMass (Set.Icc a (a+d))+thetaMass (Set.Icc (b-d) b):=thetaMass_union_le _ _
    _≤d+d:=by have h1:=thetaMass_Icc_le a (a+d) (by linarith); have h2:=thetaMass_Icc_le (b-d) b (by linarith); linarith
    _= _:=by dsimp [d]; rw [max_eq_right hpos.le]; ring

def chebProfile {n:ℕ} (q:Fin (n+n)→ℝ) (i:Fin (n+n)) : ℝ :=
  |chebV n q (chebMid n i.val)|+20

theorem chebProfile_bounds {n:ℕ} (hn:7≤n) (q:Fin (n+n)→ℝ) (hq:∀i,|q i|≤1)
    (i:Fin (n+n)) {θ:ℝ} (hθ:θ∈chebCell n i.val) :
    |chebV n q θ|≤chebProfile q i ∧ chebProfile q i≤|chebV n q θ|+40 := by
  have hd:=chebCell_mid_dist (by omega : 0<n) (show θ∈Set.Icc (chebGrid n i.val) (chebGrid n (i.val+1)) from ⟨hθ.1.le,hθ.2⟩)
  have he:=chebV_local_variation hn q hq hd
  have h:= (abs_abs_sub_abs_le (chebV n q θ) (chebV n q (chebMid n i.val))).trans he
  dsimp [chebProfile]
  have h' := abs_le.mp h
  constructor <;> linarith

/-- The total length of cells above a profile threshold is controlled by
the actual analytic-strip superlevel measure. -/
theorem chebProfile_tail_sum {n:ℕ} (hn:7≤n) (q:Fin (n+n)→ℝ) (hq:∀i,|q i|≤1) (B:ℝ) :
    (∑ i:Fin (n+n),if B<chebProfile q i then chebH n else 0)≤
      32*Real.pi*Real.exp (-(Real.pi/2)*(B-40)) := by
  classical
  let s:Finset (Fin (n+n)):=Finset.univ.filter (fun i=>B<chebProfile q i)
  have hsub : (⋃ i∈s,chebCell n i.val)⊆{θ:ℝ | B-40< |chebV n q θ| } := by
    intro θ hθ
    obtain ⟨i,hi'⟩:=Set.mem_iUnion.mp hθ
    obtain ⟨hi,hmem⟩:=Set.mem_iUnion.mp hi'
    have hB: B<chebProfile q i:=(Finset.mem_filter.mp hi).2
    change B-40 < |chebV n q θ|
    linarith [(chebProfile_bounds hn q hq i hmem).2]
  have hdis : Set.PairwiseDisjoint (↑s:Set (Fin (n+n))) (fun i=>chebCell n i.val) := by
    intro i hi j hj hne
    change Disjoint (chebCell n i.val) (chebCell n j.val)
    rw [Set.disjoint_left]
    intro θ hθ hθ'
    exact hne (chebCell_unique (by omega) hθ hθ')
  have he : thetaMass (⋃ i∈s, chebCell n i.val)=∑ i∈s,chebH n := by
    unfold thetaMass
    rw [measureReal_biUnion_finset hdis (fun _ _=>measurableSet_Ioc)]
    apply Finset.sum_congr rfl
    intro i _
    exact thetaMass_cell (by omega) i
  rw [←Finset.sum_filter]
  change (∑ i∈s,chebH n)≤_
  rw [←he]
  exact (thetaMass_mono hsub).trans (chebV_exp_tail hn q hq (B-40))

/-- Finite integer slicing of the square-root excess; no continuous
layer-cake or asymptotic Gaussian approximation is assumed. -/
private theorem sqrt_excess_finite {ι:Type*} [Fintype ι] (V:ι→ℝ) (B:ℝ) :
    ∃ M:ℕ, ∀ i, Real.sqrt (max 0 (V i-B))≤
      ∑ k∈Finset.range M, if B+(k:ℝ)<V i then ((k:ℝ)+1) else 0 := by
  classical
  let M:=1+∑ i:ι,⌈max 0 (V i-B)⌉₊
  refine ⟨M,?_⟩
  intro i
  by_cases hi:V i≤B
  · rw [max_eq_left (sub_nonpos.mpr hi),Real.sqrt_zero]
    exact Finset.sum_nonneg fun k _=>by split <;> positivity
  have hi':0<V i-B:=sub_pos.mpr (lt_of_not_ge hi)
  let m:=⌈V i-B⌉₊
  have hm:0<m:=Nat.ceil_pos.mpr hi'
  have hM : m≤∑ j:ι,⌈max 0 (V j-B)⌉₊ := by
    have he : m=⌈max 0 (V i-B)⌉₊ := by rw [max_eq_right hi'.le]
    rw [he]
    exact Finset.single_le_sum (f:=fun j:ι=>⌈max 0 (V j-B)⌉₊) (fun j _=>Nat.zero_le _) (Finset.mem_univ i)
  have hkm : m-1<M := by dsimp [M]; omega
  have hk : ((m-1:ℕ):ℝ)<V i-B:=Nat.lt_ceil.mp (by omega)
  have hmle : V i-B≤(m:ℝ):=Nat.le_ceil _
  have hm1 : 1≤(m:ℝ):=by exact_mod_cast hm
  have hsq : Real.sqrt (V i-B)≤(m:ℝ) := by
    apply le_of_pow_le_pow_left₀ (by norm_num : (2:ℕ)≠0) (show 0≤(m:ℝ) by positivity)
    rw [Real.sq_sqrt hi'.le]
    exact hmle.trans (by nlinarith [mul_nonneg (show 0≤(m:ℝ) by positivity) (sub_nonneg.mpr hm1)])
  rw [max_eq_right hi'.le]
  calc
    _≤(m:ℝ):=hsq
    _=(if B+((m-1:ℕ):ℝ)<V i then ((m-1:ℕ):ℝ)+1 else 0) := by
      rw [if_pos (by linarith [hk])]
      exact_mod_cast (show m=m-1+1 by omega)
    _≤_:=Finset.single_le_sum (f:=fun k:ℕ=>if B+(k:ℝ)<V i then (k:ℝ)+1 else 0) (fun k _=>by split <;> positivity) (Finset.mem_range.mpr hkm)

/-- Exponential profile tail implies a square-root excess bound
with the same exponential coefficient. -/
theorem chebProfile_excess {n:ℕ} (hn:7≤n) (q:Fin (n+n)→ℝ) (hq:∀i,|q i|≤1) (B:ℝ) :
    ∃ C:ℝ, 0<C ∧
      (∑ i:Fin (n+n),chebH n*Real.sqrt (max 0 (chebProfile q i-B)))≤
      C*Real.exp (-(Real.pi/2)*B) ∧
      C=32*Real.pi*Real.exp ((Real.pi/2)*40)*
        (1+∑' k:ℕ, ((k:ℝ)+1)*(Real.exp (-(Real.pi/2)))^k) := by
  classical
  let r:=Real.exp (-(Real.pi/2))
  have hr0:0<r:=Real.exp_pos _
  have hr1:r<1:=Real.exp_lt_one_iff.mpr (by linarith [Real.pi_pos])
  have hnorm:‖r‖<1:=by rw [Real.norm_eq_abs,abs_of_pos hr0]; exact hr1
  have hsum : Summable (fun k:ℕ=>((k:ℝ)+1)*r^k) := by
    simpa [Nat.choose_one_right] using summable_choose_mul_geometric_of_norm_lt_one 1 hnorm
  let C:=32*Real.pi*Real.exp ((Real.pi/2)*40)*(1+∑' k:ℕ,((k:ℝ)+1)*r^k)
  have htsum : 0≤∑' k:ℕ,((k:ℝ)+1)*r^k:=tsum_nonneg fun _=>by positivity
  have hC:0<C:=by dsimp [C]; positivity
  refine ⟨C,hC,?_,rfl⟩
  obtain ⟨M,hM⟩:=sqrt_excess_finite (chebProfile q) B
  calc
    _≤∑ i:Fin (n+n),chebH n*∑ k∈Finset.range M,
        if B+(k:ℝ)<chebProfile q i then (k:ℝ)+1 else 0 :=
      Finset.sum_le_sum fun i _=>mul_le_mul_of_nonneg_left (hM i) (chebH_pos (by omega)).le
    _=∑ k∈Finset.range M,((k:ℝ)+1)*
        (∑ i:Fin (n+n),if B+(k:ℝ)<chebProfile q i then chebH n else 0) := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro k _
      apply Finset.sum_congr rfl
      intro i _
      by_cases hi:B+(k:ℝ)<chebProfile q i <;> simp [hi,mul_comm]
    _≤∑ k∈Finset.range M,((k:ℝ)+1)*(32*Real.pi*Real.exp (-(Real.pi/2)*(B+(k:ℝ)-40))) :=
      Finset.sum_le_sum fun k _=>mul_le_mul_of_nonneg_left (chebProfile_tail_sum hn q hq (B+k)) (by positivity)
    _=(32*Real.pi*Real.exp ((Real.pi/2)*40)*Real.exp (-(Real.pi/2)*B))*
        ∑ k∈Finset.range M,((k:ℝ)+1)*r^k := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k _
      have he : -(Real.pi/2)*(B+(k:ℝ)-40)=(Real.pi/2)*40+(-(Real.pi/2)*B+(-(Real.pi/2))*(k:ℝ)):=by ring
      rw [he,Real.exp_add,Real.exp_add,mul_comm (-(Real.pi/2)) (k:ℝ),Real.exp_nat_mul]
      dsimp [r]
      ring
    _≤C*Real.exp (-(Real.pi/2)*B) := by
      have he:=hsum.sum_le_tsum (Finset.range M) (fun k _=>by positivity)
      dsimp [C]
      have hfac:0≤32*Real.pi*Real.exp ((Real.pi/2)*40)*Real.exp (-(Real.pi/2)*B):=by positivity
      have he' := mul_le_mul_of_nonneg_left he hfac
      nlinarith

end Erdos1968Tail
