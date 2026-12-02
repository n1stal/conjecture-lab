module
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Real
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
@[expose] public section
namespace DouaiSharp
open Finset Filter
open scoped Topology
def den : ℕ→ℕ | 0=>1 | n+1=>den n*(den n+1)
theorem den_pos (k:ℕ):0<den k:=by induction k with | zero=>decide | succ n ih=>exact Nat.mul_pos ih (by omega)
theorem den_strict:StrictMono den:=strictMono_nat_of_lt_succ (fun i=>by rw [den];nlinarith [den_pos i])
theorem den_mono:Monotone den:=den_strict.monotone
theorem den_dvd {i j:ℕ} (h:i≤j):den i∣den j:=by
  induction j,h using Nat.le_induction with
  | base=>rfl
  | succ k h ih=>exact dvd_trans ih (dvd_mul_right _ _)
noncomputable def term (i:ℕ):ℝ:=1/((den i:ℝ)+1)
noncomputable def pref (b:ℕ→ℝ) (n:ℕ):ℝ:=∑i∈range n,b i
theorem pref_succ (b:ℕ→ℝ) (n:ℕ):pref b (n+1)=pref b n+b n:=sum_range_succ _ _
theorem term_pos (i:ℕ):0<term i:=by unfold term;positivity
theorem term_pref (k:ℕ):pref term k=1-1/(den k:ℝ):=by
  induction k with
  | zero=>norm_num [pref,den]
  | succ k ih=>
    rw [pref_succ,ih,den];push_cast;unfold term
    have H:0<(den k:ℝ):=by exact_mod_cast den_pos k
    field_simp;ring
noncomputable def model (k i:ℕ):ℝ:=if i<k then term i else 1/(den k:ℝ)
theorem model_pref {k i:ℕ} (h:i≤k):pref (model k) i=pref term i:=by
  apply sum_congr rfl;intro j hj;simp [model,lt_of_lt_of_le (mem_range.mp hj) h]
theorem model_total(k:ℕ):pref (model k) (k+1)=1:=by rw [pref_succ,model_pref (le_refl k),term_pref];simp [model]
theorem model_square_sum(k:ℕ):(∑i∈range (k+1),(model k i)^2)=(∑i∈range k,(term i)^2)+1/(den k:ℝ)^2:=by
  rw [sum_range_succ];simp [model];apply sum_congr rfl;intro i hi;simp [mem_range.mp hi]
def coef(k i:ℕ):ℕ:=den k/(den i+1)
theorem coef_eq (k i:ℕ)(h:i<k):((coef k i:ℕ):ℝ)=(den k:ℝ)*term i:=by
  have hd:den i+1∣den k:=dvd_trans (dvd_mul_left _ (den i)) (den_dvd (show i+1≤k by omega))
  have eq:coef k i*(den i+1)=den k:=Nat.div_mul_cancel hd
  have hr:((coef k i:ℕ):ℝ)*((den i:ℝ)+1)=(den k:ℝ):=by exact_mod_cast eq
  unfold term;field_simp;linarith
theorem term_sq_summable:Summable (fun i=>(term i)^2):=by
  apply summable_of_sum_range_le (c:=(1:ℝ)) (fun i=>sq_nonneg _)
  intro n
  calc _ ≤ pref term n:=by
             apply sum_le_sum;intro i hi
             have p:=term_pos i
             have h:term i≤1:=by unfold term;apply (div_le_iff₀ (by positivity)).mpr;linarith [Nat.cast_nonneg (α:=ℝ) (den i)]
             nlinarith [mul_nonneg p.le (sub_nonneg.mpr h)]
       _ ≤ 1:=by rw [term_pref];linarith [show 0≤1/(den n:ℝ) from by positivity]
noncomputable def squareSeries:ℝ:=∑'i,(term i)^2
noncomputable def sharpConstant:ℝ:=(1-squareSeries)/12
theorem prefix_le_series (k:ℕ):(∑i∈range k,(term i)^2)≤squareSeries:=
  Summable.sum_le_tsum (range k) (fun _ _=>sq_nonneg _) term_sq_summable
theorem model_limit : Tendsto (fun m=>(1-(∑i∈range m,(term i)^2)+1/(den m:ℝ)^2)/12) atTop (𝓝 sharpConstant):=by
  have hden:Tendsto (fun m:ℕ=>(den m:ℝ)) atTop atTop:=tendsto_natCast_atTop_atTop.comp den_strict.tendsto_atTop
  have hi:Tendsto (fun m:ℕ=>1/(den m:ℝ)) atTop (𝓝 0):=tendsto_const_nhds.div_atTop hden
  have hs:=term_sq_summable.tendsto_sum_tsum_nat
  simpa [sharpConstant,squareSeries,div_pow] using (((tendsto_const_nhds (x:=(1:ℝ))).sub hs).add (hi.pow 2)).div_const 12
end DouaiSharp
#print axioms DouaiSharp.model_limit
