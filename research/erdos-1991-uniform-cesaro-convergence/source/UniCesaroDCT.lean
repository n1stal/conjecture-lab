module
public import UniCesaroBase
public import CesaroChebFormula
public import Mathlib.Algebra.Polynomial.Sequence
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination

@[expose] public section
noncomputable section
namespace Erdos1991Cesaro.Uniform
open Polynomial Finset Set Real
open scoped BigOperators Polynomial Classical

def dctEntry {n : ℕ} (j k : Fin n) : ℝ :=
  Real.cos ((k.val:ℝ)*chebAngle j)

def dctWeight {n : ℕ} (k : Fin n) : ℝ :=
  if k.val=0 then 1/(n:ℝ) else 2/(n:ℝ)

theorem sum_sin_telescope (x : ℝ) (n : ℕ) :
    ∑ j ∈ Finset.range n,(Real.sin (((j:ℝ)+1)*x)-Real.sin ((j:ℝ)*x))
      = Real.sin ((n:ℝ)*x) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ,ih]
    push_cast
    ring

theorem dct_sum_cos_nat {n m : ℕ} (hn : 0<n) (hm : 0<m) (hmb : m<2*n) :
    ∑ j : Fin n, Real.cos ((m:ℝ)*chebAngle j)=0 := by
  have hnR : 0<(n:ℝ) := by exact_mod_cast hn
  have hmR : 0<(m:ℝ) := by exact_mod_cast hm
  have hmbR : (m:ℝ)<2*(n:ℝ) := by exact_mod_cast hmb
  let x : ℝ := (m:ℝ)*Real.pi/(n:ℝ)
  have hx : 0<x := div_pos (mul_pos hmR Real.pi_pos) hnR
  have hx2 : x/2<Real.pi := by
    dsimp [x]
    have hm' := mul_lt_mul_of_pos_right hmbR Real.pi_pos
    apply (div_lt_iff₀ (show (0:ℝ)<2 by norm_num)).2
    apply (div_lt_iff₀ hnR).2
    nlinarith only [hm']
  have hs : 0<Real.sin (x/2) := Real.sin_pos_of_pos_of_lt_pi (half_pos hx) hx2
  have hnx : (n:ℝ)*x=(m:ℝ)*Real.pi := by
    dsimp [x]
    field_simp
  have htel := sum_sin_telescope x n
  rw [hnx,Real.sin_nat_mul_pi] at htel
  have hmain : (2*Real.sin (x/2))*(∑ j : Fin n,Real.cos ((m:ℝ)*chebAngle j))=0 := by
    rw [Finset.mul_sum]
    rw [← Fin.sum_univ_eq_sum_range] at htel
    rw [←htel]
    apply Finset.sum_congr rfl
    intro j hj
    rw [Real.sin_sub_sin]
    have h1 : (((j:ℝ)+1)*x-(j:ℝ)*x)/2=x/2 := by ring
    have h2 : (((j:ℝ)+1)*x+(j:ℝ)*x)/2=((j:ℝ)+1/2)*x := by ring
    rw [h1,h2]
    congr 1
    dsimp [chebAngle,x]
    congr 1
    ring
  exact (mul_eq_zero.mp hmain).resolve_left (by positivity)

theorem dct_sum_cos_int {n : ℕ} (hn : 0<n) (m : ℤ)
    (hm : m≠0) (hmb : m.natAbs<2*n) :
    ∑ j : Fin n, Real.cos ((m:ℝ)*chebAngle j)=0 := by
  cases m with
  | ofNat m =>
    have hm' : 0<m := Nat.pos_of_ne_zero (by intro he; apply hm; simp [he])
    simpa using dct_sum_cos_nat hn hm' (by simpa using hmb)
  | negSucc m =>
    have he : ∀j:Fin n,Real.cos ((Int.negSucc m:ℝ)*chebAngle j)
        =Real.cos (((m+1:ℕ):ℝ)*chebAngle j) := by
      intro j
      rw [show (Int.negSucc m:ℝ) = -((m+1:ℕ):ℝ) by simp]
      rw [neg_mul,Real.cos_neg]
    simp_rw [he]
    exact dct_sum_cos_nat hn (by omega) (by simpa using hmb)

/-- Orthogonality including the distinct normalization of the constant
column. -/
theorem dct_col_orth {n : ℕ} (hn : 0<n) (k l : Fin n) :
    ∑ j : Fin n,dctEntry j k*dctEntry j l =
      if k=l then (if k.val=0 then (n:ℝ) else (n:ℝ)/2) else 0 := by
  have hprod : ∀j:Fin n,2*(dctEntry j k*dctEntry j l) =
      Real.cos (((k.val+l.val:ℕ):ℝ)*chebAngle j)+
      Real.cos ((((k.val:ℤ)-(l.val:ℤ)):ℝ)*chebAngle j) := by
    intro j
    unfold dctEntry
    push_cast
    rw [add_mul,sub_mul,Real.cos_add,Real.cos_sub]
    ring
  have he : 2*(∑ j:Fin n,dctEntry j k*dctEntry j l) =
    (∑j:Fin n,Real.cos (((k.val+l.val:ℕ):ℝ)*chebAngle j))+
    (∑j:Fin n,Real.cos ((((k.val:ℤ)-(l.val:ℤ)):ℝ)*chebAngle j)) := by
    simp_rw [Finset.mul_sum,hprod,Finset.sum_add_distrib]
  by_cases hkl : k=l
  · subst l
    simp only [if_true] at *
    by_cases hk : k.val=0
    · simp [dctEntry,hk]
    · have hks : 0<k.val+k.val := by omega
      have hb : k.val+k.val<2*n := by omega
      rw [dct_sum_cos_nat hn hks hb] at he
      simp at he
      simp only [hk,if_false]
      linarith
  · have hks : 0<k.val+l.val := by
      by_contra hh
      have hk : k.val=0 := by omega
      have hl : l.val=0 := by omega
      exact hkl (Fin.ext (hk.trans hl.symm))
    have hb : k.val+l.val<2*n := by omega
    have hdiff : (k.val:ℤ)-(l.val:ℤ)≠0 := by
      intro h
      apply hkl
      apply Fin.ext
      omega
    have hdb : ((k.val:ℤ)-(l.val:ℤ)).natAbs<2*n := by omega
    have hi := dct_sum_cos_int hn ((k.val:ℤ)-(l.val:ℤ)) hdiff hdb
    rw [dct_sum_cos_nat hn hks hb] at he
    -- Normalize the integer-to-real casts on both expressions.
    push_cast at he hi
    rw [hi] at he
    simp [hkl]
    linarith

theorem dct_extract {n : ℕ} (c : Fin n→ℝ) (k : Fin n) :
    c k = dctWeight k * ∑ j : Fin n,
      dctEntry j k * (∑ r : Fin n,c r*dctEntry j r) := by
  have hn : 0<n := Nat.zero_lt_of_lt k.isLt
  have hnR : 0<(n:ℝ) := by exact_mod_cast hn
  have he : ∑ j:Fin n,dctEntry j k*(∑r:Fin n,c r*dctEntry j r) =
      ∑r:Fin n,c r*(∑j:Fin n,dctEntry j k*dctEntry j r) := by
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro r _
    apply Finset.sum_congr rfl
    intro j _
    ring
  rw [he]
  simp_rw [dct_col_orth hn]
  rw [Finset.sum_eq_single k]
  · unfold dctWeight
    split <;> simp_all <;> field_simp <;> ring
  · intro r _ hr
    simp [Ne.symm hr]
  · simp

theorem dctWeight_nonneg {n : ℕ} (k : Fin n) : 0≤dctWeight k := by
  unfold dctWeight
  split <;> positivity

theorem dctWeight_mul_n_le {n : ℕ} (k : Fin n) : dctWeight k*(n:ℝ)≤2 := by
  have hn : (n:ℝ)≠0 := by exact_mod_cast (Nat.zero_lt_of_lt k.isLt).ne'
  unfold dctWeight
  split <;> field_simp <;> norm_num

/-- Supremum norm bound for a finite Chebyshev coefficient vector. -/
theorem dct_coeff_bound {n : ℕ} (c : Fin n→ℝ) (k : Fin n)
    {B : ℝ} (hB : 0≤B)
    (h : ∀j:Fin n, |∑r:Fin n,c r*dctEntry j r|≤B) :
    |c k|≤2*B := by
  rw [dct_extract c k,abs_mul,abs_of_nonneg (dctWeight_nonneg k)]
  have hs : |∑j:Fin n,dctEntry j k*(∑r:Fin n,c r*dctEntry j r)|≤(n:ℝ)*B := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc
      _≤∑j:Fin n,B := by
        apply Finset.sum_le_sum
        intro j _
        rw [abs_mul]
        refine (mul_le_mul (show |dctEntry j k|≤1 from Real.abs_cos_le_one _)
          (h j) (abs_nonneg _) zero_le_one).trans_eq ?_
        ring
      _=_ := by simp
  calc
    _≤dctWeight k*((n:ℝ)*B) := mul_le_mul_of_nonneg_left hs (dctWeight_nonneg k)
    _≤2*B := by rw [←mul_assoc]; exact mul_le_mul_of_nonneg_right (dctWeight_mul_n_le k) hB

def chebSequence : Polynomial.Sequence ℝ where
  elems' := chebPoly
  degree_eq' := by intro i; simp [chebPoly,Polynomial.Chebyshev.degree_T]

/-- Every actual polynomial of degree <d is a finite Chebyshev expansion. -/
theorem cheb_expansion {d : ℕ} (p : ℝ[X]) (hp : p.natDegree<d) :
    ∃ c : Fin d→ℝ,p=∑ k:Fin d, Polynomial.C (c k)*chebPoly k.val := by
  have hspan : Submodule.span ℝ (Set.range (fun k:Fin d=>chebPoly k.val))
      = Polynomial.degreeLT ℝ d := by
    have he : Set.range (fun k:Fin d=>chebPoly k.val) =
        (chebSequence : ℕ→ℝ[X]) '' Set.Iio d := by
      ext q; constructor
      · rintro ⟨k,rfl⟩
        exact ⟨k.val,k.isLt,rfl⟩
      · rintro ⟨k,hk,rfl⟩
        exact ⟨⟨k,hk⟩,rfl⟩
    rw [he]
    apply Polynomial.Sequence.span_degreeLT
    intro i _
    exact isUnit_iff_ne_zero.mpr (chebPoly_lead_ne_zero i)
  have hm : p∈Submodule.span ℝ (Set.range (fun k:Fin d=>chebPoly k.val)) := by
    rw [hspan,Polynomial.mem_degreeLT]
    exact lt_of_le_of_lt Polynomial.degree_le_natDegree (by exact_mod_cast hp)
  obtain ⟨c,hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp hm
  refine ⟨c,?_⟩
  simpa only [Polynomial.smul_eq_C_mul] using hc.symm

/-- Explicit DCT coefficients of arbitrary finite datum. -/
def dctCoeff {n : ℕ} (b : Fin n→ℝ) (k : Fin n) : ℝ :=
  dctWeight k*∑j:Fin n,dctEntry j k*b j

theorem dct_reconstruct {n : ℕ} (hn : 0<n) (b : Fin n→ℝ) (j : Fin n) :
    ∑ k:Fin n,dctCoeff b k*dctEntry j k=b j := by
  let p := Lagrange.interpolate Finset.univ (node (chebRow n)) b
  have hd : p.degree < (n:WithBot ℕ) := by
    dsimp [p]
    simpa using Lagrange.degree_interpolate_lt (s:=Finset.univ) b (node_inj (chebRow n)).injOn
  have hd' : p.natDegree<n := by
    by_cases hz:p=0
    · simp [hz,hn]
    · exact (Polynomial.natDegree_lt_iff_degree_lt hz).mpr hd
  obtain ⟨c,hc⟩ := cheb_expansion p hd'
  have hb : ∀ i:Fin n, (∑k:Fin n,c k*dctEntry i k)=b i := by
    intro i
    have hi := Lagrange.eval_interpolate_at_node b (node_inj (chebRow n)).injOn (Finset.mem_univ i)
    change p.eval (node (chebRow n) i) = b i at hi
    rw [hc,Polynomial.eval_finsetSum] at hi
    simpa [Polynomial.eval_mul,chebRow_node,chebPoly_eval_cos,dctEntry] using hi
  have he : dctCoeff b = c := by
    funext k
    unfold dctCoeff
    simp_rw [←hb]
    exact (dct_extract c k).symm
  rw [he]
  exact hb j

#print axioms dct_extract
#print axioms cheb_expansion
#print axioms dct_reconstruct
end Erdos1991Cesaro.Uniform
