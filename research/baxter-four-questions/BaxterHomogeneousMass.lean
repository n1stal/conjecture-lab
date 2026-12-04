module
public import BaxterHomogeneous
public import Mathlib.Algebra.BigOperators.NatAntidiagonal

@[expose] public section
noncomputable section
namespace BaxterNLFT
open scoped BigOperators
set_option maxHeartbeats 5000000
set_option maxRecDepth 4096
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySimpa false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedSectionVars false

def partialMass (v:ℕ→ℝ)(N:ℕ):ℝ := ∑ i∈Finset.range N,v i

/-- A square of positive convolution terms is inside the triangle
of order 2N−2. This elementary finite inclusion avoids all analytic
asymptotics in the supercritical scalar mass argument. -/
lemma convolution_square_le (v:ℕ→ℝ)(hv:∀i,0≤v i)(N:ℕ):
    partialMass v N ^ 2 ≤
      ∑ k ∈ Finset.range (2*N-1),∑ i:Fin (k+1),v i.val*v (k-i.val) := by
  classical
  let P := (Finset.range N).product (Finset.range N)
  let Q := (Finset.range (2*N-1)).biUnion Finset.antidiagonal
  have hsub:P⊆Q := by
    intro a ha
    have h1:=Finset.mem_product.mp ha
    apply Finset.mem_biUnion.mpr
    refine ⟨a.1+a.2,?_,Finset.mem_antidiagonal.mpr rfl⟩
    simp only [Finset.mem_range] at h1 ⊢
    omega
  have hdis:(↑(Finset.range (2*N-1)):Set ℕ).PairwiseDisjoint Finset.antidiagonal := by
    intro i hi j hj hij
    apply Finset.disjoint_left.mpr
    intro a ha hb
    exact hij ((Finset.mem_antidiagonal.mp ha).symm.trans
      (Finset.mem_antidiagonal.mp hb))
  have hP:∑ a∈P,v a.1*v a.2=partialMass v N^2 := by
    unfold P partialMass
    calc
      _ = ∑ i∈Finset.range N,∑ j∈Finset.range N,v i*v j :=
        Finset.sum_product (Finset.range N) (Finset.range N) (fun a:ℕ×ℕ=>v a.1*v a.2)
      _ = _ := by
        rw [pow_two,Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro i hi
        rw [Finset.mul_sum]
  have hQ:∑ a∈Q,v a.1*v a.2=
      ∑ k ∈ Finset.range (2*N-1),∑ i:Fin (k+1),v i.val*v (k-i.val) := by
    unfold Q
    rw [Finset.sum_biUnion hdis]
    apply Finset.sum_congr rfl
    intro k hk
    rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    exact (Fin.sum_univ_eq_sum_range (fun i:ℕ=>v i*v (k-i)) (k+1)).symm
  rw [←hP,←hQ]
  exact Finset.sum_le_sum_of_subset_of_nonneg hsub (fun a ha hn=>mul_nonneg (hv _) (hv _))

lemma partialMass_double (v:ℕ→ℝ)(hv:∀i,0≤v i)
    (hrec:∀n,v (n+1)=(∑ i:Fin (n+1),v i.val*v (n-i.val))/2)
    (N:ℕ)(hN:0<N):
    v 0 + partialMass v N^2/2≤partialMass v (2*N) := by
  have h:=convolution_square_le v hv N
  have he:∑ k ∈ Finset.range (2*N-1),∑ i:Fin (k+1),v i.val*v (k-i.val)
      =2*(partialMass v (2*N)-v 0) := by
    have hh (k:ℕ):(∑ i:Fin (k+1),v i.val*v (k-i.val))=2*v (k+1) := by
      linarith [hrec k]
    simp_rw [hh,←Finset.mul_sum]
    have hn:2*N-1+1=2*N:=by omega
    have hsplit:partialMass v (2*N)=v 0+∑ k∈Finset.range (2*N-1),v (k+1) := by
      unfold partialMass
      rw [←hn,Finset.sum_range_succ',Nat.add_sub_cancel_right]
      ring
    rw [hsplit]
    ring
  rw [he] at h
  linarith

lemma geometric_partial (t:ℝ)(N:ℕ):
    (∑ i∈Finset.range N,t^(i+1))*(1-t)=t-t^(N+1) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ,add_mul,ih,pow_succ t (N+1)]
    ring

/-- Positive homogeneous convolution recurrence has unbounded
terms whenever the linear source exceeds the unit radius. -/
theorem positive_recurrence_unbounded (v:ℕ→ℝ)(B:ℝ)(hB:1<B)
    (hv:∀i,0≤v i)(hzero:v 0=B^2/2)
    (hrec:∀n,v (n+1)=(∑ i:Fin (n+1),v i.val*v (n-i.val))/2)
    (M:ℝ):∃ n:ℕ,M<v n := by
  by_contra hn
  push Not at hn
  have hM:0≤M:=(hv 0).trans (hn 0)
  let t:ℝ := (1+1/B^2)/2
  have hB2:1<B^2:=by nlinarith
  have hBpos:0<B^2:=by positivity
  have ht0:0<t:=by unfold t;positivity
  have ht1:t<1:=by
    have h:(1:ℝ)/B^2<1:=(div_lt_iff₀ hBpos).mpr (by simpa using hB2)
    unfold t;linarith
  have hgain:1/2<v 0*t := by
    rw [hzero]
    have he:B^2/2*t=(B^2+1)/4:=by
      unfold t
      field_simp [show B≠0 by linarith]
      <;> ring
    rw [he]
    linarith
  let w:ℕ→ℝ := fun i=>v i*t^(i+1)
  have hw:∀i,0≤w i:=fun i=>mul_nonneg (hv i) (pow_nonneg ht0.le _)
  have hwrec:∀n,w (n+1)=(∑ i:Fin (n+1),w i.val*w (n-i.val))/2 := by
    intro n
    unfold w
    rw [hrec n,show n+1+1=n+2 by omega,div_mul_eq_mul_div,Finset.sum_mul]
    congr 1
    apply Finset.sum_congr rfl
    intro i hi
    calc
      _ = v i.val*v (n-i.val)*(t^(i.val+1)*t^(n-i.val+1)) := by
        rw [←pow_add,show i.val+1+(n-i.val+1)=n+2 by omega]
      _ = _ := by ring
  have hbound(N:ℕ):partialMass w N≤M/(1-t) := by
    have hs:∑ i∈Finset.range N,t^(i+1)≤1/(1-t) := by
      apply (le_div_iff₀ (sub_pos.mpr ht1)).mpr
      rw [geometric_partial]
      linarith [pow_nonneg ht0.le (N+1)]
    calc
      _ ≤ ∑ i∈Finset.range N,M*t^(i+1) := by
        apply Finset.sum_le_sum
        intro i hi
        exact mul_le_mul_of_nonneg_right (hn i) (pow_nonneg ht0.le _)
      _ ≤ M*(1/(1-t)) := by
        rw [←Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left hs hM
      _ = M/(1-t) := by ring
  have h0:w 0=v 0*t:=by simp [w]
  let c:=w 0-1/2
  have hc:0<c:=by unfold c;linarith
  have hgrow(N:ℕ)(hN:0<N):partialMass w N+c≤partialMass w (2*N) := by
    have h:=partialMass_double w hw hwrec N hN
    unfold c
    nlinarith [sq_nonneg (partialMass w N-1)]
  have hind(r:ℕ):partialMass w 1+(r:ℝ)*c≤partialMass w (2^r) := by
    induction r with
    | zero => simp
    | succ r ih =>
      have h:=hgrow (2^r) (by positivity)
      rw [pow_succ,mul_comm (2^r) 2]
      push_cast
      linarith
  obtain ⟨r,hr⟩:=exists_nat_gt ((M/(1-t)-partialMass w 1)/c)
  have hr':M/(1-t)-partialMass w 1<(r:ℝ)*c:=(div_lt_iff₀ hc).mp hr
  have hh:=hind r
  have hb:=hbound (2^r)
  linarith

theorem homogeneous_mass_unbounded {X:Laurent}(hX:PosCoef X)(hR:reflect X=X)
    (B:ℝ)(hB:1<B)(hMass:Wnorm X=B^2)(M:ℝ):
    ∃ k:ℕ,0<k ∧ M<Wnorm (homogeneous X k) := by
  obtain ⟨n,hn⟩:=positive_recurrence_unbounded (fun n=>Wnorm (homPos X n)) B hB
    (fun n=>Wnorm_nonneg _) (by rw [homPos_mass_zero hX hR,hMass])
    (homPos_mass_next hX) M
  exact ⟨n+1,by omega,hn⟩

#print axioms convolution_square_le
#print axioms positive_recurrence_unbounded
#print axioms homogeneous_mass_unbounded
end BaxterNLFT
end
