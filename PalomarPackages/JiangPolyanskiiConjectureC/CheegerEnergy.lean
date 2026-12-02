module
public import CheegerCoarea
public import CheegerMedian
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
@[expose] public section
namespace JiangPolyanskii
open Finset Matrix
open scoped BigOperators
variable {V:Type*} [Fintype V] [DecidableEq V]
variable (G:SimpleGraph V) [DecidableRel G.Adj]
noncomputable section

omit [DecidableEq V] in
lemma vecNorm_nonneg (x:V→ℝ):0≤vecNorm x:=by unfold vecNorm;positivity
omit [DecidableEq V] in
lemma dirEnergy_nonneg (x:V→ℝ):0≤dirEnergy G x:=by
  unfold dirEnergy
  apply sum_nonneg;intro u _
  apply sum_nonneg;intro v _
  split_ifs <;> positivity
omit [DecidableEq V] in
lemma variation_nonneg (x:V→ℝ):0≤variation G x:=by
  unfold variation
  apply sum_nonneg;intro u _
  apply sum_nonneg;intro v _
  split_ifs <;> positivity

omit [DecidableEq V] in
lemma row_term (d:ℕ) (hd:∀u:V,G.degree u=d) (f:V→ℝ) :
    (∑u:V,∑v:V,if G.Adj u v then f u else 0)=(d:ℝ)*∑u:V,f u := by
  rw [mul_sum]
  apply sum_congr rfl
  intro u _
  rw [←Finset.sum_filter,←SimpleGraph.neighborFinset_eq_filter]
  simp [hd, mul_comm]

omit [DecidableEq V] in
lemma col_term (d:ℕ)(hd:∀u:V,G.degree u=d)(f:V→ℝ):
    (∑u:V,∑v:V,if G.Adj u v then f v else 0)=(d:ℝ)*∑u:V,f u:=by
  rw [Finset.sum_comm]
  convert row_term G d hd f using 1
  apply sum_congr rfl
  intro u _
  apply sum_congr rfl
  intro v _
  by_cases h:G.Adj u v
  · simp [h,h.symm]
  · have h' : ¬G.Adj v u:=fun he=>h he.symm
    simp [h,h']

omit [DecidableEq V] in
lemma sumplus_bound (d:ℕ)(hd:∀u:V,G.degree u=d)(f:V→ℝ):
    (∑u:V,∑v:V,if G.Adj u v then (f u+f v)^2 else 0)≤4*(d:ℝ)*vecNorm f:=by
  calc
    _≤∑u:V,∑v:V,((if G.Adj u v then 2*(f u)^2 else 0)+(if G.Adj u v then 2*(f v)^2 else 0)):=by
      apply sum_le_sum;intro u _
      apply sum_le_sum;intro v _
      split_ifs <;> nlinarith [sq_nonneg (f u-f v)]
    _=_:=by
      simp only [sum_add_distrib]
      rw [row_term G d hd,col_term G d hd,←mul_sum]
      unfold vecNorm
      ring

omit [DecidableEq V] in
theorem variation_sq_bound (d:ℕ)(hd:∀u:V,G.degree u=d)(f:V→ℝ):
    (variation G (fun u=>f u^2))^2 ≤ dirEnergy G f*(4*(d:ℝ)*vecNorm f) := by
  let a:V×V→ℝ:=fun p=>if G.Adj p.1 p.2 then |f p.1-f p.2| else 0
  let b:V×V→ℝ:=fun p=>if G.Adj p.1 p.2 then |f p.1+f p.2| else 0
  have h:=Finset.sum_mul_sq_le_sq_mul_sq (univ:Finset (V×V)) a b
  simp only [Fintype.sum_prod_type] at h
  have hA:(∑u:V,∑v:V,a (u,v)^2)=dirEnergy G f:=by
    unfold dirEnergy
    apply sum_congr rfl;intro u _
    apply sum_congr rfl;intro v _
    simp only [a]
    split_ifs <;> simp [sq_abs]
  have hB:(∑u:V,∑v:V,b (u,v)^2)=∑u:V,∑v:V,if G.Adj u v then (f u+f v)^2 else 0:=by
    apply sum_congr rfl;intro u _
    apply sum_congr rfl;intro v _
    simp only [b]
    split_ifs <;> simp [sq_abs]
  have hV:(∑u:V,∑v:V,a (u,v)*b (u,v))=variation G (fun u=>f u^2):=by
    unfold variation
    apply sum_congr rfl;intro u _
    apply sum_congr rfl;intro v _
    simp only [a,b]
    split_ifs
    · rw [←abs_mul]
      congr 1
      ring
    · simp
  rw [hA,hB,hV] at h
  exact h.trans (mul_le_mul_of_nonneg_left (sumplus_bound G d hd f) (dirEnergy_nonneg G f))

/-- The directed expansion energy estimate for any nonnegative vector
whose support occupies at most half the vertex set. -/
theorem positive_support_energy (d:ℕ)(hd:∀u:V,G.degree u=d)(h:ℝ)(hh:0≤h)(he:Expands G h)
    (f:V→ℝ)(hf:∀u,0≤f u)(hs:2*(supportPos f).card≤Fintype.card V):
    h^2*vecNorm f≤(d:ℝ)*dirEnergy G f := by
  have hsEq:supportPos (fun u=>f u^2)=supportPos f:=by
    ext u;rw [mem_supportPos,mem_supportPos]
    constructor
    · intro h
      by_contra hn
      have hz:f u=0:=le_antisymm (le_of_not_gt hn) (hf u)
      simp [hz] at h
    · intro h
      positivity
  have hc:=coarea G h hh he (fun u=>f u^2) (fun u=>sq_nonneg _) (hsEq.symm ▸ hs)
  change 2*h*vecNorm f≤variation G (fun u=>f u^2) at hc
  have hn:=vecNorm_nonneg f
  have hV:=variation_nonneg G (fun u=>f u^2)
  have hSq:(2*h*vecNorm f)^2≤(variation G (fun u=>f u^2))^2:=
    pow_le_pow_left₀ (by positivity) hc 2
  have hMain:=hSq.trans (variation_sq_bound G d hd f)
  by_cases hz:vecNorm f=0
  · rw [hz,mul_zero]
    exact mul_nonneg (by positivity) (dirEnergy_nonneg G f)
  have hn':0<vecNorm f:=lt_of_le_of_ne hn (Ne.symm hz)
  apply (mul_le_mul_iff_of_pos_right hn').mp
  nlinarith only [hMain]

def posPart (f:V→ℝ)(m:ℝ)(u:V):ℝ:=max (f u-m) 0
def negPart (f:V→ℝ)(m:ℝ)(u:V):ℝ:=max (m-f u) 0

omit [DecidableEq V] in
lemma posPart_norm (f:V→ℝ)(m:ℝ) (hzero:∑u:V,f u=0):
    vecNorm (posPart f m)+vecNorm (negPart f m)=vecNorm f+(Fintype.card V:ℝ)*m^2:=by
  have hpoint (u:V):posPart f m u^2+negPart f m u^2=(f u)^2-2*m*f u+m^2:=by
    unfold posPart negPart
    by_cases hu:m≤f u
    · rw [max_eq_left (by linarith :0≤f u-m),max_eq_right (by linarith :m-f u≤0)]
      ring
    · rw [max_eq_right (by linarith :f u-m≤0),max_eq_left (by linarith :0≤m-f u)]
      ring
  unfold vecNorm
  rw [←sum_add_distrib,sum_congr rfl (fun u _=>hpoint u),sum_add_distrib,sum_sub_distrib,
    ←mul_sum,hzero,mul_zero,sub_zero,sum_const,card_univ,nsmul_eq_mul]

omit [DecidableEq V] in
lemma parts_energy (f:V→ℝ)(m:ℝ):
    dirEnergy G (posPart f m)+dirEnergy G (negPart f m)≤dirEnergy G f:=by
  unfold dirEnergy
  simp only [←sum_add_distrib]
  apply sum_le_sum;intro u _
  apply sum_le_sum;intro v _
  by_cases h:G.Adj u v
  · simp only [h,ite_true,posPart,negPart]
    by_cases hu:m≤f u <;> by_cases hv:m≤f v
    · rw [max_eq_left (by linarith :0≤f u-m),max_eq_left (by linarith :0≤f v-m),
        max_eq_right (by linarith :m-f u≤0),max_eq_right (by linarith :m-f v≤0)]
      ring_nf
      rfl
    · rw [max_eq_left (by linarith :0≤f u-m),max_eq_right (by linarith :f v-m≤0),
        max_eq_right (by linarith :m-f u≤0),max_eq_left (by linarith :0≤m-f v)]
      nlinarith [mul_nonneg (show 0≤f u-m by linarith) (show 0≤m-f v by linarith)]
    · rw [max_eq_right (by linarith :f u-m≤0),max_eq_left (by linarith :0≤f v-m),
        max_eq_left (by linarith :0≤m-f u),max_eq_right (by linarith :m-f v≤0)]
      nlinarith [mul_nonneg (show 0≤m-f u by linarith) (show 0≤f v-m by linarith)]
    · rw [max_eq_right (by linarith :f u-m≤0),max_eq_right (by linarith :f v-m≤0),
        max_eq_left (by linarith :0≤m-f u),max_eq_left (by linarith :0≤m-f v)]
      ring_nf
      rfl
  · simp [h]

theorem cheeger_directed (d:ℕ)(hd:∀u:V,G.degree u=d)(h:ℝ)(hh:0≤h)(he:Expands G h)
    (f:V→ℝ)(hzero:∑u:V,f u=0):
    h^2*vecNorm f≤(d:ℝ)*dirEnergy G f:=by
  classical
  obtain ⟨m,hp,hn⟩:=exists_median f
  have hpEq:supportPos (posPart f m)=univ.filter (fun u=>m<f u):=by
    ext u;simp [mem_supportPos,posPart]
  have hnEq:supportPos (negPart f m)=univ.filter (fun u=>f u<m):=by
    ext u;simp [mem_supportPos,negPart]
  have hp' := positive_support_energy G d hd h hh he (posPart f m)
    (fun u=>le_max_right _ _) (hpEq.symm ▸ hp)
  have hn' := positive_support_energy G d hd h hh he (negPart f m)
    (fun u=>le_max_right _ _) (hnEq.symm ▸ hn)
  have hN:=posPart_norm f m hzero
  have hs:=mul_le_mul_of_nonneg_left (parts_energy G f m) (show 0≤(d:ℝ) by positivity)
  have hextra:0≤h^2*((Fintype.card V:ℝ)*m^2):=by positivity
  nlinarith only [hp',hn',hs,hN,hextra,congrArg (fun x:ℝ=>h^2*x) hN]

#print axioms cheeger_directed
end
end JiangPolyanskii
