module

public import PositivePairTrial

@[expose] public section

-- These seven options govern style-only diagnostics, not kernel or axiom checking.
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unnecessarySimpa false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.unreachableTactic false
set_option linter.style.haveILetI false
namespace Pancake
open scoped BigOperators ComplexConjugate
open Finset Complex
noncomputable section
set_option maxHeartbeats 2000000

def oneIdx {n:ℕ}(x:Fin n→ℝ)(d:ℕ):ℝ:=if h:1≤ d∧d≤ n then x ⟨d-1,by omega⟩ else 0

theorem oneIdx_val {n:ℕ}(x:Fin n→ℝ)(i:Fin n):oneIdx x (i.val+1)=x i:=by
  unfold oneIdx
  rw [dite_eq_left (by have :=i.isLt;omega)]
  congr

theorem oneIdx_pos {n:ℕ}(x:Fin n→ℝ)(hx:∀i,0< x i)(d:ℕ)(hd:1≤ d)(hdn:d≤ n):0< oneIdx x d:=by
  unfold oneIdx
  rw [dite_eq_left ⟨hd,hdn⟩]
  exact hx _

theorem bound_tail_reindex {n:ℕ}(x:Fin n→ℝ)(i:Fin n):
    thresholdSum x i=tailNat n (i.val+1) (oneIdx x):=by
  unfold thresholdSum tailNat
  rw [←sum_filter]
  apply sum_bij (fun j _=>j.val+1)
  · intro j hj
    obtain ⟨_,h⟩:=mem_filter.mp hj
    apply mem_Ico.mpr
    have hi:=i.isLt
    have hj:=j.isLt
    omega
  · intro j hj k hk h
    exact Fin.ext (by omega)
  · intro j hj
    obtain ⟨hl,hu⟩:=mem_Ico.mp hj
    have hi:=i.isLt
    have hpos:1≤ j:=by omega
    let k:Fin n:=⟨j-1,by omega⟩
    refine ⟨k,mem_filter.mpr ⟨mem_univ _,?_⟩,?_⟩
    · dsimp[k];omega
    · dsimp[k];omega
  · intro j hj
    exact (oneIdx_val x j).symm

theorem oneIdx_equation {n:ℕ}(x:Fin n→ℝ)(c l:ℝ)
    (he:∀i,((i.val+1:ℝ)-l)*x i=c*thresholdSum x i):
    ∀d,1≤ d→d≤ n→((d:ℝ)-l)*oneIdx x d=c*tailNat n d (oneIdx x):=by
  intro d hd hdn
  let i:Fin n:=⟨d-1,by omega⟩
  have hi:i.val+1=d:=by dsimp [i];omega
  have hh:=he i
  rw [bound_tail_reindex] at hh
  have hcast:(i.val:ℝ)+1=(d:ℝ):=by exact_mod_cast hi
  have hv:oneIdx x d=x i:=by rw [←hi,oneIdx_val]
  rw [hcast,hi] at hh
  rwa [hv]

theorem positive_beta_bounds {n:ℕ}(hn:2≤ n)(c:ℝ)(hc:0< c)(hc1:c< 1)
    (x:Fin n→ℝ)(hx:∀i,0< x i)
    (he:∀i,((i.val+1:ℝ)-naturalBeta n c)*x i=c*thresholdSum x i):
    0< naturalBeta n c ∧ naturalBeta n c< 1:=by
  obtain ⟨j,hj,hMax⟩:=Finset.exists_max_image (univ:Finset (Fin n)) x (by exact ⟨⟨0,by omega⟩,mem_univ _⟩)
  have hT:thresholdSum x j≤((j.val:ℝ)+1)*x j:=by
    rw [←threshold_const j (x j)]
    unfold thresholdSum
    apply sum_le_sum
    intro k hk
    split_ifs
    · exact hMax k (mem_univ k)
    · exact le_rfl
  have hE:=he j
  have hP:=mul_le_mul_of_nonneg_left hT hc.le
  have hl:0< naturalBeta n c:=by
    by_contra hb
    have hnon:=mul_nonneg (show 0≤ -naturalBeta n c by linarith) (hx j).le
    have hpos:=mul_pos (mul_pos (sub_pos.mpr hc1) (show 0<(j.val:ℝ)+1 by positivity)) (hx j)
    nlinarith only [hE,hP,hnon,hpos]
  let a:Fin n:=⟨0,by omega⟩
  let b:Fin n:=⟨n-1,by omega⟩
  have hT0:thresholdSum x a=x b:=by
    unfold thresholdSum
    have hh:∀k:Fin n,n-1≤ a.val+k.val↔k=b:=by
      intro k
      constructor
      · intro h
        apply Fin.ext
        dsimp [a,b] at h ⊢
        have hk:=k.isLt
        omega
      · intro h;subst k;dsimp [a,b];omega
    simp_rw [hh,sum_ite_eq',mem_univ,ite_true]
  have hh:=he a
  rw [hT0] at hh
  have ha:(a.val:ℝ)=0:=by simp [a]
  rw [ha,zero_add] at hh
  have hp:0<(1-naturalBeta n c)*x a:=by rw [hh];exact mul_pos hc (hx b)
  exact ⟨hl,by linarith [pos_of_mul_pos_left hp (hx a).le]⟩

theorem weight_sum_exact (n:ℕ):∑i:Fin n,(i.val+1:ℝ)=(n:ℝ)*(n+1:ℝ)/2:=by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc,Fin.val_last]
    rw [ih]
    push_cast
    ring

theorem naturalBeta_uniform_upper {n:ℕ}(hn:0< n)(c:ℝ):
    naturalBeta n c≤(1-c)*((n:ℝ)+1)/2:=by
  let v:Fin n→ℂ:=fun _=>1
  have hN:naturalNorm v=(n:ℝ):=by rw [naturalNorm_eq_norm_sq];simp [v]
  have hE:naturalEnergy c v=(1-c)*(n:ℝ)*((n:ℝ)+1)/2:=by
    rw [energy_expanded_c]
    simp only [v,norm_one,one_pow,mul_one,map_one,Complex.one_re]
    have h (i:Fin n):∑j:Fin n,(if n-1≤ i.val+j.val then (1:ℝ) else 0)=(i.val+1:ℝ):=by
      exact (threshold_const i 1).trans (by ring)
    simp_rw [h]
    have he:(∑i:Fin n,((i.val+1:ℝ)-c*(i.val+1:ℝ)))=(1-c)*∑i:Fin n,(i.val+1:ℝ):=by
      rw [mul_sum]
      apply sum_congr rfl
      intro i hi
      ring
    rw [he,weight_sum_exact]
    ring
  have h:=naturalBeta_lower c v
  rw [hN,hE] at h
  have hp:0<(n:ℝ):=by exact_mod_cast hn
  by_contra hb
  have hm:=mul_lt_mul_of_pos_right (lt_of_not_ge hb) hp
  nlinarith only [h,hm]

theorem pair_strict_positive_endpoint {n:ℕ}(hn:2≤ n)(c:ℝ)(hc:0< c)(hc1:c< 1):
    ∃v:PairState n→ℝ,(∀p,0< v p)∧0< pairNorm v∧pairEnergy c v< naturalBeta n c*pairNorm v:=by
  obtain ⟨x,hx,he⟩:=pos_natural_eigen (by omega :0< n) c hc
  let l:=naturalBeta n c
  obtain ⟨hl,hl1⟩:=positive_beta_bounds hn c hc hc1 x hx he
  have hX:=oneIdx_pos x hx
  have hE:=oneIdx_equation x c l he
  have hM:=naturalBeta_uniform_upper (by omega :0< n) c
  obtain ⟨hN,hQ⟩:=distTrial_strict hn (oneIdx x) c l hc hc1 hl hl1 hX hM hE
  refine ⟨distTrial (oneIdx x),?_,hN,hQ⟩
  intro p
  have hp:=pair_lt p
  have hb:=p.b.isLt
  unfold distTrial pairGap
  exact hX _ (by omega) (by omega)

#print axioms pair_strict_positive_endpoint
end
end Pancake
