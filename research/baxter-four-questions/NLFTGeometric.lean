module
public import NLFTWienerCoeff
public import NLFTHalfProject
public import Mathlib.Analysis.SpecificLimits.Normed

@[expose] public section
noncomputable section
namespace BaxterNLFT
open scoped BigOperators
open Filter UniformSpace
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySimpa false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedSectionVars false

def WCircleBound (x:Wiener)(B:ℝ):Prop:=∀ z:ℂ,∀ hz:‖z‖=1,‖weval x z hz‖≤B

lemma wCircle_nonneg {x:Wiener}{B:ℝ}(h:WCircleBound x B):0≤B:=(norm_nonneg _).trans (h 1 (by simp))

lemma finite_anti_near (x:Wiener)(hx:WSupport x (fun j=>j≤0))(ε:ℝ)(hε:0<ε):
    ∃ p:Laurent,HasSupport p (fun j=>j≤0) ∧ ‖x-wEmb p‖<ε := by
  obtain ⟨q,hq⟩:=exists_wEmb_near x hε
  let p:=project (fun j=>j≤0) q
  refine ⟨p,support_project _ _,?_⟩
  have he:x-wEmb p=wproject (fun j=>j≤0) (x-wEmb q) := by
    rw [map_sub,wproject_eq_self hx,wproject_emb]
  rw [he]
  exact (wproject_norm_le _ _).trans_lt hq

lemma finite_anti_degree (p:Laurent)(hp:HasSupport p (fun j=>j≤0)):
    ∃ D:ℕ,AntiBand D p := by
  let D:ℕ:=(supp p).sup Int.natAbs
  refine ⟨D,?_⟩
  intro k hk
  have h:=Finset.le_sup (f:=Int.natAbs) hk
  have hn:=hp k hk
  exact ⟨by dsimp [D];omega,hn⟩

lemma weighted_geom_summable (D:ℕ)(r:ℝ)(hr:0≤r)(hr1:r<1):
    Summable (fun n:ℕ=>((D:ℝ)*(n:ℝ)+1)*r^n) := by
  have h:=summable_norm_pow_mul_geometric_of_norm_lt_one (R:=ℝ) 1 (r:=r)
    (by rwa [Real.norm_eq_abs,abs_of_nonneg hr])
  have h1:Summable (fun n:ℕ=>(n:ℝ)*r^n):=by
    convert h using 1
    ext n
    rw [pow_one,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
  have h2:=((h1.mul_left (D:ℝ)).add (summable_geometric_of_lt_one hr hr1))
  convert h2 using 1
  ext n
  ring

/-- For anti-analytic Wiener data, circle supremum strictly below one
already implies absolute summability of ALL powers in the actual
Wiener norm. This elementary proof uses only finite approximants
and the finite grid coefficient bound. -/
theorem antiW_summable_powers (x:Wiener)(hx:WSupport x (fun j=>j≤0))
    (r:ℝ)(hr:r<1)(hC:WCircleBound x r):
    Summable (fun n:ℕ=>‖x^n‖) := by
  have hr0:0≤r:=wCircle_nonneg hC
  let ε:ℝ:=(1-r)/4
  have hε:0<ε:=by unfold ε;linarith
  have hρ:0≤r+2*ε:=by linarith
  have hρ1:r+2*ε<1:=by unfold ε;linarith
  obtain ⟨p,hp,hnear⟩:=finite_anti_near x hx ε hε
  obtain ⟨D,hD⟩:=finite_anti_degree p hp
  let q:=wEmb p
  let y:=x-q
  have hye:‖y‖≤ε:=hnear.le
  have hqp:CircleBound p (r+ε) := by
    intro z hz
    rw [←weval_emb p z hz]
    have hq:x-y=q:=by unfold y;ring
    change ‖weval q z hz‖≤r+ε
    rw [←hq,weval_sub]
    have h1:=norm_sub_le (weval x z hz) (weval y z hz)
    exact h1.trans (add_le_add (hC z hz) ((weval_norm_le y z hz).trans hye))
  have hpowQ (n:ℕ):‖q^n‖≤((D*n+1:ℕ):ℝ)*(r+ε)^n := by
    change ‖(wEmb p)^n‖≤_
    rw [←map_pow,norm_wEmb]
    exact antiBand_power_norm hD hqp n
  have hpowY (n:ℕ):‖y^n‖≤ε^n:=
    (norm_pow_le y n).trans (pow_le_pow_left₀ (norm_nonneg _) hye _)
  have hxq:x=q+y:=by unfold y;ring
  have hbound:∀ n:ℕ,‖x^n‖≤((D:ℝ)*(n:ℝ)+1)*(r+2*ε)^n := by
    intro n
    rw [hxq,add_pow]
    refine (norm_sum_le _ _).trans ?_
    calc
      _ ≤ ∑ i ∈ Finset.range (n+1),((D:ℝ)*(n:ℝ)+1)*((r+ε)^i*ε^(n-i)*(n.choose i:ℝ)) := by
        apply Finset.sum_le_sum
        intro i hi
        have hi':i≤n:=by have:=Finset.mem_range.mp hi;omega
        have hqI:‖q^i‖≤((D:ℝ)*(n:ℝ)+1)*(r+ε)^i := by
          refine (hpowQ i).trans ?_
          push_cast
          exact mul_le_mul_of_nonneg_right (by
            have hiR:(i:ℝ)≤n:=by exact_mod_cast hi'
            nlinarith [mul_le_mul_of_nonneg_left hiR (by positivity : 0≤(D:ℝ))]) (by positivity)
        have hprod:=norm_mul_le (q^i*y^(n-i)) (n.choose i:Wiener)
        have h1:=norm_mul_le (q^i) (y^(n-i))
        have hcast:‖(n.choose i:Wiener)‖≤(n.choose i:ℝ):=by rw [←nsmul_one]; exact norm_nsmul_le.trans (by simp)
        calc
          _ ≤ ‖q^i*y^(n-i)‖*‖(n.choose i:Wiener)‖:=hprod
          _ ≤ (‖q^i‖*‖y^(n-i)‖)*(n.choose i:ℝ):=
            mul_le_mul h1 hcast (norm_nonneg _) (by positivity)
          _ ≤ (((D:ℝ)*(n:ℝ)+1)*(r+ε)^i*ε^(n-i))*(n.choose i:ℝ):=
            mul_le_mul_of_nonneg_right (mul_le_mul hqI (hpowY _) (norm_nonneg _) (by positivity)) (by positivity)
          _ = _:=by ring
      _ = _:=by
        rw [←Finset.mul_sum,←add_pow]
        congr 2
        ring
  exact (weighted_geom_summable D (r+2*ε) hρ hρ1).of_nonneg_of_le (fun _=>norm_nonneg _) hbound

/-- True anti-analytic inverse for a circle contraction. -/
theorem antiW_geom_inverse (x:Wiener)(hx:WSupport x (fun j=>j≤0))
    (r:ℝ)(hr:r<1)(hC:WCircleBound x r):
    ∃ v:Wiener,(1-x)*v=1 ∧ WSupport v (fun j=>j≤0) := by
  have hs:Summable (fun n:ℕ=>x^n):=Summable.of_norm (antiW_summable_powers x hx r hr hC)
  refine ⟨∑' n:ℕ,x^n,hs.one_sub_mul_tsum_pow,?_⟩
  exact wSupport_tsum _ hs (fun n=>wSupport_pow hx (by omega) (fun i j hi hj=>by omega) n)

/-- A finite exterior polynomial with an actual anti-analytic Wiener
inverse is nonzero on the entire closed reciprocal disk. This
argument does not assume a spectral-factorization theorem. -/
theorem finite_outer_of_anti_inverse (p:Laurent)(hp:HasSupport p (fun j=>j≤0))
    (h0:∃ a:ℝ,0<a ∧ coef p 0=(a:ℂ))(v:Wiener)(hv:wEmb p*v=1)
    (hvS:WSupport v (fun j=>j≤0)):FiniteOuter p := by
  refine ⟨hp,h0,?_⟩
  intro w hw hzero
  let ε:ℝ:=1/(Wnorm p+1)
  have hε:0<ε:=by unfold ε;apply one_div_pos.mpr;linarith [Wnorm_nonneg p]
  obtain ⟨q,hq,hnear⟩:=finite_anti_near v hvS ε hε
  have he:wEmb (p*q-1)=wEmb p*(wEmb q-v):=by rw [map_sub,map_mul,map_one,mul_sub,hv]
  have hh:Wnorm (p*q-1)<1 := by
    rw [←norm_wEmb,he]
    have hdiff:‖wEmb q-v‖<ε:=by have:=hnear;rw [norm_sub_rev] at this;exact this
    have ht:=norm_mul_le (wEmb p) (wEmb q-v)
    rw [norm_wEmb] at ht
    have hN:0≤Wnorm p:=Wnorm_nonneg _
    have hu:Wnorm p*‖wEmb q-v‖≤Wnorm p*ε:=
      mul_le_mul_of_nonneg_left hdiff.le hN
    have h1:Wnorm p*ε<1 := by
      unfold ε
      rw [mul_one_div]
      exact (div_lt_one (by linarith)).mpr (by linarith)
    exact ht.trans_lt (hu.trans_lt h1)
  have h:=antiEval_norm_le (p*q-1) w hw
  rw [antiEval_sub,antiEval_mul p q w hp hq,hzero,zero_mul,antiEval_one,zero_sub,norm_neg,norm_one] at h
  linarith

#print axioms antiW_summable_powers
#print axioms antiW_geom_inverse
#print axioms finite_outer_of_anti_inverse
end BaxterNLFT
end
