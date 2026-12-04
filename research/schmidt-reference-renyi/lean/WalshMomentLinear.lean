module
public import IntegerPolarization

/-! Exact parametrization of the zero-sum moment by independent Boolean variables. -/
@[expose] public section
noncomputable section
namespace E27
open scoped BigOperators
set_option maxHeartbeats 2500000
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySimpa false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedVariables false

abbrev MomentDomain (n r:ℕ) :=
  {p:H n × (Fin (r+1)→H n) // ∑j,p.2 j=0}

/-- The first variable is the shift a, and the first tuple entry is
forced by the additive zero-sum relation. -/
def momentDomainEquiv (n r:ℕ):(Fin (r+1)→H n)≃MomentDomain n r where
  toFun z:=⟨(z 0,Fin.cons (∑j:Fin r,z j.succ) (Fin.tail z)),by
    rw[Fin.sum_univ_succ]
    simp only[Fin.cons_zero,Fin.cons_succ,Fin.tail]
    exact h_self _⟩
  invFun p:=Fin.cons p.val.1 (Fin.tail p.val.2)
  left_inv z:=by
    funext j
    refine Fin.cases ?_ (fun k=>?_) j
    · simp
    · simp [Fin.tail]
  right_inv p:=by
    apply Subtype.ext
    apply Prod.ext
    · simp
    · funext j
      refine Fin.cases ?_ (fun k=>?_) j
      · have h:=p.property
        rw[Fin.sum_univ_succ] at h
        have he:=congrArg (fun t:H n=>p.val.2 0+t) h
        simpa [←add_assoc,h_self,Fin.tail] using he
      · simp [Fin.tail]

/-- Supports of the 2 (r+1) linear forms X_j and X_j+a. -/
def momentSupport (r:ℕ)(j:Fin (r+1)×Bool):Finset (Fin (r+1)):=
  let S:Finset (Fin (r+1)):=if j.1=0 then Finset.univ.erase 0 else {j.1}
  if j.2 then insert 0 S else S

lemma momentSupport_sum {n r}(z:Fin (r+1)→H n)(j:Fin (r+1))(b:Bool):
    (∑ l∈momentSupport r (j,b),z l)=
    (momentDomainEquiv n r z).val.2 j + if b then z 0 else 0:=by
  classical
  let S:Finset (Fin (r+1)):=if j=0 then Finset.univ.erase 0 else {j}
  have h0:0∉S:=by
    by_cases h:j=0
    · simp [S,h]
    · simp [S,h,Ne.symm h]
  have hS:(∑l∈S,z l)=(momentDomainEquiv n r z).val.2 j:=by
    dsimp [S]
    refine Fin.cases ?_ (fun k=>?_) j
    · simp only [ite_eq_left rfl,ite_true,momentDomainEquiv,Equiv.coe_fn_mk,Fin.cons_zero]
      rw [Finset.sum_erase_eq_sub (Finset.mem_univ (0 : Fin (r+1))),Fin.sum_univ_succ]
      simp
    · have hk:k.succ≠(0:Fin (r+1)):=Fin.succ_ne_zero _
      simp [hk,momentDomainEquiv,Fin.tail]
  cases b
  · simpa[momentSupport,S] using hS
  · simp only[momentSupport,Prod.snd,Prod.fst,Bool.true_eq,ite_true]
    change (∑l∈insert 0 S,z l)=_
    rw[Finset.sum_insert h0,hS,add_comm]

lemma tuple_sum_subtype {n r}(f:H n→ℝ):
    (∑ a:H n,∑X:Fin (r+1)→H n,if (∑j,X j)=0 then ∏j,f (X j)*f (X j+a) else 0)=
      ∑p:MomentDomain n r,∏j,f (p.val.2 j)*f (p.val.2 j+p.val.1):=by
  classical
  rw [← Fintype.sum_prod_type', ← Finset.sum_filter]
  exact Finset.sum_subtype (p := fun p : H n × (Fin (r+1) → H n) => (∑ j,p.2 j)=0)
    _ (fun p => by simp) (fun p : H n × (Fin (r+1) → H n) => ∏ j,f (p.2 j)*f (p.2 j+p.1))

/-- No relaxation in the moment reparametrization. -/
theorem moment_linear {n}(f:H n→ℝ)(r:ℕ):
    powerMoment f (r+1)=(Fintype.card (H n):ℝ)*linearProduct (momentSupport r) f:=by
  classical
  rw[moment_expand,tuple_sum_subtype]
  congr 1
  unfold linearProduct
  rw[←Equiv.sum_comp (momentDomainEquiv n r)]
  apply Finset.sum_congr rfl
  intro z _
  rw[Fintype.prod_prod_type]
  apply Finset.prod_congr rfl
  intro j _
  have he : (momentDomainEquiv n r z).val.1 = z 0 := rfl
  simp [Fintype.univ_bool, momentSupport_sum,he,mul_comm]

/-- Every axial polarization increases each positive integer power moment. -/
theorem powerMoment_polarize {n}(f:H n→ℝ)(hf:∀x,0≤f x)(r:ℕ)
    (v:H n)(i:Fin n)(hi:v i=1):
    powerMoment f (r+1)≤powerMoment (polarize v i f) (r+1) := by
  rw[moment_linear,moment_linear]
  exact mul_le_mul_of_nonneg_left (linearProduct_polarize (momentSupport r) f hf v i hi)
    (by positivity)

#print axioms moment_linear
#print axioms powerMoment_polarize
end E27
end
