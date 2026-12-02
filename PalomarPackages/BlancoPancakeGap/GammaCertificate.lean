module

public import PairSuperSolution

@[expose] public section

-- These options govern style-only diagnostics, not kernel or axiom checking.
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unnecessarySimpa false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.unreachableTactic false
set_option linter.style.haveILetI false
namespace Pancake
open scoped BigOperators
open Finset
noncomputable section
set_option maxHeartbeats 1500000

def gammaWeight (a b k:ℕ):ℕ:=if a≤ k∧k< b then 80901700 else 100000000
def gammaTarget (V:ℕ→ℕ→ℕ)(a b k:ℕ):ℕ:=
  if b≤ k then V (k-b) (k-a) else if a≤ k then V (k-a) b else V a b

def GammaCertificate (n t:ℕ)(V:ℕ→ℕ→ℕ):Prop :=
  ∀a b:Fin n,a.val< b.val→0< V a.val b.val ∧
    (∑k:Fin n,gammaWeight a.val b.val k.val*gammaTarget V a.val b.val k.val)≤
      (n*100000000-t)*V a.val b.val

instance (n t:ℕ)(V:ℕ→ℕ→ℕ):Decidable (GammaCertificate n t V):=by
  unfold GammaCertificate
  infer_instance

theorem gamma_from_cert {n t:ℕ}(ht:t≤ n*100000000)(V:ℕ→ℕ→ℕ)
    (h:GammaCertificate n t V)(u:PairState n→ℝ):((t:ℝ)/100000000)*pairNorm u≤ pairEnergy b5 u:=by
  let w:PairState n→ℝ:=rectTrial (fun a b=>(V a b:ℝ))
  have hw(p:PairState n):0< w p:=by
    change 0<(V p.a.val p.b.val:ℝ)
    exact_mod_cast (h p.a p.b (pair_lt p)).1
  apply pair_super_b5 _ w hw _ u
  intro p
  have hr:= (h p.a p.b (pair_lt p)).2
  have hR:((∑k:Fin n,gammaWeight p.a.val p.b.val k.val*gammaTarget V p.a.val p.b.val k.val):ℝ)≤
      (((n*100000000-t:ℕ):ℝ))*(V p.a.val p.b.val:ℝ):=by exact_mod_cast hr
  rw [Nat.cast_sub ht,Nat.cast_mul,Nat.cast_ofNat] at hR
  have he(k:Fin n):pairWeight (80901700/100000000:ℝ) p k=(gammaWeight p.a.val p.b.val k.val:ℝ)/100000000:=by
    by_cases hc:pairCross p k
    · have h':p.a.val≤ k.val∧k.val< p.b.val:=hc
      rw [pairWeight,ite_eq_left hc,gammaWeight,ite_eq_left h']
      norm_num
    · have h':¬(p.a.val≤ k.val∧k.val< p.b.val):=hc
      rw [pairWeight,ite_eq_right hc,gammaWeight,ite_eq_right h']
      norm_num
  have hv(k:Fin n):w (pairFlip p k)=(gammaTarget V p.a.val p.b.val k.val:ℝ):=by
    unfold w
    rw [rectTrial_flip]
    unfold rectTarget gammaTarget
    split_ifs <;> norm_num
  simp_rw [he,hv]
  have hsum:(∑k:Fin n,((gammaWeight p.a.val p.b.val k.val:ℝ)/100000000)*(gammaTarget V p.a.val p.b.val k.val:ℝ))=
      (∑k:Fin n,(gammaWeight p.a.val p.b.val k.val:ℝ)*(gammaTarget V p.a.val p.b.val k.val:ℝ))/100000000:=by
    rw [sum_div]
    apply sum_congr rfl
    intro k hk
    ring
  rw [hsum]
  apply (div_le_iff₀ (by norm_num :0<(100000000:ℝ))).mpr
  unfold w rectTrial
  have heq:((n:ℝ)-(t:ℝ)/100000000)*(V p.a.val p.b.val:ℝ)*100000000=
      ((n:ℝ)*100000000-(t:ℝ))*(V p.a.val p.b.val:ℝ):=by ring
  rwa [heq]

end
end Pancake
