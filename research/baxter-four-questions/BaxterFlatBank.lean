module
public import BaxterCircleGrid

@[expose] public section
noncomputable section
namespace BaxterNLFT
open scoped BigOperators
set_option maxRecDepth 4096
set_option maxHeartbeats 8000000
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySimpa false
set_option linter.unnecessarySeqFocus false

lemma polynomial_grid_card {m D:ℕ}(hm:0<m)(hD:0<D):
    Fintype.card (Grid (4*m*D+4)×Bool)≤600*m^2*D^2 := by
  have hMD:1≤m*D:=Nat.mul_pos hm hD
  have hh:2*(4*m*D+4)+1≤17*(m*D):=by rw [Nat.mul_assoc 4 m D];omega
  have he: Fintype.card (Grid (4*m*D+4)×Bool)=
      (2*(4*m*D+4)+1)*(2*(4*m*D+4)+1)*2 := by
    simp [Grid,Fintype.card_prod]
  rw [he]
  calc
    _ ≤ (17*(m*D))*(17*(m*D))*2 :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul hh hh)
    _ = 578*m^2*D^2:=by ring
    _ ≤ _:=Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide))

/-- Conservative exact exponent comparison for the finite union of
real and imaginary grid tests. The threshold depends only on k
and the polynomial cap exponent, not on a particular bank. -/
theorem large_bank_grid_bound (k E n:ℕ)
    (hn:2≤n)(hnC:600*(2*(4*(k+1)+E+1))^(2*(4*(k+1)+E+1))+1≤n):
    let h:=4*(k+1)
    let s:=h+E+1
    let m:=n^h
    let D:=n^E
    (Fintype.card (Grid (4*m*D+4)×Bool):ℝ)*
        ((m:ℝ)^s*(s:ℝ)^(2*s)) <
          ((n:ℝ)^(2*k+3)/2)^(2*s) := by
  let h:=4*(k+1)
  let s:=h+E+1
  let m:=n^h
  let D:=n^E
  let u:=2*k+3
  let e:=h*2+E*2+h*s
  let C:ℕ:=600*(2*s)^(2*s)
  change (Fintype.card (Grid (4*m*D+4)×Bool):ℝ)*
        ((m:ℝ)^s*(s:ℝ)^(2*s)) < ((n:ℝ)^u/2)^(2*s)
  have hn0:0<n:=by omega
  have hm:0<m:=Nat.pow_pos hn0
  have hD:0<D:=Nat.pow_pos hn0
  have hnR:(2:ℝ)≤n:=by exact_mod_cast hn
  have hnr:(0:ℝ)<n:=by linarith
  have hcr:C+1≤n:=hnC
  have hcR:(C:ℝ)<n:=by exact_mod_cast (show C<n by omega)
  have hcoef:(600:ℝ)*(2*(s:ℝ))^(2*s)<(n:ℝ)^2:=by
    have hC:(C:ℝ)=(600:ℝ)*(2*(s:ℝ))^(2*s):=by unfold C;push_cast;rfl
    rw [←hC]
    nlinarith
  have hcard:(Fintype.card (Grid (4*m*D+4)×Bool):ℝ)≤600*(m:ℝ)^2*(D:ℝ)^2:=by
    exact_mod_cast polynomial_grid_card hm hD
  have hmR:(m:ℝ)=(n:ℝ)^h:=by unfold m;push_cast;rfl
  have hDR:(D:ℝ)=(n:ℝ)^E:=by unfold D;push_cast;rfl
  have hp1:(m:ℝ)^2=(n:ℝ)^(h*2):=by rw [hmR];exact (pow_mul (n:ℝ) h 2).symm
  have hp2:(D:ℝ)^2=(n:ℝ)^(E*2):=by rw [hDR,pow_mul]
  have hp3:(m:ℝ)^s=(n:ℝ)^(h*s):=by rw [hmR];exact (pow_mul (n:ℝ) h s).symm
  have hbound:
      ((Fintype.card (Grid (4*m*D+4)×Bool):ℝ)*
        ((m:ℝ)^s*(s:ℝ)^(2*s)))*(2:ℝ)^(2*s)<
        (n:ℝ)^(u*(2*s)) := by
    calc
      _ ≤ (600*(m:ℝ)^2*(D:ℝ)^2)*
          ((m:ℝ)^s*(s:ℝ)^(2*s))*(2:ℝ)^(2*s) :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hcard (by positivity)) (by positivity)
      _ = (600:ℝ)*(2*(s:ℝ))^(2*s)*
          ((n:ℝ)^(h*2)*(n:ℝ)^(E*2)*(n:ℝ)^(h*s)):=by
        rw [hp1,hp2,hp3,mul_pow]
        ring
      _ = (600:ℝ)*(2*(s:ℝ))^(2*s)*(n:ℝ)^e:=by
        unfold e
        rw [pow_add,pow_add]
      _ < (n:ℝ)^2*(n:ℝ)^e:=
        mul_lt_mul_of_pos_right hcoef (pow_pos hnr _)
      _ = _:=by
        rw [←pow_add]
        congr 1
        unfold e u s h
        ring
  rw [div_pow,←pow_mul]
  exact (lt_div_iff₀ (by positivity : 0<(2:ℝ)^(2*s))).mpr hbound

/-- The actual flat sign bank for Baxter's bounded-order construction.
For every fixed k, all sufficiently large n admit polynomially
bounded exponents, no signed relation of order <=4k, and a uniform
unit-circle flatness estimate with the requested n-power. -/
theorem exists_flat_dissociated (k:ℕ)(hk:0<k):
    ∃ E N0:ℕ,∀ n:ℕ,N0≤n→0<n→
      ∃ a:Fin (n^(4*(k+1)))→ℕ,
      ∃ ε:Fin (n^(4*(k+1)))→ℝ,
        Dissociated (4*k) a ∧ (∀i,a i≤n^E) ∧
        (∀i,ε i=1∨ε i= -1) ∧
        ∀z:ℂ,‖z‖=1→
          ‖∑ i,(ε i:ℂ)*z^(a i)‖≤2*(n:ℝ)^(2*k+3) := by
  obtain ⟨E,Nbase,hbase⟩:=exists_bounded_dissociated k hk
  let h:=4*(k+1)
  let s:=h+E+1
  let N0:=max Nbase (max 2 (600*(2*s)^(2*s)+1))
  refine ⟨E,N0,?_⟩
  intro n hn hn0
  have hnbase:Nbase≤n:=(le_max_left _ _).trans hn
  have hn2:2≤n:=(le_max_left 2 (600*(2*s)^(2*s)+1)).trans
    ((le_max_right Nbase _).trans hn)
  have hnC:600*(2*s)^(2*s)+1≤n:=(le_max_right 2 _).trans
    ((le_max_right Nbase _).trans hn)
  obtain ⟨a,hdiss,ha⟩:=hbase n hnbase hn0
  let m:=n^h
  let D:=n^E
  let L:=4*m*D+4
  let T:ℝ:=(n:ℝ)^(2*k+3)
  have hm:0<m:=Nat.pow_pos hn0
  have hD:0<D:=Nat.pow_pos hn0
  have hnR:(1:ℝ)≤n:=by exact_mod_cast (show 1≤n by omega)
  have hT:1≤T:=one_le_pow₀ hnR
  have hsize:(Fintype.card (Grid L×Bool):ℝ)*((m:ℝ)^s*(s:ℝ)^(2*s))<
      (T/2)^(2*s):=large_bank_grid_bound k E n hn2 hnC
  obtain ⟨σ,hσ⟩:=exists_small_signed_sums (s:=s) hm
    (gridTest a L) (gridTest_bound a L) (T/2) (by linarith) hsize
  refine ⟨a,fun i=>sign (σ i),hdiss,ha,fun i=>sign_cases (σ i),?_⟩
  exact grid_to_circle hm hD a ha σ T hT hσ

#print axioms large_bank_grid_bound
#print axioms exists_flat_dissociated
end BaxterNLFT
