module
public import ESSPrescribedRecurrence

@[expose] public section
namespace ESS1967
open Finset BenkoskiErdos1974
open scoped BigOperators Classical
noncomputable section
set_option maxHeartbeats 400000

/-- Adjacent coefficient control on a fixed finite old prefix of size M.
The loss parameter is small enough that the entire prefix has bounded cost. -/
theorem ess_universal_elemShift {T k M:ℕ} {C:Finset ℕ}
    (hT:100≤T) (hC:∀p∈C,T<p) (hh:1024≤harmMass C)
    (hklo:harmMass C+(M:ℝ)≤(k:ℝ))
    (hkhi:(k:ℝ)≤(1+1/(2*((M:ℝ)+1)))*(harmMass C-3/(T:ℝ))) :
    ∀ a≤M, elemWeight C k≤elemWeight C (k-a) ∧
      elemWeight C (k-a)≤2*elemWeight C k := by
  let eta:ℝ:=1/(2*((M:ℝ)+1))
  have he0:0≤eta:=by positivity
  have heM:((M:ℝ)+1)*eta=1/2:=by
    dsimp [eta]
    field_simp
    <;> ring
  have he1:eta≤1/2:=by nlinarith [mul_nonneg (show 0≤(M:ℝ) by positivity) he0]
  have heMa:(M:ℝ)*eta≤1/2:=by linarith
  have hTpos:0<(T:ℝ):=by exact_mod_cast (show 0<T by omega)
  have hgap:0<harmMass C-3/(T:ℝ):=by
    have hTreal:(100:ℝ)≤T:=by exact_mod_cast hT
    have hdiv:3/(T:ℝ)≤3/100:=div_le_div_of_nonneg_left (by norm_num) (by norm_num) hTreal
    linarith
  change (k:ℝ)≤(1+eta)*(harmMass C-3/(T:ℝ)) at hkhi
  have hk2:(k:ℝ)≤2*harmMass C:=by
    calc
      _≤(1+eta)*(harmMass C-3/(T:ℝ)):=hkhi
      _≤2*(harmMass C-3/(T:ℝ)):=mul_le_mul_of_nonneg_right (by linarith) hgap.le
      _≤_:=by linarith [show 0≤3/(T:ℝ) by positivity]
  have hMk:M≤k:=by
    exact_mod_cast (show (M:ℝ)≤(k:ℝ) by linarith)
  have hMain:∀a≤M, elemWeight C k≤elemWeight C (k-a) ∧
      (1-(a:ℝ)*eta)*elemWeight C (k-a)≤elemWeight C k:=by
    intro a
    induction a with
    | zero =>
      intro _
      simp
    | succ a ih =>
      intro ha
      have haM:a≤M:=Nat.le_of_succ_le ha
      obtain ⟨hA,hB⟩:=ih haM
      let s:=k-(a+1)
      have hidx:s+1=k-a:=by dsimp [s]; omega
      have hslt:s+1≤k:=by omega
      have hslo:harmMass C≤((s+1:ℕ):ℝ):=by
        have hx:((s+1:ℕ):ℝ)+(a:ℝ)=(k:ℝ):=by
          exact_mod_cast (show s+1+a=k by omega)
        have ha':(a:ℝ)≤M:=by exact_mod_cast haM
        linarith
      have hshi:(s:ℝ)≤2*harmMass C:=by
        have hs':(s:ℝ)≤k:=by exact_mod_cast (show s≤k by omega)
        linarith
      have hsval:((s+1:ℕ):ℝ)≤(1+eta)*(harmMass C-3/(T:ℝ)):=
        (show ((s+1:ℕ):ℝ)≤(k:ℝ) by exact_mod_cast hslt).trans hkhi
      have hs0:0≤elemWeight C s:=elemWeight_nonneg _ _
      have hs1:0≤elemWeight C (s+1):=elemWeight_nonneg _ _
      have hmono:elemWeight C (s+1)≤elemWeight C s:=by
        apply le_of_mul_le_mul_left _ (show 0<((s+1:ℕ):ℝ) by positivity)
        calc
          _≤harmMass C*elemWeight C s:=elemWeight_succ_upper C s
          _≤_:=mul_le_mul_of_nonneg_right hslo hs0
      have hratio:elemWeight C s≤(1+eta)*elemWeight C (s+1):=by
        apply le_of_mul_le_mul_left _ hgap
        calc
          _≤((s+1:ℕ):ℝ)*elemWeight C (s+1):=elemWeight_succ_refined hT hh hshi hC
          _≤((1+eta)*(harmMass C-3/(T:ℝ)))*elemWeight C (s+1):=
            mul_le_mul_of_nonneg_right hsval hs1
          _=_:=by ring
      have hstep:(1-eta)*elemWeight C s≤elemWeight C (s+1):=by
        calc
          _≤(1-eta)*((1+eta)*elemWeight C (s+1)):=
            mul_le_mul_of_nonneg_left hratio (by linarith)
          _=(1-eta^2)*elemWeight C (s+1):=by ring
          _≤_:=by
            have h:=mul_le_mul_of_nonneg_right (show 1-eta^2≤1 by nlinarith [sq_nonneg eta]) hs1
            simpa using h
      have haEta: (a:ℝ)*eta≤1/2:=
        (mul_le_mul_of_nonneg_right (show (a:ℝ)≤M by exact_mod_cast haM) he0).trans heMa
      have hn:0≤1-(a:ℝ)*eta:=by linarith
      have hfactor:1-((a+1:ℕ):ℝ)*eta≤(1-(a:ℝ)*eta)*(1-eta):=by
        push_cast
        nlinarith [mul_nonneg (show 0≤(a:ℝ) by positivity) (sq_nonneg eta)]
      change elemWeight C k≤elemWeight C s ∧
        (1-((a+1:ℕ):ℝ)*eta)*elemWeight C s≤elemWeight C k
      refine ⟨hA.trans (by rw [←hidx]; exact hmono),?_⟩
      calc
        _≤((1-(a:ℝ)*eta)*(1-eta))*elemWeight C s:=mul_le_mul_of_nonneg_right hfactor hs0
        _=(1-(a:ℝ)*eta)*((1-eta)*elemWeight C s):=by ring
        _≤(1-(a:ℝ)*eta)*elemWeight C (s+1):=mul_le_mul_of_nonneg_left hstep hn
        _≤elemWeight C k:=by rw [hidx]; exact hB
  intro a ha
  obtain ⟨h1,h2⟩:=hMain a ha
  have haEta:(a:ℝ)*eta≤1/2:=
    (mul_le_mul_of_nonneg_right (show (a:ℝ)≤M by exact_mod_cast ha) he0).trans heMa
  refine ⟨h1,?_⟩
  have h3: (1/2:ℝ)*elemWeight C (k-a)≤elemWeight C k:=
    (mul_le_mul_of_nonneg_right (show (1/2:ℝ)≤1-(a:ℝ)*eta by linarith)
      (elemWeight_nonneg _ _)).trans h2
  linarith

#print axioms ess_universal_elemShift

end
end ESS1967
