module
public import MonotoneActual
public import Mathlib.Data.Nat.Factorial.Basic
@[expose] public section
open Finset Set DouaiStellar DouaiStar DouaiBarycentric
namespace DouaiSharp
theorem scaled_value_nat {k B:ℕ} (P:ReflexiveHV (Dim k))(h:massZ (ehrhartStar P)≤(B:ℤ)):
    ∃a:ℕ, (a:ℝ)=12*((B.factorial:ℕ):ℝ)*varianceExcess P:=by
  let H:=ehrhartStar P
  obtain ⟨W,_,_,_,_,vpos,repr⟩:=integral_data P H (ehrhartStar_spec P)
  let v:ℕ:=(massZ H).toNat
  have eq:(v:ℤ)=massZ H:=Int.toNat_of_nonneg vpos.le
  have vp:0<v:=by exact_mod_cast (eq ▸ vpos : (0:ℤ)<v)
  have vb:v≤B:=by exact_mod_cast (eq ▸ h : (v:ℤ)≤B)
  obtain ⟨z,hz⟩:=Nat.dvd_factorial vp vb
  have repr':(W:ℝ)/(massZ H:ℝ)=12*varianceExcess P:=by simpa [varianceExcess,H,Dim,Coord,Fintype.card_sum] using repr
  have vpos':0<(massZ H:ℝ):=by exact_mod_cast vpos
  have pos:0<varianceExcess P:=(by linarith [sharpConstant_decimal.1]:0<sharpConstant).trans (excess_dim_succ P)
  let q:ℤ:=W*(z:ℤ)
  have qr:(q:ℝ)=12*(B.factorial:ℝ)*varianceExcess P:=by
    have HZ: (B.factorial:ℝ)=(massZ H:ℝ)*(z:ℝ):=by rw [←eq];exact_mod_cast hz
    rw [HZ];dsimp [q];push_cast 
    have H1:=(div_eq_iff vpos'.ne').mp repr'
    rw [H1];ring
  have qpos:0≤q:=by
    have r:0≤(q:ℝ):=by rw [qr];positivity
    exact_mod_cast r
  exact ⟨q.toNat,by exact (show ((q.toNat:ℕ):ℝ)=(q:ℝ) by exact_mod_cast Int.toNat_of_nonneg qpos).trans qr⟩
theorem lattice_inf_attained {A:Set ℝ} (hA:A.Nonempty)(D:ℕ)(dpos:0<D)
    (h:∀r∈A,∃a:ℕ, (a:ℝ)=(D:ℝ)*r) : sInf A∈A ∧ ∃ q:ℚ,(q:ℝ)=sInf A:=by
  classical
  let pred:=fun a:ℕ=>∃r∈A,(a:ℝ)=(D:ℝ)*r
  have E:∃a,pred a:=by obtain ⟨r,hr⟩:=hA;obtain ⟨a,ha⟩:=h r hr;exact ⟨a,r,hr,ha⟩
  let a:=Nat.find E
  obtain ⟨r,hr,ha⟩:pred a:=Nat.find_spec E
  have Dpos:0<(D:ℝ):=by exact_mod_cast dpos
  have least:IsLeast A r:=by
    refine ⟨hr,?_⟩
    intro x hx
    obtain ⟨b,hb⟩:=h x hx
    have hab:a≤b:=Nat.find_min' E (show pred b from ⟨x,hx,hb⟩)
    have H:(a:ℝ)≤b:=by exact_mod_cast hab
    rw [ha,hb] at H
    exact le_of_mul_le_mul_left H Dpos
  rw [least.csInf_eq]
  refine ⟨hr,(a:ℚ)/(D:ℚ),?_⟩
  push_cast;apply (div_eq_iff Dpos.ne').mpr;linarith
theorem dim_attain_if_bound {k:ℕ}(B:ℕ)(bound:∀P:ReflexiveHV (Dim k),massZ (ehrhartStar P)≤(B:ℤ)):
  sInf (dimensionalValues k)∈dimensionalValues k ∧ ∃q:ℚ,(q:ℝ)=sInf (dimensionalValues k):=by
  apply lattice_inf_attained ⟨_,sylvester_mem_dimensional k⟩ (12*B.factorial) (by positivity)
  rintro r ⟨P,rfl⟩
  simpa using scaled_value_nat P (bound P)
end DouaiSharp
#print axioms DouaiSharp.dim_attain_if_bound
