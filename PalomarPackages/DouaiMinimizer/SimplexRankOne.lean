module
public import DouaiUniform

@[expose] public section

open Matrix MeasureTheory Set Finset Filter DouaiStellar DouaiBarycentric Polynomial
open scoped Topology Pointwise
namespace DouaiSharp
def supportMean {n:ℕ} (A:Finset (Fin n→ℤ)) (b h:(Fin n→ℤ)→ℝ):ℝ:=∑i∈A,b i*h i
/-- Each support change of a simplex is a translation and a dilation. -/
def SimplexSupportLaw {n:ℕ} (A:Finset (Fin n→ℤ)) (b:(Fin n→ℤ)→ℝ):Prop:=
  (∑i∈A,b i)=1 ∧ ∀h:(Fin n→ℤ)→ℝ,∃w:Fin n→ℝ,∀i∈A,h i=supportMean A b h+dotProduct (castVec i) w
theorem mean_update {n:ℕ} (A:Finset (Fin n→ℤ)) (b h:(Fin n→ℤ)→ℝ) (u:Fin n→ℤ) (hu:u∈A) (z:ℝ):
    supportMean A b (Function.update h u z)=supportMean A b h+b u*(z-h u):=by
  classical
  unfold supportMean
  rw [←add_sum_erase _ _ hu,←add_sum_erase _ (fun i=>b i*h i) hu,Function.update_self]
  rw [sum_congr rfl (fun j hj=>congrArg (fun r=>b j*r) (Function.update_of_ne (mem_erase.mp hj).1 z h))]
  ring
theorem simplex_volume_polynomial {n:ℕ} (A:Finset (Fin n→ℤ)) (b:(Fin n→ℤ)→ℝ) (law:SimplexSupportLaw A b)
    (h:(Fin n→ℤ)→ℝ) (hp:0<supportMean A b h):
    HVolume A h=(supportMean A b h)^n*HVolume A (fun _=>1):=by
  obtain ⟨w,rep⟩:=law.2 h
  calc
    _=HVolume A (fun i=>supportMean A b h+dotProduct (castVec i) w):=volume_depends A rep
    _=HVolume A (fun _=>supportMean A b h):=volume_translate A _ w
    _=_:=by simpa using volume_dilate A (fun _=>1) _ hp

theorem simplex_grad {n:ℕ} (A:Finset (Fin (n+1)→ℤ)) (b:(Fin (n+1)→ℤ)→ℝ) (law:SimplexSupportLaw A b)
    (h:(Fin (n+1)→ℤ)→ℝ) (hp:0<supportMean A b h) (u:Fin (n+1)→ℤ) (hu:u∈A):
    gradEntry A u h=(n+1:ℕ)*(supportMean A b h)^n*b u*HVolume A (fun _=>1):=by
  classical
  let L:=supportMean A b h
  let V:=HVolume A (fun _=>1)
  let c:=fun z:ℝ=>L+b u*(z-h u)
  have hc:HasDerivAt c (b u) (h u):=by
    simpa [c] using (((hasDerivAt_id (h u)).sub_const (h u)).const_mul (b u)).const_add L
  have pos:∀ᶠz in 𝓝 (h u),0<c z:=hc.continuousAt.eventually_const_lt (by simpa [c,L] using hp)
  have HE:(fun z=>HVolume A (Function.update h u z))=ᶠ[𝓝 (h u)](fun z=>(c z)^(n+1)*V):=by
    filter_upwards [pos] with z hz
    rw [simplex_volume_polynomial A b law _ (by rw [mean_update A b h u hu z];exact hz),mean_update A b h u hu z]
  have HD:=((hc.pow (n+1)).mul_const V).congr_of_eventuallyEq HE
  unfold gradEntry;rw [HD.deriv];simp [c,L,V]
theorem simplex_zero_one {n:ℕ} (A:Finset (Fin n→ℤ)) (b:(Fin n→ℤ)→ℝ) (law:SimplexSupportLaw A b):
    supportMean A b (fun _=>1)=1:=by simpa [supportMean] using law.1
theorem simplex_sec {n:ℕ} (A:Finset (Fin (n+2)→ℤ)) (b:(Fin (n+2)→ℤ)→ℝ) (law:SimplexSupportLaw A b)
    (u v:Fin (n+2)→ℤ) (hu:u∈A) (hv:v∈A):
    secEntry A u v (fun _=>1)=((n+2:ℕ)*(n+1:ℕ))*b u*b v*HVolume A (fun _=>1):=by
  let h:(Fin (n+2)→ℤ)→ℝ:=fun _=>1
  let c:=fun z:ℝ=>1+b v*(z-1)
  let V:=HVolume A (fun _=>1)
  have cm:∀z, supportMean A b (Function.update h v z)=c z:=by
    intro z;rw [mean_update A b h v hv,simplex_zero_one A b law]
  have dc:HasDerivAt c (b v) 1:=by simpa [c] using (((hasDerivAt_id (1:ℝ)).sub_const 1).const_mul (b v)).const_add 1
  have pos:∀ᶠz in 𝓝 (1:ℝ),0<c z:=dc.continuousAt.eventually_const_lt (by norm_num [c])
  have eq:(fun z=>gradEntry A u (Function.update h v z))=ᶠ[𝓝 (1:ℝ)] (fun z=>(n+2:ℕ)*(c z)^(n+1)*b u*V):=by
    filter_upwards [pos] with z hz
    rw [simplex_grad A b law _ (by rw [cm];exact hz) u hu,cm]
  have D:=(((((dc.pow (n+1)).const_mul ((n+2:ℕ):ℝ)).mul_const (b u)).mul_const V)).congr_of_eventuallyEq eq
  change deriv (fun z=>gradEntry A u (Function.update h v z)) 1=_
  rw [D.deriv];simp only [c,V,sub_self,mul_zero,add_zero,one_pow,mul_one];push_cast;ring
theorem simplex_matrix_offdiag {n:ℕ} (A:Finset (Fin (n+2)→ℤ)) (b:(Fin (n+2)→ℤ)→ℝ)
    (hc:IsCompact (bodyOn A)) (law:SimplexSupportLaw A b) {u v:Fin (n+2)→ℤ} (hu:u∈A) (hv:v∈A) (ne:u≠v):
    ridgeMatrix A u v=b u*b v:=by
  have vp:=volume_base_pos A hc
  unfold ridgeMatrix hessianEntry;rw [ite_eq_right (Ne.symm ne),simplex_sec A b law u v hu hv]
  unfold ridgeScale areaScale;field_simp
end DouaiSharp
#print axioms DouaiSharp.simplex_matrix_offdiag
