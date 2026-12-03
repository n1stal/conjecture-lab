module
public import QubitEllipsoid
public import QubitCoreSplit

@[expose] public section
open Matrix Complex Finset PPTBoundary
open scoped BigOperators ComplexConjugate ComplexOrder
namespace QubitCollar
noncomputable section
set_option maxHeartbeats 400000
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
variable {A B J:Type*}[Fintype A][Fintype B][Fintype J][DecidableEq A][DecidableEq B][DecidableEq J]
theorem sep_smul (t:ℝ) (ht:0≤t) {X:Matrix (A×B) (A×B) ℂ} (h:Separable X):Separable (t • X):=by
  obtain ⟨n,w,x,y,hw,rfl⟩:=h
  refine ⟨n,fun j=>t*w j,x,y,fun j=>mul_nonneg ht (hw j),?_⟩
  simp [Finset.smul_sum,smul_smul]
theorem sep_combo (p:ℝ) (hp:0≤p) (hp':p≤1) {X Y:Matrix (A×B) (A×B) ℂ}
 (h:Separable X) (g:Separable Y):Separable (p •X+(1-p) •Y):=
   two_sep_add (sep_smul p hp h) (sep_smul (1-p) (sub_nonneg.mpr hp') g)
theorem real_radial_endpoints (a b c y:ℝ) (ha:0<a) (hc:c<0) (hy:a*y^2+b*y+c≤0):
   ∃u v p:ℝ,u<0 ∧ 0<v ∧ 0≤p ∧ p≤1 ∧ y=p*u+(1-p)*v ∧
     a*u^2+b*u+c=0 ∧ a*v^2+b*v+c=0:=by
  let d:=Real.sqrt (b^2-4*a*c)
  have hd:d^2=b^2-4*a*c:=Real.sq_sqrt (by nlinarith [mul_neg_of_pos_of_neg ha hc,sq_nonneg b])
  have hp:0≤d:=Real.sqrt_nonneg _
  have db:b<d:=by nlinarith [mul_neg_of_pos_of_neg ha hc,sq_nonneg (d-b)]
  have hd':-b<d:=by nlinarith [mul_neg_of_pos_of_neg ha hc,sq_nonneg (d+b)]
  let u:=(-b-d)/(2*a)
  let v:=(-b+d)/(2*a)
  have h1:u<0:=div_neg_of_neg_of_pos (by linarith) (by positivity)
  have h2:0<v:=div_pos (by linarith) (by positivity)
  have h3:a*u^2+b*u+c=0:=by dsimp [u];field_simp;linear_combination hd
  have h4:a*v^2+b*v+c=0:=by dsimp [v];field_simp;linear_combination hd
  have hs:u+v= -b/a:=by dsimp [u,v];field_simp;ring
  have hprod:a*u*v=c:=by dsimp [u,v];field_simp;linear_combination -hd
  have fac:a*(y-u)*(y-v)=a*y^2+b*y+c:=by have hh:=eq_div_iff ha.ne' |>.mp hs;linear_combination -y*hh+hprod
  have lo:u≤y:=by
    by_contra! h
    have z:=mul_pos ha (mul_pos_of_neg_of_neg (sub_neg.mpr h) (sub_neg.mpr (by linarith : y<v)))
    rw [←mul_assoc,fac] at z;linarith
  have hi:y≤v:=by
    by_contra! h
    have z:=mul_pos ha (mul_pos (sub_pos.mpr (by linarith : u<y)) (sub_pos.mpr h))
    rw [←mul_assoc,fac] at z;linarith
  let p:=(v-y)/(v-u)
  have den:0<v-u:=by linarith
  refine ⟨u,v,p,h1,h2,div_nonneg (by linarith) den.le,(div_le_one den).mpr (by linarith),?_,h3,h4⟩
  dsimp [p];field_simp;ring
def radialState (a v:Matrix J Unit ℂ) (T D:Matrix J J ℂ) (t y:ℝ):=
  qm (aMat a T D t) (bMat a (y •v) T t)
theorem radial_affine (a v:Matrix J Unit ℂ) (T D:Matrix J J ℂ) (t u w p:ℝ):
   radialState a v T D t (p*u+(1-p)*w)= p •radialState a v T D t u+(1-p) •radialState a v T D t w:=by
  ext ⟨i,k⟩ ⟨j,l⟩
  fin_cases i <;> fin_cases j <;> cases k <;> cases l <;>
    simp [radialState,qm,qEquiv,aMat,bMat,Matrix.conjTranspose_apply,Complex.real_smul,Matrix.one_apply] <;> ring
  split_ifs <;> ring
/-- Interior entanglement survives at a genuine root of the radial ellipsoid:
the matrices and separability are physical. No convex extremality is assumed. -/
theorem radial_nonsep_on_root (a v:Matrix J Unit ℂ) (T D:Matrix J J ℂ) (t y A B C:ℝ)
    (hA:0<A) (hC:C<0) (hy:A*y^2+B*y+C≤0) (hX:¬Separable (radialState a v T D t y)):
    ∃z:ℝ,A*z^2+B*z+C=0 ∧ ¬Separable (radialState a v T D t z):=by
  obtain ⟨u,w,p,_,_,hp,hp',he,hu,hw⟩:=real_radial_endpoints A B C y hA hC hy
  by_cases h:Separable (radialState a v T D t u)
  · refine ⟨w,hw,?_⟩;intro g;apply hX;rw [he,radial_affine];exact sep_combo p hp hp' h g
  · exact ⟨u,hu,h⟩
#print axioms radial_nonsep_on_root
end
end QubitCollar
