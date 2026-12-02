module
public import LatticeLength
public import Mathlib.LinearAlgebra.FreeModule.PID
public import Mathlib.RingTheory.PrincipalIdealDomain
public import Mathlib.Algebra.EuclideanDomain.Int
public import Mathlib.LinearAlgebra.Dimension.Constructions

@[expose] public section

open Finset
namespace DouaiSharp
/-- Finite Bézout with signed coordinates, normalized to the exact edge-length
convention used by the sharp bound. -/
theorem dot_bezout {n:ℕ} (u:Fin n→ℤ) (A:Finset (Fin n)) :
    ∃v:Fin n→ℤ,dotProduct u v=(A.gcd (fun i=>(u i).natAbs):ℕ) := by
  induction A using Finset.induction_on with
  | empty => exact ⟨0,by simp⟩
  | @insert i A hi ih =>
    obtain ⟨v,hv⟩:=ih
    let d:ℤ:= (A.gcd (fun i=>(u i).natAbs):ℕ)
    let a:ℤ:=(u i).gcdA d
    let b:ℤ:=(u i).gcdB d
    refine ⟨a • Pi.single i 1 + b • v,?_⟩
    rw [dotProduct_add,dotProduct_smul,dotProduct_smul,dotProduct_single_one,hv]
    have eq:=Int.gcd_eq_gcd_ab (u i) d
    rw [gcd_insert]
    have ed:(u i).gcd d = Nat.gcd (u i).natAbs (A.gcd (fun i=>(u i).natAbs)):=rfl
    rw [ed] at eq
    change a*u i + b*d= _
    dsimp only [a,b];rw [mul_comm _ (u i),mul_comm _ d];exact eq.symm

/-- Two facets meeting at an integral point of height one split off two
saturated integral coordinates.  If L is their dual edge length, the original
two support heights are (s,s-L*t) in these coordinates. -/
theorem ridge_split_coordinates {n:ℕ} (u v w:Fin n→ℤ) (hne:u≠v)
    (hu:dotProduct u w=1) (hv:dotProduct v w=1) :
    ∃z e:Fin n→ℤ,
      u-v=(latticeLength u v:ℤ) • z ∧ dotProduct z w=0 ∧
      dotProduct u e=0 ∧ dotProduct z e=1 := by
  classical
  let L:ℤ:=latticeLength u v
  have hL:L≠0:=by dsimp only [L];exact_mod_cast (length_pos hne).ne'
  let z:=fun k=>(u k-v k)/L
  have hz:u-v=L • z:=by
    ext k
    have d:L∣u k-v k:=Int.natCast_dvd.mpr (Finset.gcd_dvd (mem_univ k))
    change u k-v k=L*((u k-v k)/L)
    rw [mul_comm,Int.ediv_mul_cancel d]
  obtain ⟨b,hb⟩:=dot_bezout (u-v) univ
  change dotProduct (u-v) b=L at hb
  have zw:dotProduct z w=0:=by
    have h:dotProduct (u-v) w=0:=by rw [sub_dotProduct,hu,hv,sub_self]
    rw [hz,smul_dotProduct,smul_eq_mul] at h;exact (mul_eq_zero.mp h).resolve_left hL
  have zb:dotProduct z b=1:=by
    rw [hz,smul_dotProduct,smul_eq_mul] at hb
    exact (mul_left_cancel₀ hL) (hb.trans (mul_one L).symm)
  refine ⟨z,b-(dotProduct u b) • w,hz,zw,?_,?_⟩
  · rw [dotProduct_sub,dotProduct_smul,hu,smul_eq_mul,mul_one,sub_self]
  · rw [dotProduct_sub,dotProduct_smul,zw,zb,smul_eq_mul,mul_zero,sub_zero]

/-- Explicit unimodular splitting associated to two split integral support
coordinates.  The last factor is the saturated common tangent lattice. -/
noncomputable def splitKerEquiv {E F:Type*} [AddCommGroup E] [AddCommGroup F]
    (f:E→ₗ[ℤ]F) (s:F→ₗ[ℤ]E) (hs:∀b,f (s b)=b) :
    E ≃ₗ[ℤ] F × LinearMap.ker f where
  toFun x:=(f x,⟨x-s (f x),by change f (x-s (f x))=0;rw [map_sub,hs,sub_self]⟩)
  invFun x:=s x.1+x.2.1
  left_inv x:=by simp
  right_inv x:=by
    rcases x with ⟨a,⟨b,hb⟩⟩;change f b=0 at hb
    ext <;> simp [map_add,hs,hb]
  map_add' x y:=by ext <;> simp [map_add] <;> abel
  map_smul' t x:=by ext <;> simp [zsmul_sub]
theorem exists_ridge_lattice_chart {n:ℕ} (u v w:Fin n→ℤ) (hne:u≠v)
    (hu:dotProduct u w=1) (hv:dotProduct v w=1) :
    ∃ (z:Fin n→ℤ) (f:(Fin n→ℤ)→ₗ[ℤ](ℤ×ℤ))
        (e:(Fin n→ℤ)≃ₗ[ℤ](ℤ×ℤ)×LinearMap.ker f),
      (∀x,f x=(dotProduct u x,dotProduct z x)) ∧
      (∀x,(e x).1=f x) ∧ (∀x,dotProduct v x=(e x).1.1-(latticeLength u v:ℤ)*(e x).1.2) := by
  obtain ⟨z,k,hz,zw,uk,zk⟩:=ridge_split_coordinates u v w hne hu hv
  let f:=(dotProductBilin ℤ ℤ u).prod (dotProductBilin ℤ ℤ z)
  let s: (ℤ×ℤ)→ₗ[ℤ](Fin n→ℤ):= (LinearMap.toSpanSingleton ℤ _ w).coprod (LinearMap.toSpanSingleton ℤ _ k)
  have hs:∀b,f (s b)=b:=by
    rintro ⟨a,b⟩
    change (dotProduct u (a • w + b • k),dotProduct z (a • w + b • k))=(a,b)
    rw [dotProduct_add,dotProduct_add,dotProduct_smul,dotProduct_smul,dotProduct_smul,dotProduct_smul,hu,zw,uk,zk]
    simp
  refine ⟨z,f,splitKerEquiv f s hs,fun _=>rfl,fun _=>rfl,?_⟩
  intro x;change dotProduct v x=dotProduct u x-(latticeLength u v:ℤ)*dotProduct z x
  have H:=congrArg (fun t=>dotProduct t x) hz
  simp only [sub_dotProduct,smul_dotProduct,smul_eq_mul] at H;linarith

/-- Genuine full-rank integral chart: no determinant, saturation, or choice of
basis is assumed. The residual coordinates parametrize the joint kernel with
its complete lattice, and the original heights become s and s-Lt. -/
theorem exists_ridge_unimodular_chart {n:ℕ} (u v w:Fin (n+2)→ℤ) (hne:u≠v)
    (hu:dotProduct u w=1) (hv:dotProduct v w=1) :
    ∃ e:(Fin (n+2)→ℤ)≃ₗ[ℤ] ℤ×(ℤ×(Fin n→ℤ)),∀x,
      (e x).1=dotProduct u x ∧ dotProduct v x=(e x).1-(latticeLength u v:ℤ)*(e x).2.1 := by
  obtain ⟨z,f,e,hf,he,hh⟩:=exists_ridge_lattice_chart u v w hne hu hv
  have rank:=e.finrank_eq
  simp only [Module.finrank_pi,Fintype.card_fin,Module.finrank_prod,Module.finrank_self] at rank
  have hr:Module.finrank ℤ (LinearMap.ker f)=n:=by omega
  let c:=(Module.finBasisOfFinrankEq ℤ (LinearMap.ker f) hr).equivFun
  let g:= e.trans (((LinearEquiv.refl ℤ (ℤ×ℤ)).prodCongr c).trans (LinearEquiv.prodAssoc ℤ ℤ ℤ (Fin n→ℤ)))
  refine ⟨g,fun x=>?_⟩
  have fst:=congrArg Prod.fst ((he x).trans (hf x))
  exact ⟨fst,hh x⟩
end DouaiSharp
#print axioms DouaiSharp.exists_ridge_unimodular_chart
#print axioms DouaiSharp.exists_ridge_lattice_chart
#print axioms DouaiSharp.ridge_split_coordinates
