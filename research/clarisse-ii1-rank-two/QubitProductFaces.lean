module
public import ContactNecessity

@[expose] public section
open Matrix Complex Finset PPTBoundary
open scoped ComplexConjugate BigOperators
namespace QubitCollar
noncomputable section
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
variable {S : Type*} [Fintype S] [DecidableEq S]
abbrev Bob (S : Type*) := Unit ⊕ (Unit ⊕ S)
def bv (h p:ℂ) (k:S→ℂ) : Bob S→ℂ := Sum.elim (fun _=>h) (Sum.elim (fun _=>p) k)
def pair {K:Type*} (u v:K→ℂ) : Fin 2 × K → ℂ := fun ij=>if ij.1=0 then u ij.2 else v ij.2
theorem linf_bv (a b h p:ℂ) (c k:S→ℂ) :
    linf (bv a b c) (bv h p k)=conj a*h+conj b*p+linf c k := by
  simp [linf,dotProduct,bv,Fintype.sum_sum_type,add_assoc]
theorem linf_pair {K:Type*} [Fintype K] [DecidableEq K] (u v:K→ℂ) (x:Fin 2→ℂ) (y:K→ℂ) :
    linf (pair u v) (prodVec x y)=x 0*linf u y+x 1*linf v y := by
  simp only [linf,dotProduct,pair,prodVec,Fintype.sum_prod_type,Fin.sum_univ_two,Finset.mul_sum]
  simp [pair,mul_left_comm]
def qvec (t:ℝ) : Fin 2×Bob S→ℂ :=
  pair (bv 1 0 0) (bv 0 t 0)
def rvec (t β:ℝ) (l:ℂ) (C B:S→ℂ) : Fin 2×Bob S→ℂ :=
  pair (bv 1 (t*l) ((t:ℂ) • C)) (bv ((t:ℂ)^2*l) (t*β) ((t:ℂ) • B))
def common (t β:ℝ) (l:ℂ) (C B:S→ℂ) (x:Fin 2→ℂ) (y:Bob S→ℂ) : Prop :=
  linf (qvec t) (prodVec x y)=0 ∧ linf (rvec t β l C B) (prodVec (star x) y)=0
theorem linf_smul_left (t:ℂ) (x y:S→ℂ) : linf (t • x) y=conj t*linf x y := by
  simp [linf,dotProduct,Finset.mul_sum,mul_assoc]
theorem common_eq (t β:ℝ) (l:ℂ) (C B:S→ℂ) (x:Fin 2→ℂ) (h p:ℂ) (k:S→ℂ) :
    common t β l C B x (bv h p k) ↔
      x 0*h+t*x 1*p=0 ∧
      conj (x 0)*(h+t*conj l*p+t*linf C k)+
      t*conj (x 1)*(β*p+linf B k+t*conj l*h)=0 := by
  simp only [common,qvec,rvec,linf_pair,linf_bv,linf_smul_left]
  have zeroLin : linf (0:S→ℂ) k=0 := by simp [linf]
  simp only [zeroLin,map_one,map_zero,one_mul,zero_mul,add_zero,zero_add,map_mul,
    map_pow, Complex.conj_ofReal,Pi.star_apply,Complex.star_def]
  constructor <;> rintro ⟨h₁,h₂⟩ <;> constructor
  · linear_combination h₁
  · linear_combination h₂
  · linear_combination h₁
  · linear_combination h₂

/-- The affine and polar equations evaluate the actual common product rays in the
original physical kernel faces; they are not proxy positivity conditions. -/
theorem finite_fiber (t β:ℝ) (l z p:ℂ) (C B k:S→ℂ) (ht:t≠0) :
    common t β l C B ![1,z] (bv (-(t:ℂ)*z*p) p k) ↔
    (conj l+(β:ℂ)*conj z-z-(t:ℂ)^2*conj l*(z*conj z))*p+
      linf C k+conj z*linf B k=0 := by
  rw [common_eq]; simp only [Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.head_cons,map_one,one_mul]
  have tz:(t:ℂ)≠0:=by exact_mod_cast ht
  constructor
  · rintro ⟨_,H⟩; apply (mul_eq_zero.mp (show (t:ℂ)*_=0 from by linear_combination H)).resolve_left tz
  · intro H;constructor
    · ring
    · linear_combination (t:ℂ)*H
theorem polar_fiber (t β:ℝ) (l h p:ℂ) (C B k:S→ℂ) (ht:t≠0) :
    common t β l C B ![-(t:ℂ)*p,h] (bv h p k) ↔
    (β:ℂ)*conj h*p-h*conj p+conj h*linf B k-(t:ℂ)*conj p*linf C k+
     (t:ℂ)*conj l*(h*conj h-p*conj p)=0 := by
  rw [common_eq]
  simp only [Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.head_cons,map_mul,map_neg,Complex.conj_ofReal]
  have tz:(t:ℂ)≠0:=by exact_mod_cast ht
  constructor
  · rintro ⟨_,H⟩; apply (mul_eq_zero.mp (show (t:ℂ)*_=0 from by linear_combination H)).resolve_left tz
  · intro H;constructor
    · ring
    · linear_combination (t:ℂ)*H
#print axioms finite_fiber
#print axioms polar_fiber
end
end QubitCollar
