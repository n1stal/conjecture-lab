module
public import ChartPolar

@[expose] public section
open Matrix Finset Complex
open scoped Topology ComplexOrder ComplexConjugate BigOperators
namespace PPTBoundary
noncomputable section
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
variable {A B : Type*} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]

def colForm (q:A×B→ℂ) (j:B) (x:A→ℂ) : ℂ := ∑ i, conj (q (i,j))*x i
def contraction (q:A×B→ℂ) (x:A→ℂ) (y:B→ℂ) : ℂ := ∑j,colForm q j x*y j
def prodVec (x:A→ℂ) (y:B→ℂ) : A×B→ℂ := fun p=>x p.1*y p.2
def chart (q:A×B→ℂ) (j:B) (x:A→ℂ) (y:B→ℂ) : A×B→ℂ :=
  prodVec x (colForm q j x • y - contraction q x y • Pi.single j 1)

theorem linf_prodVec (q:A×B→ℂ) (x:A→ℂ) (y:B→ℂ) :
    linf q (prodVec x y)=contraction q x y := by
  simp only [linf,dotProduct,star_apply,star_def,prodVec,contraction,colForm,Fintype.sum_prod_type,
    Finset.sum_mul]; rw [Finset.sum_comm]; simp only [mul_assoc]; rfl
theorem colForm_add (q:A×B→ℂ) (j:B) (x y:A→ℂ) :
    colForm q j (x+y)=colForm q j x+colForm q j y := by simp [colForm,mul_add,sum_add_distrib]
theorem colForm_sub (q:A×B→ℂ) (j:B) (x y:A→ℂ) :
    colForm q j (x-y)=colForm q j x-colForm q j y := by simp [colForm,mul_sub,sum_sub_distrib]
theorem colForm_smul (q:A×B→ℂ) (j:B) (c:ℂ) (x:A→ℂ) :
    colForm q j (c • x)=c*colForm q j x := by
  simp only [colForm,Pi.smul_apply,smul_eq_mul,mul_left_comm (conj _),Finset.mul_sum]
theorem colForm_std (q:A×B→ℂ) (i:A) (j:B) :
    colForm q j (Pi.single i 1)=conj (q (i,j)) := by simp [colForm,Pi.single_apply]
theorem contraction_single (q:A×B→ℂ) (x:A→ℂ) (j:B) :
    contraction q x (Pi.single j 1)=colForm q j x := by simp [contraction,Pi.single_apply]
theorem contraction_sub (q:A×B→ℂ) (x:A→ℂ) (y v:B→ℂ) :
    contraction q x (y-v)=contraction q x y-contraction q x v := by
  simp [contraction,mul_sub,sum_sub_distrib]
theorem contraction_smul (q:A×B→ℂ) (x:A→ℂ) (c:ℂ) (y:B→ℂ) :
    contraction q x (c • y)=c*contraction q x y := by
  simp only [contraction,Pi.smul_apply,smul_eq_mul,mul_left_comm (colForm _ _ _),Finset.mul_sum]
theorem chart_orthogonal (q:A×B→ℂ) (j:B) (x:A→ℂ) (y:B→ℂ) :
    linf q (chart q j x y)=0 := by
  rw [chart,linf_prodVec,contraction_sub,contraction_smul,contraction_smul,contraction_single]; ring
theorem chart_eq_regular (q:A×B→ℂ) (j:B) (x:A→ℂ) (y:B→ℂ) (ho:contraction q x y=0) :
    chart q j x y=colForm q j x • prodVec x y := by
  ext p; simp [chart,prodVec,ho]; ring

theorem chart_poly {q:A×B→ℂ} (j:B) {x:ℂ→A→ℂ} {y:ℂ→B→ℂ}
    (px:∀i,PolyLine (fun z=>x z i)) (py:∀a,PolyLine (fun z=>y z a)) (p:A×B) :
    PolyLine (fun z=>chart q j (x z) (y z) p) := by
  have fc (b:B) : PolyLine (fun z=>colForm q b (x z)) :=
    pl_sum (fun i => pl_mul (pl_const _) (px i))
  have ct : PolyLine (fun z=>contraction q (x z) (y z)) :=
    pl_sum (fun b => pl_mul (fc b) (py b))
  exact pl_mul (px p.1) (pl_sub (pl_mul (fc j) (py p.2)) (pl_mul ct (pl_const _)))

theorem chart_polar {q:A×B→ℂ} {H:Matrix (A×B) (A×B) ℂ} (j:B)
    (h:∀ x y,ses H (chart q j x y) (chart q j x y)=0) (x u:A→ℂ) (y v:B→ℂ) :
    ses H (chart q j x y) (chart q j u v)=0 := by
  let xx : ℂ→A→ℂ := fun z=>x+z • (u-x)
  let yy : ℂ→B→ℂ := fun z=>y+z • (v-y)
  have hz:=mixed_polarization H (fun z=>chart q j (xx z) (yy z))
    (chart_poly j (fun i=>pl_add (pl_const (x i)) (pl_mul pl_id (pl_const _)))
      (fun b=>pl_add (pl_const (y b)) (pl_mul pl_id (pl_const _)))) (fun z=>h _ _) 0 1
  simpa [xx,yy] using hz
end
end PPTBoundary
