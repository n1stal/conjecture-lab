module
public import F12QuantumBasis
@[expose] public section
noncomputable section
open scoped BigOperators Matrix Kronecker
namespace HybridGPT

set_option linter.unnecessarySeqFocus false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unnecessarySimpa false
set_option maxHeartbeats 4000000

abbrev D := Fin 5
abbrev LI := P × D
abbrev BI := LI × LI
abbrev L := Vec LI
abbrev AB := Vec BI

def Circle (z:ℂ) : Prop := Complex.normSq z=1

def gval (z w:ℂ) : Vec D :=
  fun i=> if i=0 then 1 else if i=1 then z.re else if i=2 then z.im else
    if i=3 then w.re else w.im

@[simp] theorem gval_zero (z w:ℂ) : gval z w 0=1 := by simp [gval]
theorem gval_circle (z w:ℂ) (hz: Circle z) (hw:Circle w) :
    gval z w 1^2+gval z w 2^2=1 ∧ gval z w 3^2+gval z w 4^2=1 := by
  simp [Circle,Complex.normSq_apply] at hz hw
  simp [gval]
  constructor <;> nlinarith

def qGen : Set (Vec P) := {x | ∃ u:Ket Q, UnitKet u ∧ x=qcoord u}
def gGen : Set (Vec D) := {x | ∃ z w:ℂ, Circle z ∧ Circle w ∧ x=gval z w}
def lGen : Set L := products qGen gGen
def omegaL : Set L := convexHull ℝ lGen

def jointWord (u:Ket QQ) (z w z' w':ℂ) : AB := fun p =>
  qqcoord u (p.1.1,p.2.1)*gval z w p.1.2*gval z' w' p.2.2

def bGen : Set AB :=
  {a | ∃ (u:Ket QQ) (z w z' w':ℂ), UnitKet u ∧ Circle z ∧ Circle w ∧
    Circle z' ∧ Circle w' ∧ a=jointWord u z w z' w'}
def joint : Set AB := convexHull ℝ bGen

def zeroL : LI := (0,0)
def normL : L →ₗ[ℝ] ℝ := singleL zeroL
def normAB : AB →ₗ[ℝ] ℝ := singleL (zeroL,zeroL)

theorem qGen_norm {a:Vec P} (ha:a∈qGen) : a 0=1 := by
  rcases ha with ⟨u,hu,rfl⟩; simpa [qcoord_zero,UnitKet] using hu

theorem gGen_norm {a:Vec D} (ha:a∈gGen) : a 0=1 := by
  rcases ha with ⟨z,w,hz,hw,rfl⟩; simp

theorem lGen_norm {a:L} (ha:a∈lGen) : normL a=1 := by
  rcases ha with ⟨x,hx,y,hy,rfl⟩
  simp [normL,zeroL,tensor,qGen_norm hx,gGen_norm hy]

theorem bGen_norm {a:AB} (ha:a∈bGen) : normAB a=1 := by
  rcases ha with ⟨u,z,w,z',w',hu,hz,hw,hz',hw',rfl⟩
  simp [normAB,zeroL,jointWord,qqcoord_zero,UnitKet] at hu ⊢
  exact hu

theorem local_norm {a:L} (ha:a∈omegaL) : normL a=1 := by
  have h := hull_linear_bounds lGen normL 1 1 (fun x hx=>by simp [lGen_norm hx]) a ha
  linarith [h.1,h.2]

theorem joint_norm {a:AB} (ha:a∈joint) : normAB a=1 := by
  have h := hull_linear_bounds bGen normAB 1 1 (fun x hx=>by simp [bGen_norm hx]) a ha
  linarith [h.1,h.2]

def ketZp : Ket Q := fun i=>if i=0 then 1 else 0
def ketZm : Ket Q := fun i=>if i=0 then 0 else 1
def rr : ℝ := Real.sqrt (1/2)
def ketXp : Ket Q := fun _=>(rr:ℂ)
def ketYp : Ket Q := fun i=>if i=0 then (rr:ℂ) else Complex.I*(rr:ℂ)

theorem rr_sq : rr^2=1/2 := Real.sq_sqrt (by norm_num)
theorem ketZp_unit : UnitKet ketZp := by
  norm_num [UnitKet,norm2,ketZp,Fin.sum_univ_two]
theorem ketZm_unit : UnitKet ketZm := by
  norm_num [UnitKet,norm2,ketZm,Fin.sum_univ_two]
theorem ketXp_unit : UnitKet ketXp := by
  simp [UnitKet,norm2,ketXp,Fin.sum_univ_two,Complex.normSq_apply]; nlinarith [rr_sq]
theorem ketYp_unit : UnitKet ketYp := by
  simp [UnitKet,norm2,ketYp,Fin.sum_univ_two,Complex.normSq_apply,Complex.mul_re,Complex.mul_im]
  nlinarith [rr_sq]

theorem qZp : qcoord ketZp=fun i=>if i=0 ∨ i=3 then 1 else 0 := by
  ext i
  obtain ⟨h1,h2,h3⟩:=qcoord_components ketZp
  fin_cases i <;> simp [qcoord_zero,ketZp,norm2,Fin.sum_univ_two,h1,h2,h3]
theorem qZm : qcoord ketZm=fun i=>if i=0 then 1 else if i=3 then -1 else 0 := by
  ext i
  obtain ⟨h1,h2,h3⟩:=qcoord_components ketZm
  fin_cases i <;> simp [qcoord_zero,ketZm,norm2,Fin.sum_univ_two,h1,h2,h3]
theorem qXp : qcoord ketXp=fun i=>if i=0 ∨ i=1 then 1 else 0 := by
  ext i
  obtain ⟨h1,h2,h3⟩:=qcoord_components ketXp
  have hn : norm2 ketXp=1:=ketXp_unit
  fin_cases i <;> simp [qcoord_zero,ketXp,hn,h1,h2,h3] <;> nlinarith [rr_sq]
theorem qYp : qcoord ketYp=fun i=>if i=0 ∨ i=2 then 1 else 0 := by
  ext i
  obtain ⟨h1,h2,h3⟩:=qcoord_components ketYp
  have hn : norm2 ketYp=1:=ketYp_unit
  fin_cases i <;> simp [qcoord_zero,ketYp,hn,h1,h2,h3,
    Complex.mul_re,Complex.mul_im,Complex.normSq_apply] <;> nlinarith [rr_sq]

theorem qGen_span : Submodule.span ℝ qGen=⊤ := by
  let S := Submodule.span ℝ qGen
  have a : qcoord ketZp∈S := Submodule.subset_span ⟨ketZp,ketZp_unit,rfl⟩
  have b : qcoord ketZm∈S := Submodule.subset_span ⟨ketZm,ketZm_unit,rfl⟩
  have c : qcoord ketXp∈S := Submodule.subset_span ⟨ketXp,ketXp_unit,rfl⟩
  have d : qcoord ketYp∈S := Submodule.subset_span ⟨ketYp,ketYp_unit,rfl⟩
  have e0 : Pi.single (0:P) (1:ℝ)∈S := by
    have h := S.smul_mem (1/2:ℝ) (S.add_mem a b)
    convert h using 1
    ext i; fin_cases i <;> norm_num [qZp,qZm,Pi.single,Function.update,id_eq]
  have e3 : Pi.single (3:P) (1:ℝ)∈S := by
    have h := S.smul_mem (1/2:ℝ) (S.sub_mem a b)
    convert h using 1
    ext i; fin_cases i <;> norm_num [qZp,qZm,Pi.single,Function.update,id_eq]
  have e1 : Pi.single (1:P) (1:ℝ)∈S := by
    have h := S.sub_mem c e0
    convert h using 1
    ext i; fin_cases i <;> norm_num [qXp,Pi.single,Function.update,id_eq]
  have e2 : Pi.single (2:P) (1:ℝ)∈S := by
    have h := S.sub_mem d e0
    convert h using 1
    ext i; fin_cases i <;> norm_num [qYp,Pi.single,Function.update,id_eq]
  apply span_eq_top_of_singles
  intro i; fin_cases i <;> assumption

theorem circle_one : Circle 1 := by simp [Circle]
theorem circle_neg_one : Circle (-1) := by simp [Circle]
theorem circle_I : Circle Complex.I := by simp [Circle]
theorem circle_neg_I : Circle (-Complex.I) := by simp [Circle]

theorem gGen_span : Submodule.span ℝ gGen=⊤ := by
  let S := Submodule.span ℝ gGen
  have mem (a b:ℂ) (ha:Circle a) (hb:Circle b) : gval a b∈S :=
    Submodule.subset_span ⟨a,b,ha,hb,rfl⟩
  have e0 : Pi.single (0:D) (1:ℝ)∈S := by
    have h := S.smul_mem (1/2:ℝ) (S.add_mem (mem 1 1 circle_one circle_one)
      (mem (-1) (-1) circle_neg_one circle_neg_one))
    convert h using 1
    ext i; fin_cases i <;> norm_num [gval,Pi.single,Function.update,id_eq]
  have e1 : Pi.single (1:D) (1:ℝ)∈S := by
    have h := S.smul_mem (1/2:ℝ) (S.sub_mem (mem 1 1 circle_one circle_one)
      (mem (-1) 1 circle_neg_one circle_one))
    convert h using 1
    ext i; fin_cases i <;> norm_num [gval,Pi.single,Function.update,id_eq]
  have e2 : Pi.single (2:D) (1:ℝ)∈S := by
    have h := S.smul_mem (1/2:ℝ) (S.sub_mem (mem Complex.I 1 circle_I circle_one)
      (mem (-Complex.I) 1 circle_neg_I circle_one))
    convert h using 1
    ext i; fin_cases i <;> norm_num [gval,Pi.single,Function.update,id_eq]
  have e3 : Pi.single (3:D) (1:ℝ)∈S := by
    have h := S.smul_mem (1/2:ℝ) (S.sub_mem (mem 1 1 circle_one circle_one)
      (mem 1 (-1) circle_one circle_neg_one))
    convert h using 1
    ext i; fin_cases i <;> norm_num [gval,Pi.single,Function.update,id_eq]
  have e4 : Pi.single (4:D) (1:ℝ)∈S := by
    have h := S.smul_mem (1/2:ℝ) (S.sub_mem (mem 1 Complex.I circle_one circle_I)
      (mem 1 (-Complex.I) circle_one circle_neg_I))
    convert h using 1
    ext i; fin_cases i <;> norm_num [gval,Pi.single,Function.update,id_eq]
  apply span_eq_top_of_singles
  intro i; fin_cases i <;> assumption

theorem lGen_span : Submodule.span ℝ lGen=⊤ := span_products qGen_span gGen_span

theorem norm_qspatial {a:Vec P} (ha:a∈qGen) :
    a 1^2+a 2^2+a 3^2=1 := by
  rcases ha with ⟨u,hu,rfl⟩; exact qcoord_sphere u hu

theorem norm_gspatial {b:Vec D} (hb:b∈gGen) :
    b 1^2+b 2^2=1 ∧ b 3^2+b 4^2=1 := by
  rcases hb with ⟨z,w,hz,hw,rfl⟩; exact gval_circle z w hz hw

def expose (a:Vec P) (b:Vec D) : L →ₗ[ℝ] ℝ :=
  a 1 • singleL (1,0) + a 2 • singleL (2,0) + a 3 • singleL (3,0) +
  b 1 • singleL (0,1) + b 2 • singleL (0,2) +
  b 3 • singleL (0,3) + b 4 • singleL (0,4)

theorem expose_value {a c:Vec P} {b d:Vec D} (hc:c∈qGen) (hd:d∈gGen) :
    expose a b (tensor c d)=a 1*c 1+a 2*c 2+a 3*c 3+
      b 1*d 1+b 2*d 2+b 3*d 3+b 4*d 4 := by
  simp [expose,tensor,qGen_norm hc,gGen_norm hd]

theorem expose_max {a c:Vec P} {b d:Vec D} (ha:a∈qGen) (hb:b∈gGen)
    (hc:c∈qGen) (hd:d∈gGen) :
    expose a b (tensor c d)≤expose a b (tensor a b) := by
  rw [expose_value hc hd,expose_value ha hb]
  nlinarith [norm_qspatial ha,norm_qspatial hc,(norm_gspatial hb).1,
    (norm_gspatial hb).2,(norm_gspatial hd).1,(norm_gspatial hd).2,
    sq_nonneg (a 1-c 1),sq_nonneg (a 2-c 2),sq_nonneg (a 3-c 3),
    sq_nonneg (b 1-d 1),sq_nonneg (b 2-d 2),sq_nonneg (b 3-d 3),sq_nonneg (b 4-d 4)]

theorem expose_unique {a c:Vec P} {b d:Vec D} (ha:a∈qGen) (hb:b∈gGen)
    (hc:c∈qGen) (hd:d∈gGen)
    (he:expose a b (tensor c d)=expose a b (tensor a b)) :
    tensor c d=tensor a b := by
  rw [expose_value hc hd,expose_value ha hb] at he
  have hz : (a 1-c 1)^2+(a 2-c 2)^2+(a 3-c 3)^2+(b 1-d 1)^2+
    (b 2-d 2)^2+(b 3-d 3)^2+(b 4-d 4)^2=0 := by
    nlinarith [norm_qspatial ha,norm_qspatial hc,(norm_gspatial hb).1,
      (norm_gspatial hb).2,(norm_gspatial hd).1,(norm_gspatial hd).2]
  have hc1 : c 1=a 1 := by
    have hh : (a 1-c 1)^2=0 := by
      linarith [sq_nonneg (a 1-c 1),sq_nonneg (a 2-c 2),sq_nonneg (a 3-c 3),
        sq_nonneg (b 1-d 1),sq_nonneg (b 2-d 2),sq_nonneg (b 3-d 3),sq_nonneg (b 4-d 4)]
    exact (sub_eq_zero.mp (sq_eq_zero_iff.mp hh)).symm
  have hc2 : c 2=a 2 := by
    have hh : (a 2-c 2)^2=0 := by
      linarith [sq_nonneg (a 1-c 1),sq_nonneg (a 2-c 2),sq_nonneg (a 3-c 3),
        sq_nonneg (b 1-d 1),sq_nonneg (b 2-d 2),sq_nonneg (b 3-d 3),sq_nonneg (b 4-d 4)]
    exact (sub_eq_zero.mp (sq_eq_zero_iff.mp hh)).symm
  have hc3 : c 3=a 3 := by
    have hh : (a 3-c 3)^2=0 := by
      linarith [sq_nonneg (a 1-c 1),sq_nonneg (a 2-c 2),sq_nonneg (a 3-c 3),
        sq_nonneg (b 1-d 1),sq_nonneg (b 2-d 2),sq_nonneg (b 3-d 3),sq_nonneg (b 4-d 4)]
    exact (sub_eq_zero.mp (sq_eq_zero_iff.mp hh)).symm
  have hd1 : d 1=b 1 := by
    have hh : (b 1-d 1)^2=0 := by
      linarith [sq_nonneg (a 1-c 1),sq_nonneg (a 2-c 2),sq_nonneg (a 3-c 3),
        sq_nonneg (b 1-d 1),sq_nonneg (b 2-d 2),sq_nonneg (b 3-d 3),sq_nonneg (b 4-d 4)]
    exact (sub_eq_zero.mp (sq_eq_zero_iff.mp hh)).symm
  have hd2 : d 2=b 2 := by
    have hh : (b 2-d 2)^2=0 := by
      linarith [sq_nonneg (a 1-c 1),sq_nonneg (a 2-c 2),sq_nonneg (a 3-c 3),
        sq_nonneg (b 1-d 1),sq_nonneg (b 2-d 2),sq_nonneg (b 3-d 3),sq_nonneg (b 4-d 4)]
    exact (sub_eq_zero.mp (sq_eq_zero_iff.mp hh)).symm
  have hd3 : d 3=b 3 := by
    have hh : (b 3-d 3)^2=0 := by
      linarith [sq_nonneg (a 1-c 1),sq_nonneg (a 2-c 2),sq_nonneg (a 3-c 3),
        sq_nonneg (b 1-d 1),sq_nonneg (b 2-d 2),sq_nonneg (b 3-d 3),sq_nonneg (b 4-d 4)]
    exact (sub_eq_zero.mp (sq_eq_zero_iff.mp hh)).symm
  have hd4 : d 4=b 4 := by
    have hh : (b 4-d 4)^2=0 := by
      linarith [sq_nonneg (a 1-c 1),sq_nonneg (a 2-c 2),sq_nonneg (a 3-c 3),
        sq_nonneg (b 1-d 1),sq_nonneg (b 2-d 2),sq_nonneg (b 3-d 3),sq_nonneg (b 4-d 4)]
    exact (sub_eq_zero.mp (sq_eq_zero_iff.mp hh)).symm
  have hq : c=a := by
    funext i
    fin_cases i <;> simp [qGen_norm hc,qGen_norm ha,hc1,hc2,hc3,id_eq]
  have hg : d=b := by
    funext i
    fin_cases i <;> simp [gGen_norm hd,gGen_norm hb,hd1,hd2,hd3,hd4,id_eq]
  rw [hq,hg]

/-- True pure omegaL states are exactly the displayed pure quantum × circle × circle generators. -/
theorem local_pure : omegaL.extremePoints ℝ=lGen := by
  apply Set.Subset.antisymm extremePoints_convexHull_subset
  intro x hx
  rcases hx with ⟨a,ha,b,hb,rfl⟩
  apply extreme_of_expose lGen (show tensor a b∈lGen from ⟨a,ha,b,hb,rfl⟩) (expose a b)
  · rintro _ ⟨c,hc,d,hd,rfl⟩; exact expose_max ha hb hc hd
  · rintro _ ⟨c,hc,d,hd,rfl⟩ he; exact expose_unique ha hb hc hd he

theorem local_gen_tensor {a b:L} (ha:a∈lGen) (hb:b∈lGen) :
    tensor a b∈bGen := by
  rcases ha with ⟨_,⟨u,hu,rfl⟩,_,⟨z,w,hz,hw,rfl⟩,rfl⟩
  rcases hb with ⟨_,⟨v,hv,rfl⟩,_,⟨z',w',hz',hw',rfl⟩,rfl⟩
  refine ⟨ktensor u v,z,w,z',w',ktensor_unit hu hv,hz,hw,hz',hw',?_⟩
  ext ⟨⟨i,s⟩,⟨j,t⟩⟩
  simp [tensor,jointWord,qcoord_tensor]
  ring

theorem local_products {a b:L} (ha:a∈omegaL) (hb:b∈omegaL) :
    tensor a b∈joint := by
  apply convexHull_mono _ (tensor_hull ha hb)
  rintro _ ⟨x,hx,y,hy,rfl⟩; exact local_gen_tensor hx hy

theorem bGen_span : Submodule.span ℝ bGen=⊤ := by
  have hh : products lGen lGen ⊆ bGen := by
    rintro _ ⟨a,ha,b,hb,rfl⟩; exact local_gen_tensor ha hb
  have h := Submodule.span_mono (R:=ℝ) hh
  rw [span_products lGen_span lGen_span] at h
  exact top_unique h

#print axioms local_pure
#print axioms bGen_span
end HybridGPT
