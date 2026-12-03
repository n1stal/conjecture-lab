import Spectral
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
open Matrix Finset Filter Set
open scoped BigOperators ComplexConjugate ComplexOrder Topology
namespace SpinEntropy
noncomputable section
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

abbrev Q2 := Matrix Bool Bool ℂ

def qubitUnitary (U : Q2) : Prop := Uᴴ*U=1 ∧ U*Uᴴ=1

/-- Any two real Bloch vectors have a common real unit perpendicular direction. -/
theorem perpendicular_two (V : Bool → Fin 3 → ℝ) :
    ∃ r : Fin 3→ℝ, (∑ j,r j^2=1) ∧ ∀ b, ∑ j,V b j * r j=0 := by
  let L : (Fin 3→ℝ) →ₗ[ℝ] (Bool→ℝ) :=
    { toFun := fun r b => ∑ j,V b j * r j
      map_add' := by intro x y; ext b; simp [mul_add,Finset.sum_add_distrib]
      map_smul' := by
        intro c x; ext b
        simp only [Pi.smul_apply,smul_eq_mul,RingHom.id_apply,Finset.mul_sum]
        congr 1; ext j; ring }
  have hn : ∃ x : Fin 3→ℝ, x≠0 ∧ L x=0 := by
    by_contra h
    push Not at h
    have hinj : Function.Injective L := by
      intro x y hxy
      exact sub_eq_zero.mp (by
        by_contra hn'
        exact h (x-y) hn' (by rw [map_sub,hxy,sub_self]))
    have hdim := LinearMap.finrank_le_finrank_of_injective hinj
    simp [Module.finrank_pi] at hdim
  obtain ⟨x,hx,hL⟩ := hn
  let d : ℝ := Real.sqrt (∑ j,x j^2)
  have hsum : 0 < ∑ j,x j^2 := by
    have hnon : 0≤∑ j,x j^2 := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
    by_contra hn'
    push Not at hn'
    have heq : (∑ j,x j^2)=0 := le_antisymm hn' hnon
    have he (j : Fin 3) : x j^2=0 :=
      le_antisymm (heq ▸ (Finset.single_le_sum (f:=fun j => x j^2)
        (fun _ _ => sq_nonneg _) (Finset.mem_univ j))) (sq_nonneg _)
    apply hx
    ext j
    exact sq_eq_zero_iff.mp (he j)
  have hd : 0<d := Real.sqrt_pos.2 hsum
  have hds : d^2=∑ j,x j^2 := Real.sq_sqrt hsum.le
  refine ⟨fun j => x j / d, ?_, ?_⟩
  · simp only [div_pow,← Finset.sum_div,← hds]
    exact div_self (pow_ne_zero _ hd.ne')
  · intro b
    have he := congrArg (fun u : Bool→ℝ => u b) hL
    change (∑ j,V b j*x j)=0 at he
    simp only [← mul_div_assoc,← Finset.sum_div,he,zero_div]

/-- Explicit SU(2) matrix whose first row has Bloch coordinates x,y,z. -/
def su2row (u v : ℂ) : Q2 := fun b c =>
  match b,c with
  | false,false => u
  | false,true => v
  | true,false => -conj v
  | true,true => conj u

theorem su2row_unitary (u v : ℂ) (h : Complex.normSq u+Complex.normSq v=1) :
    qubitUnitary (su2row u v) := by
  unfold qubitUnitary
  constructor <;> ext b c <;> cases b <;> cases c <;>
    simp [Matrix.mul_apply,Matrix.conjTranspose_apply,Fintype.sum_bool,su2row,
      Matrix.one_apply,Complex.ext_iff,Complex.mul_re,Complex.mul_im,
      Complex.normSq_apply] at h ⊢ <;> constructor <;> nlinarith

theorem row_from_sphere (x y z : ℝ) (h : x^2+y^2+z^2=1) :
    ∃ u v : ℂ, Complex.normSq u=(1+z)/2 ∧ Complex.normSq v=(1-z)/2 ∧
      (conj u*v).re=x/2 ∧ (conj u*v).im=y/2 := by
  have hz : -1≤z ∧ z≤1 := by constructor <;> nlinarith [sq_nonneg x,sq_nonneg y]
  by_cases he : z=(-1)
  · have hxy : x=0 ∧ y=0 := by rw [he] at h; constructor <;> nlinarith [sq_nonneg x,sq_nonneg y]
    refine ⟨0,1,?_⟩
    simp [he,hxy.1,hxy.2,Complex.normSq_apply]
  · let a := Real.sqrt ((1+z)/2)
    have ha : 0<a := by apply Real.sqrt_pos.2; linarith [lt_of_le_of_ne hz.1 (Ne.symm he)]
    have has : a^2=(1+z)/2 := Real.sq_sqrt (by linarith [hz.1])
    let u : ℂ := (a:ℂ)
    let v : ℂ := ⟨x/(2*a),y/(2*a)⟩
    refine ⟨u,v,?_,?_,?_,?_⟩
    · simp [u,Complex.normSq_apply,← pow_two,has]
    · change (x/(2*a))*(x/(2*a))+(y/(2*a))*(y/(2*a))=(1-z)/2
      field_simp
      nlinarith [has, h, congrArg (fun t : ℝ => t*z) has]
    · simp [u,v,Complex.mul_re]
      field_simp
    · simp [u,v,Complex.mul_im]
      field_simp

variable {d : Type*} [Fintype d]

def massV (f : d→ℂ) : ℝ := ∑ j,Complex.normSq (f j)

def mass2 (A : Bool→d→ℂ) : ℝ := ∑ b,massV (A b)

def rowMix (U : Q2) (A : Bool→d→ℂ) (b : Bool) : d→ℂ :=
  fun j => ∑ a,U b a*A a j

def inter (A : Bool→d→ℂ) : ℂ := ∑ j,conj (A false j)*A true j

def bloch (A : Bool→d→ℂ) : Fin 3→ℝ :=
  fun j => if j=0 then 2*(inter A).re else if j=1 then -2*(inter A).im
    else massV (A false)-massV (A true)

lemma norms_linear (u v a b : ℂ) :
    Complex.normSq (u*a+v*b) =
      Complex.normSq u*Complex.normSq a+Complex.normSq v*Complex.normSq b
      +2*((conj u*v)*(conj a*b)).re := by
  simp [Complex.normSq_apply,Complex.mul_re,Complex.mul_im]
  ring

lemma first_row_mass (u v : ℂ) (A : Bool→d→ℂ) :
    massV (rowMix (su2row u v) A false) =
      Complex.normSq u*massV (A false) + Complex.normSq v*massV (A true)
      +2*((conj u*v)*inter A).re := by
  simp only [massV,rowMix,su2row,Fintype.sum_bool,add_comm (v*_) (u*_), norms_linear,
    Finset.sum_add_distrib,← Finset.mul_sum,inter,Complex.re_sum,Finset.mul_sum]

lemma both_row_mass (u v : ℂ) (hu : Complex.normSq u+Complex.normSq v=1)
    (A : Bool→d→ℂ) :
    mass2 (fun b => rowMix (su2row u v) A b)=mass2 A := by
  have hpoint (j : d) :
      Complex.normSq (rowMix (su2row u v) A false j)+
      Complex.normSq (rowMix (su2row u v) A true j)=
      Complex.normSq (A false j)+Complex.normSq (A true j) := by
    simp only [rowMix,Fintype.sum_bool,su2row]
    simp [Complex.normSq_apply,Complex.mul_re,Complex.mul_im] at hu ⊢
    nlinarith [congrArg (fun t : ℝ => t*((A false j).re^2+(A false j).im^2)) hu,
      congrArg (fun t : ℝ => t*((A true j).re^2+(A true j).im^2)) hu]
  simp only [mass2,massV,Fintype.sum_bool,← Finset.sum_add_distrib]
  congr 1; ext j
  simpa [add_comm] using hpoint j

/-- Simultaneous exact balancing of any two finite collections of amplitudes under
an actual single-qubit unitary. No positivity or normalization assumption is needed. -/
theorem balanced_qubit_pair (A B : Bool→d→ℂ) :
    ∃ U : Q2, qubitUnitary U ∧
      (∀ b, massV (rowMix U A b)=mass2 A/2) ∧
      (∀ b, massV (rowMix U B b)=mass2 B/2) := by
  let V : Bool→Fin 3→ℝ := fun b => if b then bloch B else bloch A
  obtain ⟨r,hr,hOrth⟩ := perpendicular_two V
  have hrs : (r 0)^2+(r 1)^2+(r 2)^2=1 := by simpa [Fin.sum_univ_succ,add_assoc] using hr
  obtain ⟨u,v,hu,hv,hx,hy⟩ := row_from_sphere _ _ _ hrs
  have hUV : Complex.normSq u+Complex.normSq v=1 := by linarith
  have hmain (C : Bool→d→ℂ) (hc : ∑ j,bloch C j*r j=0) :
      ∀ b,massV (rowMix (su2row u v) C b)=mass2 C/2 := by
    have hh : 2*(inter C).re*r 0-2*(inter C).im*r 1+
          (massV (C false)-massV (C true))*r 2=0 := by
      simpa [Fin.sum_univ_succ,bloch,sub_eq_add_neg,add_assoc] using hc
    have hfalse : massV (rowMix (su2row u v) C false)=mass2 C/2 := by
      rw [first_row_mass,hu,hv,Complex.mul_re,hx,hy,mass2,Fintype.sum_bool]
      nlinarith
    intro b
    cases b
    · exact hfalse
    · have hboth := both_row_mass u v hUV C
      simp only [mass2,Fintype.sum_bool] at hboth hfalse ⊢
      linarith
  exact ⟨su2row u v,su2row_unitary u v hUV,
    hmain A (by simpa [V] using hOrth false),
    hmain B (by simpa [V] using hOrth true)⟩

#print axioms balanced_qubit_pair
end
end SpinEntropy
