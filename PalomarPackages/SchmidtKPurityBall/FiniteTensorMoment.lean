module
public import FiniteOrthogonalMoment

@[expose] public section
open Complex Finset
open scoped BigOperators ComplexConjugate
namespace SchmidtCollar
noncomputable section
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option maxHeartbeats 900000

variable {Ω J:Type*}[Fintype Ω][Nonempty Ω][Fintype J][DecidableEq J]

theorem expect_tuple_cons_complex (n:ℕ)(f:(Fin (n+1)→Ω)→ℂ):
    (𝔼 a,f a)=𝔼 i,𝔼 a,f (Fin.cons i a):=by
  have e:=Fintype.expect_equiv (tupleSplit n Ω) f (fun p=>f (Fin.cons p.1 p.2))
    (fun a=>congrArg f ((tupleSplit n Ω).left_inv a).symm)
  rw [e,←Finset.univ_product_univ]
  exact Finset.expect_product univ univ (fun p:Ω×(Fin n→Ω)=>f (Fin.cons p.1 p.2))

theorem expect_tensor_product (n:ℕ)(f:Fin n→Ω→ℂ):
    (𝔼 x:(Fin n→Ω),∏i,f i (x i))=∏i,𝔼 x,f i x:=by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [expect_tuple_cons_complex]
    simp only [Fin.prod_univ_succ,Fin.cons_zero,Fin.cons_succ]
    simp_rw [←Finset.mul_expect,ih]
    rw [←Finset.expect_mul]

def tensorBasis {n:ℕ}(h:J→Ω→ℂ)(a:Fin n→J)(x:Fin n→Ω):ℂ:=
  ∏i,h (a i) (x i)
def tensorWeight {n:ℕ}(w:J→ℝ)(a:Fin n→J):ℝ:=
  ∏i,w (a i)

theorem tensor_family_orthogonal {h:J→Ω→ℂ}{w:J→ℝ}(ho:OrthogonalFamily h w)(n:ℕ):
    OrthogonalFamily (tensorBasis (n:=n) h) (tensorWeight w):=by
  intro a b
  unfold tensorBasis tensorWeight
  have p(x:Fin n→Ω):conj (∏i,h (a i) (x i))*(∏i,h (b i) (x i))=
        ∏i,conj (h (a i) (x i))*h (b i) (x i):=by
    rw [map_prod,Finset.prod_mul_distrib]
  simp_rw [p]
  rw [expect_tensor_product n (fun i x=>conj (h (a i) x)*h (b i) x)]
  have e(i:Fin n):(𝔼 x,conj (h (a i) x)*h (b i) x)=
      if a i=b i then (w (a i):ℂ) else 0:=ho _ _
  simp_rw [e]
  by_cases hab:a=b
  · subst b
    simp [Complex.ofReal_prod]
  · rw [ite_eq_right hab]
    have he:∃i,a i≠b i:=by
      by_contra! he
      exact hab (funext he)
    obtain ⟨i,hi⟩:=he
    exact Finset.prod_eq_zero (mem_univ i) (by simp [hi])

theorem tensor_eval_cons (h:J→Ω→ℂ)(n:ℕ)(c:(Fin (n+1)→J)→ℂ)
    (x:Ω)(xs:Fin n→Ω):
    familyEval (tensorBasis h) c (Fin.cons x xs)=
      familyEval h (fun i=>familyEval (tensorBasis h) (fun a=>c (Fin.cons i a)) xs) x:=by
  unfold familyEval
  rw [sum_tuple_cons]
  apply sum_congr rfl
  intro i _
  rw [Finset.sum_mul]
  apply sum_congr rfl
  intro a _
  simp only [tensorBasis,Fin.prod_univ_succ,Fin.cons_zero,Fin.cons_succ]
  ring

theorem tensorWeight_nonneg {w:J→ℝ}(hw:∀i,0≤w i){n:ℕ}(a:Fin n→J):
    0≤tensorWeight w a:=Finset.prod_nonneg fun i _=>hw _

theorem inflate_nonneg (o:J)(C:ℝ)(hC:0≤C){w:J→ℝ}(hw:∀i,0≤w i)(i:J):
    0 ≤ inflate o C w i:=by
  unfold inflate
  exact mul_nonneg (by split_ifs <;> positivity) (hw i)

/-- Dimension-independent tensorization of the weighted fourth-moment
bound, by repeated finite Minkowski. No analytic hypercontractivity
theorem or dimension-dependent norm equivalence is assumed. -/
theorem tensor_fourth_weighted {h:J→Ω→ℂ}{w:J→ℝ}(ho:OrthogonalFamily h w)
    (o:J)(h0:∀x,h o x=1)(w0:w o=1)(hw:∀i,0≤w i)(n:ℕ)(c:(Fin n→J)→ℂ):
    (𝔼 x,(normSq (familyEval (tensorBasis h) c x))^2)≤
      (∑a,tensorWeight (inflate o ((Fintype.card Ω:ℝ)+4) w) a*normSq (c a))^2:=by
  let C:ℝ:=(Fintype.card Ω:ℝ)+4
  let W:=inflate o C w
  have hW:∀i,0≤W i:=inflate_nonneg o C (by unfold C;positivity) hw
  induction n with
  | zero =>
    let u:Fin 0→J:=Fin.elim0
    have eu:∀a:Fin 0→J,a=u:=fun a=>Subsingleton.elim _ _
    simp only [familyEval,tensorBasis,tensorWeight,Fin.prod_univ_zero,mul_one,one_mul]
    simp_rw [eu]
    simp
  | succ n ih =>
    let ev(i:J)(xs:Fin n→Ω):ℂ:=
      familyEval (tensorBasis h) (fun a=>c (Fin.cons i a)) xs
    let S(i:J):ℝ:=∑a,tensorWeight W a*normSq (c (Fin.cons i a))
    have sn(i:J):0≤S i:=sum_nonneg (fun a _=>mul_nonneg (tensorWeight_nonneg hW a) (normSq_nonneg _))
    have ii(i:J):(𝔼 xs,(normSq (ev i xs))^2)≤(S i)^2:=ih (fun a=>c (Fin.cons i a))
    have mm: (𝔼 xs,(∑i,W i*normSq (ev i xs))^2)≤(∑i,W i*S i)^2:=by
      apply expect_sum_square_le (fun i xs=>W i*normSq (ev i xs)) (fun i=>W i*S i)
      · intro i;exact mul_nonneg (hW i) (sn i)
      · intro i
        simp_rw [mul_pow]
        rw [←Finset.mul_expect]
        exact mul_le_mul_of_nonneg_left (ii i) (sq_nonneg _)
    have ws:(∑a,tensorWeight W a*normSq (c a))=∑i,W i*S i:=by
      rw [sum_tuple_cons]
      apply sum_congr rfl
      intro i _
      unfold S
      rw [Finset.mul_sum]
      apply sum_congr rfl
      intro a _
      simp only [tensorWeight,Fin.prod_univ_succ,Fin.cons_zero,Fin.cons_succ]
      ring
    rw [expect_tuple_cons]
    simp_rw [tensor_eval_cons]
    change (𝔼 x,𝔼 xs,(normSq (familyEval h (fun i=>ev i xs) x))^2)≤(∑a,tensorWeight W a*normSq (c a))^2
    rw [expect_comm,ws]
    apply LE.le.trans _ mm
    apply expect_le_expect
    intro xs _
    exact family_fourth ho o h0 w0 (fun i=>ev i xs)

def supportCount {n:ℕ}(o:J)(a:Fin n→J):ℕ:=∑i,if a i=o then 0 else 1

theorem tensorWeight_inflate {n:ℕ}(w:J→ℝ)(o:J)(C:ℝ)(a:Fin n→J):
    tensorWeight (inflate o C w) a=C^(supportCount o a)*tensorWeight w a:=by
  unfold tensorWeight inflate supportCount
  rw [Finset.prod_mul_distrib]
  congr 1
  rw [←Finset.prod_pow_eq_pow_sum]
  apply prod_congr rfl
  intro i _
  by_cases e:a i=o <;> simp [e]

/-- A tensor expansion supported on at most p nonconstant coordinates
has the dimension-free fourth-to-second moment inequality. -/
theorem tensor_low_degree_fourth {h:J→Ω→ℂ}{w:J→ℝ}(ho:OrthogonalFamily h w)
    (o:J)(h0:∀x,h o x=1)(w0:w o=1)(hw:∀i,0≤w i)
    (n p:ℕ)(c:(Fin n→J)→ℂ)
    (hd:∀a,c a≠0→supportCount o a≤p):
    (𝔼 x,(normSq (familyEval (tensorBasis h) c x))^2)≤
      (((Fintype.card Ω:ℝ)+4)^p)^2*(𝔼 x,normSq (familyEval (tensorBasis h) c x))^2:=by
  let C:ℝ:=(Fintype.card Ω:ℝ)+4
  have hC:1≤C:=by
    have hn:0≤(Fintype.card Ω:ℝ):=by positivity
    unfold C
    linarith
  have e:=tensor_fourth_weighted ho o h0 w0 hw n c
  change _≤(∑a,tensorWeight (inflate o C w) a*normSq (c a))^2 at e
  have s:(∑a,tensorWeight (inflate o C w) a*normSq (c a))≤
      C^p*∑a,tensorWeight w a*normSq (c a):=by
    rw [Finset.mul_sum]
    apply sum_le_sum
    intro a _
    rw [tensorWeight_inflate]
    by_cases hz:c a=0
    · simp [hz]
    · have hp:=pow_le_pow_right₀ hC (hd a hz)
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_right hp (mul_nonneg (tensorWeight_nonneg hw a) (normSq_nonneg _))
  have sn:0≤∑a,tensorWeight (inflate o C w) a*normSq (c a):=
    sum_nonneg (fun a _=>mul_nonneg (tensorWeight_nonneg (inflate_nonneg o C (by linarith) hw) a) (normSq_nonneg _))
  have ss:=pow_le_pow_left₀ sn s 2
  have pr:=family_parseval (tensor_family_orthogonal ho n) c
  rw [←pr,mul_pow] at ss
  exact e.trans ss

theorem tensor_nonnegative_mean_bound {h:J→Ω→ℂ}{w:J→ℝ}
    (ho:OrthogonalFamily h w)(o:J)(h0:∀x,h o x=1)(w0:w o=1)(hw:∀i,0≤w i)
    (n p:ℕ)(c:(Fin n→J)→ℂ)(hd:∀a,c a≠0→supportCount o a≤p)
    (f:(Fin n→Ω)→ℝ)(hf:∀x,0≤f x)
    (he:∀x,(f x:ℂ)=familyEval (tensorBasis h) c x):
    (𝔼 x,(f x)^2)≤(((Fintype.card Ω:ℝ)+4)^p)^2*(𝔼 x,f x)^2:=by
  have h:=tensor_low_degree_fourth ho o h0 w0 hw n p c hd
  simp_rw [←he,normSq_ofReal,←pow_two] at h
  have e:(fun x=>((f x)^2)^2)=(fun x=>(f x)^4):=by funext x;ring
  rw [e] at h
  exact expect_second_from_fourth f hf (((Fintype.card Ω:ℝ)+4)^p) h

#print axioms tensor_family_orthogonal
#print axioms tensor_fourth_weighted
#print axioms tensor_nonnegative_mean_bound
end
end SchmidtCollar
