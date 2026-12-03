module
public import VolumeOrbit
@[expose] public section
open Finset Matrix Complex
open scoped BigOperators ComplexConjugate ComplexOrder MatrixOrder Matrix.Norms.L2Operator
namespace AbsoluteVolume
noncomputable section
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.style.haveILetI false
set_option linter.unnecessarySimpa false
set_option maxHeartbeats 2400000

def mesVec(m n:ℕ):(Fin m×Fin n)→ℂ:=fun p=>if p.1.val=p.2.val then 1 else 0
def mesRay(m n:ℕ):Phys m n:=vecMulVec (mesVec m n) (star (mesVec m n))
def mesPT(m n:ℕ):Phys m n:=HildebrandPhysical.pt (mesRay m n)

theorem ray_pos(m n:ℕ):(mesRay m n).PosSemidef:=Matrix.posSemidef_vecMulVec_self_star _
theorem mesPT_apply{m n:ℕ}(p q:Fin m×Fin n):mesPT m n p q=
    if p.1.val=q.2.val∧q.1.val=p.2.val then 1 else 0:=by
  unfold mesPT mesRay HildebrandPhysical.pt
  change (if q.1.val=p.2.val then (1:ℂ) else 0)*star (if p.1.val=q.2.val then (1:ℂ) else 0)=_
  by_cases a:p.1.val=q.2.val <;> by_cases b:q.1.val=p.2.val <;> simp [a,b]

theorem mesPT_herm(m n:ℕ):(mesPT m n).IsHermitian:=by
  apply Matrix.IsHermitian.ext
  intro p q
  rw [mesPT_apply,mesPT_apply]
  by_cases h:p.1.val=q.2.val∧q.1.val=p.2.val
  · simp [h,h.1,h.2]
  · have h':¬(q.1.val=p.2.val∧p.1.val=q.2.val):=fun h'=>h ⟨h'.2,h'.1⟩
    simp [h,h']

def switched {m n:ℕ}(hmn:m≤n)(p:Fin m×Fin n)(hp:p.2.val<m):Fin m×Fin n:=
  (⟨p.2.val,hp⟩,⟨p.1.val,lt_of_lt_of_le p.1.isLt hmn⟩)

theorem mesPT_row {m n:ℕ}(hmn:m≤n)(p q:Fin m×Fin n)(hp:p.2.val<m):
    mesPT m n p q=if q=switched hmn p hp then 1 else 0:=by
  rw [mesPT_apply]
  congr 1
  apply propext
  constructor
  · rintro ⟨h1,h2⟩
    exact Prod.ext (Fin.ext h2) (Fin.ext h1.symm)
  · intro h
    subst q
    exact ⟨rfl,rfl⟩

theorem mesPT_zero_row {m n:ℕ}(p q:Fin m×Fin n)(hp:¬p.2.val<m):mesPT m n p q=0:=by
  rw [mesPT_apply]
  have h:¬(p.1.val=q.2.val∧q.1.val=p.2.val):=by
    intro e;apply hp;rw [←e.2];exact q.1.isLt
  exact ite_eq_right h

theorem swap_square {m n:ℕ}(hmn:m≤n):
    mesPT m n*mesPT m n=diagonal (fun p=>if p.2.val<m then 1 else 0):=by
  ext p q
  by_cases hp:p.2.val<m
  · let r:=switched hmn p hp
    rw [Matrix.mul_apply]
    simp_rw [mesPT_row hmn p _ hp]
    change (∑j, (if j=r then (1:ℂ) else 0)*mesPT m n j q)=_
    rw [Finset.sum_eq_single r]
    · have hr:r.2.val<m:=p.1.isLt
      have he:switched hmn r hr=p:=by apply Prod.ext <;> apply Fin.ext <;> rfl
      rw [ite_eq_left rfl,one_mul,mesPT_row hmn r q hr,he]
      by_cases e:p=q
      · subst q;simp [Matrix.diagonal_apply,hp]
      · simp [Matrix.diagonal_apply,e,Ne.symm e]
    · intro j _ hj;simp [hj]
    · simp
  · rw [Matrix.mul_apply]
    simp_rw [mesPT_zero_row p _ hp,zero_mul]
    by_cases e:p=q
    · subst q;simp [Matrix.diagonal_apply,hp]
    · simp [Matrix.diagonal_apply,e]

theorem swap_cube {m n:ℕ}(hmn:m≤n):
    (mesPT m n*mesPT m n)*mesPT m n=mesPT m n:=by
  rw [swap_square hmn]
  ext p q
  rw [Matrix.diagonal_mul]
  by_cases hp:p.2.val<m
  · simp [hp]
  · rw [ite_eq_right hp,zero_mul,mesPT_zero_row p q hp]

theorem swap_trace {m n:ℕ}(hmn:m≤n):(mesPT m n).trace.re=m:=by
  rw [Matrix.trace,Complex.re_sum,Fintype.sum_prod_type]
  simp only [Matrix.diag_apply,mesPT_apply,and_self,apply_ite Complex.re,Complex.one_re,Complex.zero_re]
  have h(i:Fin m):(∑j:Fin n,if i.val=j.val then (1:ℝ) else 0)=1:=by
    let r:Fin n:=⟨i.val,lt_of_lt_of_le i.isLt hmn⟩
    rw [Finset.sum_eq_single r]
    · simp [r]
    · intro j _ hj
      have e:¬i.val=j.val:=fun e=>hj (Fin.ext e.symm)
      simp [e]
    · simp
  simp_rw [h]
  simp

theorem sum_fin_lt (n k:ℕ)(hk:k≤n):(∑i:Fin n,if i.val<k then (1:ℝ) else 0)=k:=by
  rcases lt_or_eq_of_le hk with h|rfl
  · let c:Fin n:=⟨k,h⟩
    rw [Finset.sum_boole]
    have e:univ.filter (fun i:Fin n=>i.val<k)=Iio c:=by ext i;simp [c,Fin.lt_def]
    rw [e,Fin.card_Iio]
  · simp only [Fin.isLt,ite_eq_left,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one]

theorem swap_square_trace {m n:ℕ}(hmn:m≤n):((mesPT m n)*(mesPT m n)).trace.re=(m:ℝ)^2:=by
  rw [swap_square hmn,Matrix.trace_diagonal,Complex.re_sum,Fintype.sum_prod_type]
  simp only [apply_ite Complex.re,Complex.one_re,Complex.zero_re]
  simp_rw [sum_fin_lt n m hmn]
  simp [pow_two,mul_comm]

/-- The actual partial transpose is self-adjoint for the bilinear trace pairing. -/
theorem pt_trace_dual {m n:ℕ}(X Y:Phys m n):
    (HildebrandPhysical.pt X*Y).trace=(X*HildebrandPhysical.pt Y).trace:=by
  simp only [Matrix.trace,Matrix.diag_apply,Matrix.mul_apply,Fintype.sum_prod_type,HildebrandPhysical.pt]
  calc
    _=∑j:Fin m,∑b:Fin n,∑i:Fin m,∑a:Fin n,X (i,b) (j,a)*Y (i,a) (j,b):=by rfl
    _=∑j:Fin m,∑i:Fin m,∑b:Fin n,∑a:Fin n,X (i,b) (j,a)*Y (i,a) (j,b):=by
      apply sum_congr rfl;intro j _;rw [Finset.sum_comm]
    _=∑i:Fin m,∑j:Fin m,∑b:Fin n,∑a:Fin n,X (i,b) (j,a)*Y (i,a) (j,b):=Finset.sum_comm
    _=∑i:Fin m,∑b:Fin n,∑j:Fin m,∑a:Fin n,X (i,b) (j,a)*Y (i,a) (j,b):=by
      apply sum_congr rfl;intro i _;rw [Finset.sum_comm]

/-- Trace of the square in the actual Hermitian eigensystem. -/
theorem trace_square_eigenvalues{J:Type*}[Fintype J][DecidableEq J]
    (W:Matrix J J ℂ)(h:W.IsHermitian):
    (W*W).trace.re=∑i,(h.eigenvalues i)^2:=by
  let U:Matrix J J ℂ:=h.eigenvectorUnitary
  let l:=h.eigenvalues
  have u1:Uᴴ*U=1:=h.eigenvectorUnitary.property.1
  have spec:W=U*diagonal (fun i=>(l i:ℂ))*Uᴴ:=by
    simpa [U,l,Matrix.star_eq_conjTranspose,Unitary.conjStarAlgAut_apply,Function.comp_def] using h.spectral_theorem
  have sq:W*W=U*diagonal (fun i=>((l i)^2:ℂ))*Uᴴ:=by
    rw [spec]
    simp only [Matrix.mul_assoc]
    rw [←Matrix.mul_assoc Uᴴ U,u1,Matrix.one_mul,←Matrix.mul_assoc (diagonal _),Matrix.diagonal_mul_diagonal]
    simp [pow_two]
  rw [sq,Matrix.trace_mul_cycle,u1,Matrix.one_mul,Matrix.trace_diagonal,Complex.re_sum]
  apply sum_congr rfl
  intro i _
  simp [l,Complex.mul_re,pow_two]

theorem swap_eigenvalue_trinary {m n:ℕ}(hmn:m≤n)(i:Fin m×Fin n):
    let x:=(mesPT_herm m n).eigenvalues i
    x = -1 ∨ x = 0 ∨ x = 1:=by
  let H:=mesPT m n
  let hh:=mesPT_herm m n
  let V:=Unitary.conjStarAlgAut ℂ (Phys m n) (star hh.eigenvectorUnitary)
  have h:=congrArg V (swap_cube hmn)
  have d:V H=diagonal (fun i=>(hh.eigenvalues i:ℂ)):=hh.conjStarAlgAut_star_eigenvectorUnitary
  change V ((H*H)*H)=V H at h
  rw [map_mul,map_mul,d,Matrix.diagonal_mul_diagonal,Matrix.diagonal_mul_diagonal] at h
  have a:=congrArg (fun M:Phys m n=>M i i) h
  simp only [Matrix.diagonal_apply_eq] at a
  have z:hh.eigenvalues i*hh.eigenvalues i*hh.eigenvalues i=hh.eigenvalues i:=by exact_mod_cast a
  have e:hh.eigenvalues i*(hh.eigenvalues i-1)*(hh.eigenvalues i+1)=0:=by nlinarith only [z]
  rcases mul_eq_zero.mp e with e|e
  · rcases mul_eq_zero.mp e with e|e
    · exact Or.inr (Or.inl e)
    · exact Or.inr (Or.inr (sub_eq_zero.mp e))
  · exact Or.inl (by linarith)

#print axioms swap_cube
#print axioms swap_trace
#print axioms swap_square_trace
#print axioms swap_eigenvalue_trinary
end
end AbsoluteVolume
