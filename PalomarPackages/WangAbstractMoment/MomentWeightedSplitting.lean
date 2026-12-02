module
public import MomentSplitMomentRatio
public import MomentMultiplicity

@[expose] public section
open Polynomial Finset
open scoped BigOperators
namespace WangMomentSharp
variable {J:Type*}[Fintype J][DecidableEq J]

/-- Exact algebra of Wang (3.18)--(3.22) followed by the new weighting.
The input polynomial g is h(y)/y from source stationarity. -/
theorem splitting_weighted (y r m:J→ℝ)(e:J)(a Q:ℝ)
    (ha:1<a)(hQ:0<Q)(hy:Function.Injective y)
    (hy0:∀i,0<y i)(hy1:∀i,y i≤1)(he:y e=1)
    (hr:∀i,(r i)^2=y i)(hm0:∀i,0<m i)
    (hm:∀ j<Fintype.card J,a^3*(a^2)^j+∑i,m i*(r i)^3*(y i)^j=0)
    (g:ℝ[X])(hg:g.natDegree<Fintype.card J)
    (hval:∀i,r i*g.eval (y i)=
      if i=e then 1+Q/(2*(a-1)*m e) else 1)
    (hsplit:∀i≠e,2*r i*(g.eval (y i)+y i*g.derivative.eval (y i))≤1):
    ∀i≠e,m i*(a^2-y i)*(1-y i)/2+
      (∑j,pairTerm y (fun l=>m l*y l*(a^2-y l)) i j)≤Q*(a+1)/2:=by
  let A:=splitA y m a
  let δ:=Q/(2*(a-1)*m e)
  have hya(i:J):y i<a^2:=by nlinarith [hy1 i]
  have hA(i:J):0<A i:=mul_pos (mul_pos (hm0 i) (hy0 i)) (sub_pos.mpr (hya i))
  have hrne(i:J):r i≠0:=by intro h;have hh:=hr i;rw [h] at hh;nlinarith [hy0 i]
  have hδ:0<δ:=div_pos hQ (mul_pos (mul_pos (by norm_num) (sub_pos.mpr ha)) (hm0 e))
  intro i hie
  have hylt:y i<1:=lt_of_le_of_ne (hy1 i) (fun h=>hie (hy (h.trans he.symm)))
  have hi: r i*g.eval (y i)=1:=by simpa [hie] using hval i
  have hsplit' : 1+2*r i*y i*g.derivative.eval (y i)≤0:=by
    nlinarith only [hsplit i hie, hi]
  have hderiv:=derivative_node_formula y hy g hg i
  have hdiag:r i*(g.eval (y i)*(∑j∈univ.erase i,(y i-y j)⁻¹))=
      ∑j∈univ.erase i,(y i-y j)⁻¹:=by rw [←mul_assoc,hi,one_mul]
  have hoff (j:J)(hj:j∈univ.erase i):
      r i*(g.eval (y j)/D y j*(D y i/(y i-y j)))=
        ((if j=e then 1+δ else 1)*A j/A i)/(y i-y j):=by
    have hratio:=moment_ratio_product y r m a hy hy0 hya hr hm0 hm i j
    change r i*D y i/(r j*D y j)=A j/A i at hratio
    have hcalc:r i*(g.eval (y j)/D y j*(D y i/(y i-y j)))=
        (r j*g.eval (y j))*(r i*D y i/(r j*D y j))/(y i-y j):=by
      field_simp [hrne j,Dne y hy j]
    rw [hcalc,hratio,hval j]
    change (if j=e then 1+δ else 1)*(A j/A i)/(y i-y j)=_
    ring
  have hmul:r i*g.derivative.eval (y i)=
      (∑j∈univ.erase i,(y i-y j)⁻¹)+
      ∑j∈univ.erase i,((if j=e then 1+δ else 1)*A j/A i)/(y i-y j):=by
    rw [hderiv,mul_add,hdiag,Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    exact hoff
  have hsum:(∑j∈univ.erase i,(y i-y j)⁻¹)+
      ∑j∈univ.erase i,((if j=e then 1+δ else 1)*A j/A i)/(y i-y j)=
      (∑j∈univ.erase i,(A i+A j)/(y i-y j))/A i+
        δ*A e/A i/(y i-1):=by
    rw [←Finset.sum_add_distrib,Finset.sum_div]
    have hs: (∑j∈univ.erase i,((y i-y j)⁻¹ +
        ((if j=e then 1+δ else 1)*A j/A i)/(y i-y j)))=
        ∑j∈univ.erase i,((A i+A j)/(y i-y j)/A i+
          (if j=e then δ*A e/A i/(y i-1) else 0)):=by
      apply Finset.sum_congr rfl
      intro j hj
      by_cases h:j=e
      · subst j;rw [ite_eq_left rfl,ite_eq_left rfl,he]
        field_simp [hA i |>.ne'];ring
      · rw [ite_eq_right h,ite_eq_right h]
        field_simp [hA i |>.ne'];ring
    rw [hs,Finset.sum_add_distrib]
    have heI:e∈univ.erase i:=mem_erase.mpr ⟨hie.symm,mem_univ _⟩
    simp [heI]
  rw [hsum] at hmul
  let S:=∑j∈univ.erase i,(A i+A j)/(y i-y j)
  have hsimp: r i*g.derivative.eval (y i)=S/A i+δ*A e/A i/(y i-1):=hmul
  have hfactor:0<m i*(a^2-y i)*(1-y i)/2:=div_pos (mul_pos (mul_pos (hm0 i) (sub_pos.mpr (hya i))) (sub_pos.mpr hylt)) (by norm_num)
  have hmulI:=mul_le_mul_of_nonneg_right hsplit' hfactor.le
  have hcalc:(1+2*r i*y i*g.derivative.eval (y i))*(m i*(a^2-y i)*(1-y i)/2)=
      m i*(a^2-y i)*(1-y i)/2+(1-y i)*S-Q*(a+1)/2:=by
    rw [show 2*r i*y i*g.derivative.eval (y i)=2*y i*(r i*g.derivative.eval (y i)) by ring,hsimp]
    dsimp[A,splitA,δ]
    rw [he]
    have hne1:a-1≠0:=by linarith
    have hne2:a^2-y i≠0:=(sub_pos.mpr (hya i)).ne'
    have hne3:y i-1≠0:=by linarith
    field_simp [hne1,hne2,hne3,(hm0 i).ne',(hm0 e).ne',(hy0 i).ne']
    ring
  rw [hcalc,zero_mul] at hmulI
  have hpair: (∑j,pairTerm y (fun l=>m l*y l*(a^2-y l)) i j)=(1-y i)*S:=by
    rw [←Finset.sum_erase_add _ _ (mem_univ i),pairTerm,ite_eq_left rfl,add_zero]
    dsimp[S]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j hj
    rw [pairTerm,ite_eq_right (mem_erase.mp hj).1.symm]
    change (1-y i)*(A i+A j)/(y i-y j)=(1-y i)*((A i+A j)/(y i-y j))
    ring
  rw [hpair]
  linarith

#print axioms splitting_weighted
end WangMomentSharp
