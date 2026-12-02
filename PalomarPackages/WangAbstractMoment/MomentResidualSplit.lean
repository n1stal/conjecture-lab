module
public import MomentResidualSums
public import MomentOptConditions

@[expose] public section
open Polynomial Finset
open scoped BigOperators
namespace WangMomentSharp
variable {I:Type*}[Fintype I][DecidableEq I]

omit [DecidableEq I] in
theorem opt_actual_split {k:ℕ}{τ:I}{x:I→ℝ}{h:ℝ[X]}
    (H:MomentOptConditions k τ x h):
    ∀i j:I,i≠j → x i=x j → i≠τ → -1<x i → 0≤slopeR (momentObjective τ x) h (x i):=by
  intro i j hij he hi hx
  have hj:j≠τ:=by
    intro h;subst j
    linarith [H.stationarity.uniqueTop i hi]
  exact H.splitting i j hij hi hj hx (by rwa [←he]) he

theorem optimizer_residual_exists {k:ℕ}{τ:I}{x:I→ℝ}{h:ℝ[X]}
    (hk:1≤k)(hx:MomentOptimizer k τ x)(hc:0<momentObjective τ x)
    (H:MomentOptConditions k τ x h):
    Nonempty (ResidualData x τ k):=by
  have hT:∀v:I→ℝ,freeTangent x v→(∀j:Fin k,∑i,x i^(2*j.val+2)*v i=0)→
      2*(v τ)^2≤∑i,slopeR (momentObjective τ x) h (x i)*(v i)^2:=H.hessian
  apply sorted_residual_exists x τ k H.stationarity.top hx.1.1 (optimizer_top hx)
  · intro i he
    by_contra h
    linarith [H.stationarity.uniqueTop i h]
  · intro i j he
    by_cases hi:x i=0
    · rw [hi] at he ⊢;nlinarith
    · have hj:x j≠0:=by intro hz;rw[hz] at he;exact hi (by nlinarith)
      exact H.stationarity.distinctSquares i j hi hj he
  · exact actual_minimal_support hk hx.1 hc H.stationarity hT (opt_actual_split H)

omit [DecidableEq I] in
theorem feasible_odd_moments {k:ℕ}{τ:I}{x:I→ℝ}(hx:MomentFeasible k τ x):
    ∀j,1≤j→j≤k→∑i,(x i)^(2*j+1)=0:=by
  intro j hj hjk
  have H:=hx.2.2.2 ⟨j-1,by omega⟩
  rwa [show 2*(j-1)+3=2*j+1 by omega] at H

omit [DecidableEq I] in
theorem residual_multiplicity_min {k:ℕ}{τ:I}{x:I→ℝ}
    (hk:1≤k)(hx:MomentFeasible k τ x)(ha:1<x τ)(R:ResidualData x τ k):
    (∀j<k,2≤multiplicity x R.y j)∧
    R.y (k-1)=1∧(∀j<k,R.y j≤1)∧(∀i≠τ,|x i|≤1):=by
  have hm:=feasible_odd_moments hx
  exact ⟨multiplicity_ge_two x τ (x τ) R.y k hk rfl (by linarith)
      R.hy0 R.hytop R.hcls R.hs hm R.r R.hrep,
    largest_residual_eq_one x τ (x τ) R.y k hk rfl ha R.hy0 R.hytop R.hcls R.hs
      hm hx.1 hx.2.1 R.r R.hrsq R.hrep R.hex⟩

omit [DecidableEq I] in
theorem last_residual_rep_min {k:ℕ}{τ:I}{x:I→ℝ}
    (hk:1≤k)(hx:MomentFeasible k τ x)(ha:1<x τ)
    (R:ResidualData x τ k)(hy:R.y (k-1)=1):
    R.r (k-1)= -1:=by
  obtain ⟨i,hi⟩:=hx.2.1
  have hne:i≠τ:=by intro h;subst i;linarith
  apply (R.hrep (k-1) (by omega) i ?_).symm.trans hi
  rw [hi,hy]
  norm_num

/-- Adapter from the source multiplier polynomial to the exact weighted
splitting theorem, after deriving the actual minimal-support structure. -/
theorem actual_residual_weighted_split {k:ℕ}{τ:I}{x:I→ℝ}{h:ℝ[X]}
    (hk:1≤k)(hx:MomentOptimizer k τ x)(hc:0<momentObjective τ x)
    (H:MomentOptConditions k τ x h)(R:ResidualData x τ k):
    let y:Fin k→ℝ:=fun i=>R.y i
    let m:Fin k→ℝ:=fun i=>multiplicity x R.y i
    let e:Fin k:=⟨k-1,by omega⟩
    let a:=x τ
    let Q:=momentSquareSum x
    ∀i≠e,m i*(a^2-y i)*(1-y i)/2+
      (∑j,pairTerm y (fun l=>m l*y l*(a^2-y l)) i j)≤Q*(a+1)/2:=by
  dsimp
  let a:=x τ
  let Q:=momentSquareSum x
  let c:=momentObjective τ x
  let y:Fin k→ℝ:=fun i=>R.y i
  let r:Fin k→ℝ:=fun i=>R.r i
  let m:Fin k→ℝ:=fun i=>multiplicity x R.y i
  let e:Fin k:=⟨k-1,by omega⟩
  have ha:1<a:=H.stationarity.top
  have hQ:0<Q:=feasible_square_pos hx.1
  obtain ⟨hm2,he,hy1,hrest⟩:=residual_multiplicity_min hk hx.1 ha R
  have hre:r e= -1:=last_residual_rep_min hk hx.1 ha R he
  have hme:0<m e:=by
    change (0:ℝ)<(multiplicity x R.y e:ℝ)
    exact_mod_cast (lt_of_lt_of_le (by decide:0<2) (hm2 e e.isLt))
  have hdiv:(X:ℝ[X])∣h:=by
    rw [Polynomial.X_dvd_iff]
    rw [Polynomial.coeff_zero_eq_eval_zero];exact H.stationarity.zero
  obtain ⟨g,hg⟩:=hdiv
  have hdeg:g.natDegree<k:=by
    by_cases hz:g=0
    · simp[hz];omega
    · have hd:=H.stationarity.degree
      rw [hg,natDegree_mul X_ne_zero hz,natDegree_X] at hd
      omega
  have hmr:=residual_moments x τ k R (by linarith) (feasible_odd_moments hx.1)
  have hsame (i:Fin k) : (r i)^2=y i:=R.hrsq i i.isLt
  have hrne(i:Fin k):r i≠0:=by intro hz;have h:=hsame i;rw[hz] at h;nlinarith [R.hy0 i i.isLt]
  have hrexp:a/(2*c*m e)=Q/(2*(a-1)*m e):=by
    have hcc:c=a*(a-1)/Q:=rfl
    rw [hcc]
    field_simp [hQ.ne',hc.ne',(by linarith:a≠0),(by linarith:a-1≠0),hme.ne']
  have hval(i:Fin k):r i*g.eval (y i)=if i=e then 1+Q/(2*(a-1)*m e) else 1:=by
    have hgval:h.eval (y i)=y i*g.eval (y i):=by rw [hg,eval_mul,eval_X]
    by_cases hie:i=e
    · subst i
      rw [ite_eq_left rfl,hre]
      have hM:(m e:ℝ)=(minimumCount x:ℝ):=by
        change (multiplicity x R.y e:ℝ)=(minimumCount x:ℝ)
        have hEq:multiplicity x R.y e=minimumCount x:=by
          unfold multiplicity minimumCount
          apply congrArg Finset.card
          apply Finset.ext
          intro t
          constructor
          · intro ht
            have ht1:(x t)^2=R.y e:=(Finset.mem_filter.mp ht).2
            have htval:=R.hrep e e.isLt t ht1
            exact Finset.mem_filter.mpr ⟨mem_univ _,htval.trans hre⟩
          · intro ht
            have ht1:x t= -1:=(Finset.mem_filter.mp ht).2
            exact Finset.mem_filter.mpr ⟨mem_univ _,by rw[ht1,show R.y e=1 from he];norm_num⟩
        exact_mod_cast hEq
      have hmin:=H.stationarity.minR
      unfold Rval at hmin
      norm_num at hmin
      change 2*c*(-1-h.eval 1)=a/(minimumCount x:ℝ) at hmin
      rw [←hM] at hmin
      have hG : h.eval 1=g.eval (y e):=by rw [show y e=1 from he] at hgval ⊢;linarith
      rw [hG] at hmin
      have hmin' := (eq_div_iff hme.ne').1 hmin
      have hh : -g.eval (y e)-1=a/(2*c*m e):=by
        apply (eq_div_iff (mul_ne_zero (mul_ne_zero (by norm_num) hc.ne') hme.ne')).2
        nlinarith only [hmin']
      rw [hrexp] at hh
      linarith only [hh]
    · rw [ite_eq_right hie]
      obtain ⟨t,ht⟩:=R.hex i i.isLt
      have htval:x t=r i:=R.hrep i i.isLt t ht
      have htne:t≠τ:=by intro heq;subst t;linarith [R.hytop i i.isLt]
      have hlt:-1<x t:=by
        have hn:x t≠ -1:=by
          intro hne
          rw [hne] at ht
          have key:y i=y e:=by change R.y i=R.y e;rw[show R.y e=1 from he];nlinarith
          exact hie (residual_injective x τ k R key)
        exact lt_of_le_of_ne (hx.1.1 t) (Ne.symm hn)
      have H0:=H.stationarity.innerR t htne hlt
      change 2*c*(x t-h.eval ((x t)^2))=0 at H0
      rw [ht,htval] at H0
      change 2*c*(r i-h.eval (y i))=0 at H0
      rw [hgval] at H0
      have heq:r i-y i*g.eval (y i)=0:=(mul_eq_zero.mp H0).resolve_left (by positivity)
      have hprod:r i*(1-r i*g.eval (y i))=0:=by
        calc
          _=r i-(r i)^2*g.eval (y i):=by ring
          _=r i-y i*g.eval (y i):=by rw [hsame i]
          _=0:=heq
      exact (sub_eq_zero.mp ((mul_eq_zero.mp hprod).resolve_left (hrne i))).symm
  have hsplit(i:Fin k)(hie:i≠e):2*r i*(g.eval (y i)+y i*g.derivative.eval (y i))≤1:=by
    have hm':2≤multiplicity x R.y i:=hm2 i i.isLt
    unfold multiplicity at hm'
    obtain ⟨t,u,ht,hu,htu⟩:=Finset.one_lt_card_iff.mp (show 1<(univ.filter fun j=>x j^2=R.y i).card from by omega)
    have ht':(x t)^2=R.y i:=(Finset.mem_filter.mp ht).2
    have hu':(x u)^2=R.y i:=(Finset.mem_filter.mp hu).2
    have htval:x t=r i:=R.hrep i i.isLt t ht'
    have huval:x u=r i:=R.hrep i i.isLt u hu'
    have htne:t≠τ:=by intro heq;subst t;linarith [R.hytop i i.isLt]
    have hlt:-1<x t:=by
      have hn:x t≠ -1:=by
        intro hne;rw [hne] at ht'
        have key:y i=y e:=by change R.y i=R.y e;rw[show R.y e=1 from he];nlinarith
        exact hie (residual_injective x τ k R key)
      exact lt_of_le_of_ne (hx.1.1 t) (Ne.symm hn)
    have HH:=opt_actual_split H t u htu (htval.trans huval.symm) htne hlt
    unfold slopeR at HH
    rw [ht',htval,hg,derivative_mul,derivative_X,one_mul,eval_add,eval_mul,eval_X] at HH
    have hpos:0<2*c:=by positivity
    exact sub_nonneg.mp (nonneg_of_mul_nonneg_right HH hpos)
  exact splitting_weighted y r m e a Q ha hQ (residual_injective x τ k R)
    (fun i=>R.hy0 i i.isLt) (fun i=>hy1 i i.isLt) he hsame
    (fun i=>by change (0:ℝ)<(multiplicity x R.y i:ℝ); exact_mod_cast (lt_of_lt_of_le (by decide:0<2) (hm2 i i.isLt)))
    (by simpa using hmr) g (by simpa using hdeg) hval hsplit

#print axioms actual_residual_weighted_split
end WangMomentSharp
