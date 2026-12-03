module
public import ClarisseII2GeneralKKT
public import ClarisseII2GeneralRobust
public import ClarisseII2GroupAlgebra

@[expose] public section
open Finset Matrix Complex PPTBoundary QubitCollar SchmidtTwo SchmidtK ClarisseK2
open scoped BigOperators ComplexConjugate ComplexOrder
namespace ClarisseII2All
noncomputable section
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.style.haveILetI false
set_option maxHeartbeats 4000000
set_option maxRecDepth 5000


theorem group_amp_mass(u v:ℕ)(x y:ℝ):
    (∑i:GroupIndex u v,(groupAmplitudes u v x y i)^2)=
    (u:ℝ)*x^2+(v:ℝ)*y^2:=by
  rw [Fintype.sum_sum_type]
  simp [groupAmplitudes,nsmul_eq_mul]

/-- A continuum of genuine counterexamples to Clarisse's II.2:
in dimension k+1, two distinct positive Schmidt amplitudes each
repeated at least twice, with squared spread less than k(k−1).
The exact physical robustness strictly exceeds the conjectured
normalized symmetric diagonal-filter optimum. -/
theorem two_amplitude_counterexample(k u v:ℕ)(hu:2≤u)(hv:2≤v)(hd:u+v=k+1)
    (x y:ℝ)(hx:0<x)(hy:0<y)(hne:x≠y)
    (hn:(u:ℝ)*x^2+(v:ℝ)*y^2=1)
    (hspread:max (x^2) (y^2)<(k:ℝ)*((k:ℝ)-1)*min (x^2) (y^2)):
    conjecturedBound k (groupAmplitudes u v x y)<
      randomRobust k (groupAmplitudes u v x y):=by
  have hk:2≤k:=by omega
  have hkR:2≤(k:ℝ):=by exact_mod_cast hk
  have kuR:2≤(u:ℝ):=by exact_mod_cast hu
  have kvR:2≤(v:ℝ):=by exact_mod_cast hv
  have hku:(k:ℝ)=(u:ℝ)+(v:ℝ)-1:=by
    have hdR:(u:ℝ)+(v:ℝ)=(k:ℝ)+1:=by exact_mod_cast hd
    linarith
  let J:=GroupIndex u v
  let i0:J:=Sum.inl ⟨0,by omega⟩
  let i1:J:=Sum.inl ⟨1,by omega⟩
  let j0:J:=Sum.inr ⟨0,by omega⟩
  let j1:J:=Sum.inr ⟨1,by omega⟩
  letI:Nonempty J:=⟨i0⟩
  have hcard:Fintype.card J=k+1:=by simpa [J,GroupIndex] using hd
  let b:J→ℝ:=groupAmplitudes u v x y
  have bp(i:J):0<b i:=by
    rcases i with i|i
    · exact hx
    · exact hy
  have bnorm:(∑i:J,(b i)^2)=1:=by
    change (∑i:GroupIndex u v,(groupAmplitudes u v x y i)^2)=1
    rw [group_amp_mass,hn]
  obtain ⟨lam,a,lp,ap,asum,hopt,hglobal⟩:=choose_optimizer k hk hcard b bp
  have an:a≠0:=by
    intro he
    have e:=congrFun he i0
    have p:=ap i0
    change a i0=0 at e
    linarith
  have bmax(i:J):(b i)^2≤max (x^2) (y^2):=by
    rcases i with i|i
    · exact le_max_left _ _
    · exact le_max_right _ _
  have lmax:=optimum_bound k hk hcard a b lam (max (x^2) (y^2))
    (fun i=>(ap i).le) an lp bmax hopt
  have lsmall:lam<(k:ℝ)*min (x^2) (y^2):=
    lmax.trans_lt ((div_lt_iff₀ (by linarith :0<(k:ℝ)-1)).2
      (by convert hspread using 1; ring))
  have k0:0≤(k:ℝ):=Nat.cast_nonneg _
  have lx:lam<(k:ℝ)*x^2:=lsmall.trans_le
    (mul_le_mul_of_nonneg_left (min_le_left _ _) k0)
  have ly:lam<(k:ℝ)*y^2:=lsmall.trans_le
    (mul_le_mul_of_nonneg_left (min_le_right _ _) k0)
  have st(i:J):b i*(∑j,a j*b j)-(k:ℝ)*a i*(b i)^2=
      lam*((k:ℝ)*(∑j,a j)-a i):=
    stationarity k hk b a lam lp ap hopt hglobal i
  let a0:=a i0
  let c0:=a j0
  have a0p:0<a0:=ap i0
  have c0p:0<c0:=ap j0
  have hleft(i:Fin u):a (Sum.inl i)=a0:=
    equal_amplitude_optimizer k a b lam st (Sum.inl i) i0 rfl lx
  have hright(i:Fin v):a (Sum.inr i)=c0:=
    equal_amplitude_optimizer k a b lam st (Sum.inr i) j0 rfl ly
  let S:=∑i:J,a i
  have hS:S=(u:ℝ)*a0+(v:ℝ)*c0:=by
    change (∑i:GroupIndex u v,a i)=_
    rw [Fintype.sum_sum_type]
    simp_rw [hleft,hright]
    simp [nsmul_eq_mul]
  let M:=∑i:J,a i*b i
  have hM:M=(u:ℝ)*(a0*x)+(v:ℝ)*(c0*y):=by
    change (∑i:GroupIndex u v,a i*b i)=_
    rw [Fintype.sum_sum_type]
    simp_rw [hleft,hright]
    simp [b,groupAmplitudes,nsmul_eq_mul]
  have st0:=st i0
  change x*M-(k:ℝ)*a0*x^2=lam*((k:ℝ)*S-a0) at st0
  rw [hM] at st0
  have st1:=st j0
  change y*M-(k:ℝ)*c0*y^2=lam*((k:ℝ)*S-c0) at st1
  rw [hM] at st1
  have e5:(a0*x)*((v:ℝ)*(c0*y)-((v:ℝ)-1)*(a0*x))=
      lam*a0*((k:ℝ)*S-a0):=by
    linear_combination a0*st0+(a0*x)^2*hku
  have e6:(c0*y)*((u:ℝ)*(a0*x)-((u:ℝ)-1)*(c0*y))=
      lam*c0*((k:ℝ)*S-c0):=by
    linear_combination c0*st1+(c0*y)^2*hku
  have notSN:¬schmidtK k (noise b lam):=by
    intro hsn
    have hi:i0≠i1:=by
      intro he
      have e:=Sum.inl.inj he
      have z:=congrArg Fin.val e
      change (0:ℕ)=1 at z
      omega
    have hj:j0≠j1:=by
      intro he
      have e:=Sum.inr.inj he
      have z:=congrArg Fin.val e
      change (0:ℕ)=1 at z
      omega
    have hij:i0≠j0:=by simp [i0,j0]
    have hji:i1≠j1:=by simp [i1,j1]
    have aij:a i0=a i1:=(hleft ⟨1,by omega⟩).symm
    have ahl:a j0=a j1:=(hright ⟨1,by omega⟩).symm
    have m:=two_group_moment k (by omega) hcard a b lam (fun i=>(ap i).le)
      hopt hsn i0 i1 j0 j1 hi hj hij hji aij ahl rfl rfl
    change (a0*x-c0*y)^2=lam*(a0-c0)^2 at m
    have ne:a0≠c0:=by
      intro eq
      have me:(c0*x-c0*y)^2=0:=by simpa [eq] using m
      have z:c0*x-c0*y=0:=by
        by_contra nz
        exact (sq_pos_of_ne_zero nz).ne' me
      exact hne (mul_left_cancel₀ c0p.ne' (sub_eq_zero.mp z))
    exact two_group_unscaled_impossible (k:ℝ) (u:ℝ) (v:ℝ) a0 c0
      (a0*x) (c0*y) S lam hku kuR kvR a0p c0p
      (mul_pos a0p hx) (mul_pos c0p hy) lp hS ne e5 e6 m
  have lEq:conjecturedBound k b=lam:=selected_max_exact k hk b a lam
    (fun i=>(ap i).le) an hopt hglobal
  change conjecturedBound k b<randomRobust k b
  rw [lEq]
  exact robustness_strict k hk b bnorm lam notSN

theorem clarisse_II2_false_all_k(k:ℕ)(hk:3≤k):
    conjecturedBound k (explicitAmplitudes k)<
      randomRobust k (explicitAmplitudes k):=by
  have hkR:3≤(k:ℝ):=by exact_mod_cast hk
  have pos:0<(k:ℝ)+7:=by linarith
  let r:=Real.sqrt ((k:ℝ)+7)
  have rp:0<r:=Real.sqrt_pos_of_pos pos
  have rs:r^2=(k:ℝ)+7:=Real.sq_sqrt pos.le
  let x:ℝ:=2/r
  let y:ℝ:=1/r
  have xp:0<x:=div_pos (by norm_num) rp
  have yp:0<y:=one_div_pos.mpr rp
  have xy:y<x:=(div_lt_div_iff_of_pos_right rp).2 (by norm_num)
  have xs:x^2=4/((k:ℝ)+7):=by unfold x;rw [div_pow,rs];norm_num
  have ys:y^2=1/((k:ℝ)+7):=by unfold y;rw [div_pow,rs];norm_num
  have castv:((k-1:ℕ):ℝ)=(k:ℝ)-1:=by rw [Nat.cast_sub (by omega :1≤k),Nat.cast_one]
  have hn:(2:ℝ)*x^2+((k-1:ℕ):ℝ)*y^2=1:=by
    rw [xs,ys,castv]
    field_simp [pos.ne']
    ring
  have sqxy:y^2≤x^2:=by nlinarith only [mul_nonneg (sub_nonneg.mpr xy.le) (add_nonneg xp.le yp.le)]
  have hs:max (x^2) (y^2)<(k:ℝ)*((k:ℝ)-1)*min (x^2) (y^2):=by
    rw [max_eq_left sqxy,min_eq_right sqxy,xs,ys]
    apply (div_lt_iff₀ pos).2
    field_simp [pos.ne']
    nlinarith only [hkR,mul_nonneg (sub_nonneg.mpr hkR) (show 0≤(k:ℝ)+2 by linarith)]
  exact two_amplitude_counterexample k 2 (k-1) (by decide) (by omega) (by omega)
    x y xp yp (ne_of_gt xy) hn hs

theorem explicit_amplitudes_positive(k:ℕ)(i:GroupIndex 2 (k-1)):
    0<explicitAmplitudes k i:=by
  have hp:0<Real.sqrt ((k:ℝ)+7):=Real.sqrt_pos.2 (by positivity)
  rcases i with i|i
  · exact div_pos (by norm_num) hp
  · exact one_div_pos.mpr hp

theorem explicit_amplitudes_normalized(k:ℕ)(hk:3≤k):
    (∑i:GroupIndex 2 (k-1),(explicitAmplitudes k i)^2)=1:=by
  have pos:0<(k:ℝ)+7:=by positivity
  have hs:Real.sqrt ((k:ℝ)+7)≠0:=(Real.sqrt_pos.2 pos).ne'
  have hsq:=Real.sq_sqrt pos.le
  unfold explicitAmplitudes
  rw [group_amp_mass,div_pow,div_pow,hsq]
  norm_num
  rw [Nat.cast_sub (by omega :1≤k),Nat.cast_one]
  field_simp [pos.ne']
  ring

/-- Exact physical unit-state counterexample, all Schmidt ranks k≥3. -/
theorem clarisse_II2_normalized_counterexample_all_k(k:ℕ)(hk:3≤k):
    (∀i,0<explicitAmplitudes k i)∧
    (∑i,(explicitAmplitudes k i)^2)=1∧
    (rho (explicitAmplitudes k)).PosSemidef∧
    (rho (explicitAmplitudes k)).trace=1∧
    0<conjecturedBound k (explicitAmplitudes k)∧
    conjecturedBound k (explicitAmplitudes k)<randomRobust k (explicitAmplitudes k):=by
  let b:=explicitAmplitudes k
  have bn:=explicit_amplitudes_normalized k hk
  have bp:=explicit_amplitudes_positive k
  refine ⟨bp,bn,rho_psd b,rho_trace b bn,?_,clarisse_II2_false_all_k k hk⟩
  have hcard:Fintype.card (GroupIndex 2 (k-1))=k+1:=by
    simp [GroupIndex]
    omega
  have hk2:2≤k:=by omega
  obtain ⟨lam,a,lp,ap,asum,ho,hg⟩:=choose_optimizer k hk2 hcard b bp
  have an:a≠0:=by
    intro e
    rw [e] at asum
    simp at asum
  change 0<conjecturedBound k b
  rw [selected_max_exact k hk2 b a lam (fun i=>(ap i).le) an ho hg]
  exact lp

#print axioms two_amplitude_counterexample
#print axioms clarisse_II2_false_all_k
#print axioms clarisse_II2_normalized_counterexample_all_k
end
end ClarisseII2All
