module
public import PurePrefixLimit

@[expose] public section
noncomputable section
namespace PurePrefactor
open scoped BigOperators
open Finset
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.unreachableTactic false
set_option maxHeartbeats 6000000
set_option maxRecDepth 4096
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySimpa false

lemma sum_sqrt_Cauchy {ι:Type*}[Fintype ι](a b:ι→ℝ)
    (ha:∀i,0≤a i)(hb:∀i,0≤b i):
    (∑i,Real.sqrt (a i)*Real.sqrt (b i))≤Real.sqrt (∑i,a i)*Real.sqrt (∑i,b i) := by
  have H:=sum_mul_sq_le_sq_mul_sq (univ:Finset ι) (fun i=>Real.sqrt (a i)) (fun i=>Real.sqrt (b i))
  simp_rw [Real.sq_sqrt (ha _),Real.sq_sqrt (hb _)] at H
  apply (sq_le_sq₀ (sum_nonneg (fun _ _=>by positivity)) (by positivity)).mp
  rw [mul_pow,Real.sq_sqrt (sum_nonneg fun i _=>ha i),
    Real.sq_sqrt (sum_nonneg fun i _=>hb i)]
  exact H

variable {m N:ℕ}{Γ:Gram m}{p:Prior m}

theorem plan_Cauchy (P:Plan Γ N p)(hp:PositivePrior p)(f g:Prior m→ℝ)
    (hf:∀q,PositivePrior q→0≤f q)(hg:∀q,PositivePrior q→0≤g q):
    total (fun q=>Real.sqrt (f q)*Real.sqrt (g q)) P≤
      Real.sqrt (total f P)*Real.sqrt (total g P) := by
  induction P with
  | done q=>rfl
  | branch M Q ih=>
    simp only [total]
    calc
      _≤∑y:Fin M.outcomes,Real.sqrt (total f (Q y))*Real.sqrt (total g (Q y)):=
        sum_le_sum (fun y _=>ih y (posterior_nonneg M y))
      _≤_:=sum_sqrt_Cauchy _ _
        (fun y=>total_nonneg (Q y) (posterior_nonneg M y) hf)
        (fun y=>total_nonneg (Q y) (posterior_nonneg M y) hg)

theorem plan_pair_fidelity (P:Plan Γ N p)(hp:PositivePrior p){r:ℝ}(hr:0≤r)
    (i j:Fin m)(hov:‖Γ i j‖=r):
    r^N*Real.sqrt (p i)*Real.sqrt (p j)≤
      total (fun q=>Real.sqrt (q i)*Real.sqrt (q j)) P := by
  induction P with
  | done q=>simp [total]
  | @branch n q M Q ih=>
    simp only [total]
    have hstep:=posterior_fidelity M i j
    rw [hov] at hstep
    calc
      _=r^n*(Real.sqrt (q i)*Real.sqrt (q j)*r):=by rw [pow_succ];ring
      _≤r^n*(∑y:Fin M.outcomes,Real.sqrt (posterior M y i)*Real.sqrt (posterior M y j)):=
        mul_le_mul_of_nonneg_left hstep (pow_nonneg hr _)
      _=∑y:Fin M.outcomes,r^n*Real.sqrt (posterior M y i)*Real.sqrt (posterior M y j):=by
        rw [mul_sum]
        apply sum_congr rfl
        intro y _
        ring
      _≤_:=sum_le_sum fun y _=>ih y (posterior_nonneg M y)

def rowWrong (E:Fin m→Fin m→ℝ)(i:Fin m):ℝ := ∑j,if i≠j then E i j else 0
def wrongMass (E:Fin m→Fin m→ℝ):ℝ := ∑i,rowWrong E i

lemma wrongMass_nonneg {E:Fin m→Fin m→ℝ}(hE:∀i j,0≤E i j):0≤wrongMass E :=
  sum_nonneg fun i _=>sum_nonneg fun j _=>by split_ifs <;> simp [hE]

variable [NeZero m]

def decisionMass (P:Plan Γ N p)(i j:Fin m):ℝ :=
  total (fun q=>if winner q=j then q i else 0) P

lemma decisionMass_nonneg (P:Plan Γ N p)(hp:PositivePrior p)(i j:Fin m):
    0≤decisionMass P i j := total_nonneg P hp fun q hq=>by
      split_ifs
      · exact hq i
      · norm_num

lemma decisionMass_row (P:Plan Γ N p)(hp:PositivePrior p)(hg:unitGram Γ)(i:Fin m):
    (∑j:Fin m,decisionMass P i j)=p i := by
  unfold decisionMass
  rw [←total_sum]
  have he:(fun q:Prior m=>∑j:Fin m,if winner q=j then q i else 0)=fun q=>q i := by
    funext q
    simp
  rw [he,total_label P hp hg]

lemma decisionMass_error (P:Plan Γ N p)(hp:PositivePrior p)(hg:unitGram Γ):
    wrongMass (decisionMass P)=total mapError P := by
  have hr(i:Fin m):rowWrong (decisionMass P) i=p i-decisionMass P i i := by
    unfold rowWrong
    have he:(∑j:Fin m,if i≠j then decisionMass P i j else 0)=
        ∑j∈(univ:Finset (Fin m)).erase i,decisionMass P i j := by
      rw [←sum_erase_add _ _ (mem_univ i)]
      simp only [ne_eq,eq_self,not_true_eq_false,ite_false,add_zero]
      apply sum_congr rfl
      intro j hj
      rw [ite_eq_left (Ne.symm (ne_of_mem_erase hj))]
    rw [he]
    have H:(∑j∈(univ:Finset (Fin m)).erase i,decisionMass P i j)+decisionMass P i i=
        ∑j:Fin m,decisionMass P i j:=sum_erase_add _ _ (mem_univ i)
    rw [decisionMass_row P hp hg i] at H
    linarith
  unfold wrongMass
  simp_rw [hr]
  rw [sum_sub_distrib]
  change mass p-(∑i:Fin m,total (fun q=>if winner q=i then q i else 0) P)=_
  rw [←total_sum]
  have he:(fun q:Prior m=>∑i:Fin m,if winner q=i then q i else 0)=fun q=>q (winner q) := by
    funext q
    simp
  rw [he]
  unfold mapError
  rw [total_sub,total_mass P hp hg]

/-- Grouping the genuine adaptive outcome histories by their final MAP
label cannot decrease the classical square-root overlap. -/
theorem decisionMass_fidelity (P:Plan Γ N p)(hp:PositivePrior p){r:ℝ}(hr:0≤r)
    (i j:Fin m)(hov:‖Γ i j‖=r):
    r^N*Real.sqrt (p i)*Real.sqrt (p j)≤
      ∑k:Fin m,Real.sqrt (decisionMass P i k)*Real.sqrt (decisionMass P j k) := by
  have h0:=plan_pair_fidelity P hp hr i j hov
  let f(k:Fin m)(q:Prior m):ℝ:=if winner q=k then q i else 0
  let g(k:Fin m)(q:Prior m):ℝ:=if winner q=k then q j else 0
  have he:(fun q:Prior m=>Real.sqrt (q i)*Real.sqrt (q j))=
      fun q=>∑k:Fin m,Real.sqrt (f k q)*Real.sqrt (g k q):=by
    funext q
    have h(k:Fin m):Real.sqrt (f k q)*Real.sqrt (g k q)=
        if winner q=k then Real.sqrt (q i)*Real.sqrt (q j) else 0 := by
      by_cases hk:winner q=k <;> simp [f,g,hk]
    simp_rw [h]
    simp
  rw [he,total_sum] at h0
  apply h0.trans
  apply sum_le_sum
  intro k _
  have hf:∀q,PositivePrior q→0≤f k q:=by
    intro q hq
    unfold f
    split_ifs
    · exact hq i
    · norm_num
  have hg:∀q,PositivePrior q→0≤g k q:=by
    intro q hq
    unfold g
    split_ifs
    · exact hq j
    · norm_num
  exact plan_Cauchy P hp (f k) (g k) hf hg

lemma two_sqrt_Cauchy {a b c d:ℝ}(ha:0≤a)(hb:0≤b)(hc:0≤c)(hd:0≤d):
    Real.sqrt a*Real.sqrt c+Real.sqrt b*Real.sqrt d≤
      Real.sqrt (a+b)*Real.sqrt (c+d) := by
  let x:Bool→ℝ:=fun z=>if z then b else a
  let y:Bool→ℝ:=fun z=>if z then d else c
  have hx(z:Bool):0≤x z:=by cases z <;> simp [x,ha,hb]
  have hy(z:Bool):0≤y z:=by cases z <;> simp [y,hc,hd]
  simpa [x,y,Fintype.sum_bool,add_comm] using sum_sqrt_Cauchy x y hx hy

lemma square_positive_part_bound {x y z:ℝ}(hx:0≤x)(hy:0≤y)(hz:0≤z)(h:x≤y+z):
    x^2-2*x*z≤y^2 := by
  by_cases hh:x≤z
  · nlinarith only [mul_nonneg hx (sub_nonneg.mpr hh),mul_nonneg hx hz,sq_nonneg y]
  · have hp:0≤x-z:=by linarith
    have hle:x-z≤y:=by linarith
    have hsq:=pow_le_pow_left₀ hp hle 2
    nlinarith only [hsq,sq_nonneg z]

/-- Uniform all-prior multi-hypothesis lower bound from actual decision
probabilities and the pairwise square-root fidelity. -/
theorem confusion_pair_lower {E:Fin m→Fin m→ℝ}
    (hp:PositivePrior p)(hE:∀i j,0≤E i j)(hrows:∀i,(∑j,E i j)=p i)
    {ρ:ℝ}(hρ:0≤ρ)
    (hF:∀i j:Fin m,i≠j→ρ*Real.sqrt (p i)*Real.sqrt (p j)≤
      ∑k:Fin m,Real.sqrt (E i k)*Real.sqrt (E j k))
    (i j:Fin m)(hij:i≠j):
    ρ^2*harm (p i) (p j)≤E i j+E j i+wrongMass E*ρ/2 := by
  let S:Finset (Fin m):=(univ.erase i).erase j
  let e:=wrongMass E
  have he:0≤e:=wrongMass_nonneg hE
  have hEi:E i i≤p i:=by
    rw [←hrows i];exact single_le_sum (fun k _=>hE i k) (mem_univ i)
  have hEj:E j j≤p j:=by
    rw [←hrows j];exact single_le_sum (fun k _=>hE j k) (mem_univ j)
  have hS(k:Fin m)(hk:k∈S):k≠i∧k≠j:=
    ⟨ne_of_mem_erase (mem_of_mem_erase hk),ne_of_mem_erase hk⟩
  have tailRow(l:Fin m)(hl:l=i∨l=j):(∑k∈S,E l k)≤rowWrong E l:=by
    have H:(∑k∈S,E l k)=∑k∈S,if l≠k then E l k else 0 := by
      apply sum_congr rfl
      intro k hk
      have hne:l≠k:=by rcases hl with rfl|rfl;exact (hS k hk).1.symm;exact (hS k hk).2.symm
      rw [ite_eq_left hne]
    rw [H]
    unfold rowWrong
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _)
      (fun k _ _=>by split_ifs <;> simp [hE])
  have hrowsum:rowWrong E i+rowWrong E j≤e:=by
    have hh:(∑k∈({i,j}:Finset (Fin m)),rowWrong E k)=rowWrong E i+rowWrong E j:=by
      simp [hij]
    rw [←hh]
    unfold e wrongMass
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _)
      (fun k _ _=>sum_nonneg fun l _=>by split_ifs <;> simp [hE])
  have htail:(∑k∈S,Real.sqrt (E i k)*Real.sqrt (E j k))≤e/2 := by
    have hh:(∑k∈S,Real.sqrt (E i k)*Real.sqrt (E j k))≤
        ∑k∈S,(E i k+E j k)/2 :=
      sum_le_sum fun k _=>sqrt_pair_le_half (hE i k) (hE j k)
    rw [←sum_div,sum_add_distrib] at hh
    linarith only [hh,tailRow i (Or.inl rfl),tailRow j (Or.inr rfl),hrowsum]
  let f(k:Fin m):ℝ:=Real.sqrt (E i k)*Real.sqrt (E j k)
  have hsum:(∑k:Fin m,f k)=(∑k∈S,f k)+f i+f j := by
    have hmem:j∈(univ:Finset (Fin m)).erase i:=mem_erase.mpr ⟨hij.symm,mem_univ j⟩
    rw [←sum_erase_add _ _ (mem_univ i),←sum_erase_add _ _ hmem]
    change ((∑k∈S,f k)+f j)+f i=_
    ring
  have hi:f i≤Real.sqrt (p i)*Real.sqrt (E j i):=
    mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hEi) (Real.sqrt_nonneg _)
  have hj:f j≤Real.sqrt (p j)*Real.sqrt (E i j):=by
    unfold f
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hEj) (Real.sqrt_nonneg _)
  have hcs:=two_sqrt_Cauchy (hp i) (hp j) (hE j i) (hE i j)
  let x:=ρ*Real.sqrt (p i)*Real.sqrt (p j)
  let A:=p i+p j
  let B':=E i j+E j i
  let y:=Real.sqrt A*Real.sqrt B'
  have hx:0≤x:=by dsimp [x];positivity
  have hA:0≤A:=add_nonneg (hp i) (hp j)
  have hB:0≤B':=add_nonneg (hE i j) (hE j i)
  have hy:0≤y:=by dsimp [y];positivity
  have hxy:x≤y+e/2:=by
    have hh:=hF i j hij
    change x≤∑k,f k at hh
    rw [hsum] at hh
    change (∑k∈S,f k)≤e/2 at htail
    rw [add_comm (E j i) (E i j)] at hcs
    change _≤y at hcs
    linarith only [hh,hi,hj,htail,hcs]
  have hsq:=square_positive_part_bound hx hy (by positivity : 0≤e/2) hxy
  have hx2:x^2=ρ^2*p i*p j:=by
    dsimp [x]
    rw [show ρ*Real.sqrt (p i)*Real.sqrt (p j)=ρ*(Real.sqrt (p i)*Real.sqrt (p j)) by ring,
      mul_pow,sqrt_pair_sq (hp i) (hp j)]
    ring
  have hy2:y^2=A*B':=sqrt_pair_sq hA hB
  have hxA:x≤ρ*A/2:=by
    have H:=mul_le_mul_of_nonneg_left (sqrt_pair_le_half (hp i) (hp j)) hρ
    dsimp [x,A] at *
    nlinarith only [H]
  have heX:=mul_le_mul_of_nonneg_left hxA he
  rw [hx2,hy2] at hsq
  by_cases hA0:A=0
  · have hden:p i+p j=0:=hA0
    simp [harm,hden] <;> positivity
  · have hApos:0<A:=lt_of_le_of_ne hA (Ne.symm hA0)
    have hprod:ρ^2*p i*p j≤A*(B'+e*ρ/2):=by
      nlinarith only [hsq,heX]
    have hd:(ρ^2*harm (p i) (p j))*A=ρ^2*p i*p j:=by
      have hden:p i+p j≠0:=hA0
      change (ρ^2*harm (p i) (p j))*(p i+p j)=ρ^2*p i*p j
      unfold harm
      field_simp [hden] <;> ring
    apply (mul_le_mul_iff_of_pos_right hApos).mp
    rw [hd]
    change _≤(B'+e*ρ/2)*A
    nlinarith only [hprod]

lemma pairTotal_wrong {E:Fin m→Fin m→ℝ}:
    pairTotal (fun i j=>E i j+E j i)=wrongMass E := by
  unfold pairTotal wrongMass rowWrong
  have h(i j:Fin m):(if i≠j then E i j+E j i else 0)=
      (if i≠j then E i j else 0)+(if i≠j then E j i else 0) := by split_ifs <;> simp
  simp_rw [h,sum_add_distrib]
  have hswap:(∑i:Fin m,∑j:Fin m,if i≠j then E j i else 0)=
      ∑i:Fin m,∑j:Fin m,if i≠j then E i j else 0 := by
    rw [sum_comm]
    apply sum_congr rfl
    intro i _
    apply sum_congr rfl
    intro j _
    by_cases h:i=j
    · subst j;simp
    · simp [h,Ne.symm h]
  rw [hswap]
  ring

def denominator (m:ℕ)(ρ:ℝ):ℝ := 1+(m:ℝ)*((m-1:ℕ):ℝ)*ρ/4

theorem confusion_total_lower {E:Fin m→Fin m→ℝ}
    (hp:PositivePrior p)(hE:∀i j,0≤E i j)(hrows:∀i,(∑j,E i j)=p i)
    {ρ:ℝ}(hρ:0≤ρ)
    (hF:∀i j:Fin m,i≠j→ρ*Real.sqrt (p i)*Real.sqrt (p j)≤
      ∑k:Fin m,Real.sqrt (E i k)*Real.sqrt (E j k)):
    ρ^2*C p≤denominator m ρ*wrongMass E := by
  have h:=pairTotal_mono (fun i j hij=>confusion_pair_lower hp hE hrows hρ hF i j hij)
  rw [pairTotal_smul,pairTotal_add,pairTotal_wrong,pairTotal_const] at h
  unfold C denominator
  nlinarith only [h]

theorem actual_plan_error_lower {r:ℝ}(P:Plan Γ N p)(hp:PositivePrior p)(hg:unitGram Γ)
    (hr:0≤r)(hov:∀i j:Fin m,i≠j→‖Γ i j‖=r):
    r^(2*N)*C p≤denominator m (r^N)*total mapError P := by
  have H:=confusion_total_lower (E:=decisionMass P) hp
    (decisionMass_nonneg P hp) (decisionMass_row P hp hg) (pow_nonneg hr N)
    (fun i j hij=>decisionMass_fidelity P hp hr i j (hov i j hij))
  rw [decisionMass_error P hp hg] at H
  simpa [show 2*N=N*2 by omega,pow_mul] using H

/-- Granting any remaining measurement power is unnecessary for this
lower bound: the actual suffix adaptive tree already has the required
multi-hypothesis decision inequality at every prefix. -/
theorem actual_prefix_error_lower {r:ℝ}(P:Plan Γ N p)(hp:PositivePrior p)(hg:unitGram Γ)
    (hr:0≤r)(hov:∀i j:Fin m,i≠j→‖Γ i j‖=r)(k:ℕ)(hk:k≤N):
    r^(2*(N-k))*layer C P k≤denominator m (r^(N-k))*total mapError P := by
  induction P generalizing k with
  | done q=>
    have h:k=0:=by omega
    subst k
    simpa [layer_zero] using actual_plan_error_lower (Plan.done (Γ:=Γ) q) hp hg hr hov
  | @branch n q M Q ih=>
    cases k with
    | zero=>simpa [layer_zero] using actual_plan_error_lower (Plan.branch M Q) hp hg hr hov
    | succ k=>
      have he:n+1-(k+1)=n-k:=by omega
      rw [he]
      simp only [layer,total,mul_sum]
      exact sum_le_sum (fun y _=>ih y (posterior_nonneg M y) k (by omega))

#print axioms confusion_total_lower
#print axioms actual_plan_error_lower
#print axioms actual_prefix_error_lower
end PurePrefactor
end

