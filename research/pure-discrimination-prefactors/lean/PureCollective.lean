module
public import PureLocalLimit

@[expose] public section
noncomputable section
namespace PurePrefactor
open scoped BigOperators Topology
open Filter Set Finset
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.unreachableTactic false
set_option maxHeartbeats 6000000
set_option maxRecDepth 4096
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySimpa false

def powerGram {m:ℕ}(Γ:Gram m)(N:ℕ):Gram m:=fun i j=>Γ i j^N
def constantGram (m:ℕ)(s:ℝ):Gram m:=fun i j=>if i=j then 1 else (s:ℂ)
lemma powerGram_unit {m:ℕ}{Γ:Gram m}(h:unitGram Γ)(N:ℕ):unitGram (powerGram Γ N) := by
  intro i;simp [powerGram,h i]
lemma negative_power_norm {m N:ℕ}{r:ℝ}(hr:0≤r){i j:Fin m}(hij:i≠j):
    ‖powerGram (negativeGram m r) N i j‖=r^N := by
  unfold powerGram
  rw [norm_pow,negativeGram_norm hr hij]
lemma negative_power_constant (m N:ℕ)(r:ℝ):
    powerGram (negativeGram m r) N=constantGram m ((-r)^N) := by
  funext i j
  by_cases h:i=j
  · simp [powerGram,negativeGram,constantGram,h]
  · simp [powerGram,negativeGram,constantGram,h,Complex.ofReal_pow,Complex.ofReal_neg]

variable {m:ℕ}[NeZero m]

def collectiveError {Γ:Gram m}{p:Prior m}(M:WeightedStep Γ p):ℝ :=
  ∑y:Fin M.outcomes,mapError (posterior M y)

lemma collectiveError_nonneg {Γ:Gram m}{p:Prior m}(M:WeightedStep Γ p):0≤collectiveError M :=
  sum_nonneg fun y _=>mapError_nonneg (posterior_nonneg M y)

theorem collective_error_lower {r:ℝ}(hr:0≤r)(N:ℕ)
    (M:WeightedStep (powerGram (negativeGram m r) N) (uniformPrior m)):
    r^(2*N)*(((m-1:ℕ):ℝ)/4)≤denominator m (r^N)*collectiveError M := by
  let P:=Plan.branch M (fun y=>Plan.done (posterior M y))
  have h:=actual_plan_error_lower P (uniform_nonneg m)
      (powerGram_unit (negativeGram_unit m r) N) (pow_nonneg hr _)
      (fun i j hij=>negative_power_norm hr hij)
  change (r^N)^(2*1)*C (uniformPrior m)≤
    denominator m ((r^N)^1)*collectiveError M at h
  rw [pow_one,uniform_C,←pow_mul] at h
  simpa [Nat.mul_comm N 2] using h

/-- The explicit square-root Gram amplitude matrix for a constant real
offdiagonal. Its measurement is physical by the exact Gram isometry. -/
def symmetricRow {m:ℕ}(a b:ℝ)(y i:Fin m):ℝ := (if y=i then a else 0)+b

lemma symmetricRow_dot {m:ℕ}(a b:ℝ)(i j:Fin m):
    (∑y:Fin m,symmetricRow a b y i*symmetricRow a b y j)=
      (if i=j then a^2 else 0)+2*a*b+(m:ℝ)*b^2 := by
  unfold symmetricRow
  have he(y:Fin m):
      ((if y=i then a else 0)+b)*((if y=j then a else 0)+b)=
      (if y=i then a else 0)*(if y=j then a else 0)+
        (if y=i then a else 0)*b+
        b*(if y=j then a else 0)+b^2 := by ring
  simp_rw [he,sum_add_distrib]
  have h1:(∑y:Fin m,(if y=i then a else 0)*(if y=j then a else 0))=
      if i=j then a^2 else 0 := by
    rw [sum_eq_single i]
    · by_cases h:i=j <;> simp [h,pow_two]
    · intro y hy hyi;simp [hyi]
    · simp
  have h2:(∑y:Fin m,(if y=i then a else 0)*b)=a*b:=by
    rw [sum_eq_single i]
    · simp
    · intro y hy hyi;simp [hyi]
    · simp
  have h3:(∑y:Fin m,b*(if y=j then a else 0))=b*a:=by
    rw [sum_eq_single j]
    · simp
    · intro y hy hyj;simp [hyj]
    · simp
  rw [h1,h2,h3,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  ring

lemma mapError_le_label (p:Prior m)(y:Fin m):mapError p≤mass p-p y :=
  sub_le_sub_left (winner_max p y) _

theorem symmetric_collective_measure {s:ℝ}(hm:2≤m)(hs0:0≤1+((m-1:ℕ):ℝ)*s)(hs1:s≤1)
    (hd:0<Real.sqrt (1+((m-1:ℕ):ℝ)*s)+Real.sqrt (1-s)):
    ∃ M:WeightedStep (constantGram m s) (uniformPrior m),
      collectiveError M≤((m-1:ℕ):ℝ)*s^2/
        (Real.sqrt (1+((m-1:ℕ):ℝ)*s)+Real.sqrt (1-s))^2 := by
  let a:=Real.sqrt (1-s)
  let c:=Real.sqrt (1+((m-1:ℕ):ℝ)*s)
  let b:ℝ:=(c-a)/(m:ℝ)
  let w:ℝ:=1/(m:ℝ)
  have hmR:0<(m:ℝ):=by exact_mod_cast (show 0<m by omega)
  have hw:0<w:=by positivity
  have ha:a^2=1-s:=Real.sq_sqrt (by linarith)
  have hc:c^2=1+((m-1:ℕ):ℝ)*s:=Real.sq_sqrt hs0
  have hm1:((m-1:ℕ):ℝ)=(m:ℝ)-1:=by
    have hnat:(m-1)+1=m:=Nat.sub_add_cancel (show 1≤m by omega)
    have hcast:((m-1:ℕ):ℝ)+1=(m:ℝ):=by exact_mod_cast hnat
    linarith
  have hb:(m:ℝ)*b=c-a:=by dsimp [b];field_simp
  have hsq:c^2-a^2=(m:ℝ)*s:=by rw [ha,hc,hm1];ring
  have hB:2*a*b+(m:ℝ)*b^2=s:=by
    have he:(m:ℝ)*(2*a*b+(m:ℝ)*b^2)=c^2-a^2:=by
      calc
        _=(a+(m:ℝ)*b)^2-a^2:=by ring
        _=_:=by rw [hb];ring
    apply (mul_left_cancel₀ hmR.ne')
    rw [he,hsq]
  have hbRat:b=s/(c+a):=by
    have hda:0<c+a:=hd
    apply (eq_div_iff hda.ne').mpr
    have hM:(m:ℝ)*(b*(c+a))=(m:ℝ)*s:=by
      calc
        _=((m:ℝ)*b)*(c+a):=by ring
        _=(c-a)*(c+a):=by rw [hb]
        _=c^2-a^2:=by ring
        _=_:=hsq
    exact (mul_left_cancel₀ hmR.ne') hM
  let z(y i:Fin m):ℝ:=Real.sqrt w*symmetricRow a b y i
  have hGram(i j:Fin m):((∑y:Fin m,z y i*z y j:ℝ):ℂ)=
      weightedGram (constantGram m s) (uniformPrior m) i j := by
    have hprod(y:Fin m):z y i*z y j=w*(symmetricRow a b y i*symmetricRow a b y j) := by
      unfold z
      calc
        _=(Real.sqrt w*Real.sqrt w)*(symmetricRow a b y i*symmetricRow a b y j):=by ring
        _=_:=by rw [Real.mul_self_sqrt hw.le]
    simp_rw [hprod,←mul_sum,symmetricRow_dot]
    have he:(if i=j then a^2 else 0)+2*a*b+(m:ℝ)*b^2=if i=j then 1 else s:=by
      by_cases hij:i=j
      · simp [hij,ha] <;> nlinarith only [hB]
      · simp [hij] <;> nlinarith only [hB]
    rw [he]
    unfold weightedGram uniformPrior constantGram
    change ((w*(if i=j then 1 else s):ℝ):ℂ)=
      ((Real.sqrt w*Real.sqrt w:ℝ):ℂ)*(if i=j then 1 else (s:ℂ))
    rw [Real.mul_self_sqrt hw.le,Complex.ofReal_mul]
    by_cases hij:i=j <;> simp [hij]
  let M:=realRows (Γ:=constantGram m s) (p:=uniformPrior m) z hGram
  refine ⟨M,?_⟩
  have hCost(y:Fin m):mapError (fun i=>(z y i)^2)≤((m-1:ℕ):ℝ)*(w*b^2) := by
    have H:=mapError_le_label (fun i=>(z y i)^2) y
    have hs:mass (fun i=>(z y i)^2)-(z y y)^2=
        ∑i∈(univ:Finset (Fin m)).erase y,(z y i)^2 := by
      unfold mass
      rw [←sum_erase_add _ _ (mem_univ y)]
      ring
    change mapError (fun i=>(z y i)^2)≤mass (fun i=>(z y i)^2)-(z y y)^2 at H
    rw [hs] at H
    have hs2:(∑i∈(univ:Finset (Fin m)).erase y,(z y i)^2)=
        ((m-1:ℕ):ℝ)*(w*b^2) := by
      have he(i:Fin m)(hi:i∈(univ:Finset (Fin m)).erase y):(z y i)^2=w*b^2:=by
        simp [z,symmetricRow,Ne.symm (ne_of_mem_erase hi),mul_pow,Real.sq_sqrt hw.le]
      rw [sum_congr rfl he,sum_const,card_erase_of_mem (mem_univ y),
        card_univ,Fintype.card_fin,nsmul_eq_mul]
    rw [hs2] at H
    exact H
  unfold collectiveError M
  rw [realRows_sum]
  calc
    _≤∑y:Fin m,((m-1:ℕ):ℝ)*(w*b^2):=sum_le_sum fun y _=>hCost y
    _=((m-1:ℕ):ℝ)*b^2:=by
      rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
      unfold w
      field_simp <;> ring
    _=_:=by rw [hbRat,div_pow];ring

def collectiveBound (m:ℕ)(r:ℝ)(N:ℕ):ℝ :=
  ((m-1:ℕ):ℝ)/
    (Real.sqrt (1+((m-1:ℕ):ℝ)*(-r)^N)+Real.sqrt (1-(-r)^N))^2

lemma collective_radicals {r:ℝ}(hm:2≤m)(hr:0<r)(hr1:r<1)(hre:r≤1/((m-1:ℕ):ℝ))
    (N:ℕ):
    0≤1+((m-1:ℕ):ℝ)*(-r)^N ∧ (-r)^N≤1 ∧
      0<Real.sqrt (1+((m-1:ℕ):ℝ)*(-r)^N)+Real.sqrt (1-(-r)^N) := by
  cases N with
  | zero=>
    simp only [pow_zero,sub_self,Real.sqrt_zero,add_zero]
    constructor
    · positivity
    · constructor
      · rfl
      · apply Real.sqrt_pos.mpr;positivity
  | succ N=>
    have hp:r^(N+1)≤r:=by
      rw [pow_succ]
      exact (mul_le_mul_of_nonneg_right (pow_le_one_nat hr.le hr1.le N) hr.le).trans_eq (one_mul _)
    have hh:|(-r)^(N+1)|≤r:=by rw [abs_pow,abs_neg,abs_of_nonneg hr.le];exact hp
    have hpos:0<((m-1:ℕ):ℝ):=by exact_mod_cast (show 0<m-1 by omega)
    have hR:((m-1:ℕ):ℝ)*r≤1:=by
      have h: r*((m-1:ℕ):ℝ)≤1:=(le_div_iff₀ hpos).mp hre
      linarith only [h]
    have hlow:0≤1+((m-1:ℕ):ℝ)*(-r)^(N+1):=by
      have h:=mul_le_mul_of_nonneg_left (abs_le.mp hh).1 hpos.le
      linarith only [h,hR]
    have hu:(-r)^(N+1)<1:=(abs_le.mp hh).2.trans_lt hr1
    exact ⟨hlow,hu.le,add_pos_of_nonneg_of_pos (Real.sqrt_nonneg _)
      (Real.sqrt_pos.mpr (by linarith))⟩

theorem collective_measure_upper {r:ℝ}(hm:2≤m)(hr:0<r)(hr1:r<1)(hre:r≤1/((m-1:ℕ):ℝ))
    (N:ℕ):
    ∃ M:WeightedStep (powerGram (negativeGram m r) N) (uniformPrior m),
      collectiveError M/r^(2*N)≤collectiveBound m r N := by
  obtain ⟨h0,h1,hd⟩:=collective_radicals hm hr hr1 hre N
  rw [negative_power_constant]
  obtain ⟨M,hM⟩:=symmetric_collective_measure hm h0 h1 hd
  refine ⟨M,?_⟩
  apply (div_le_iff₀ (pow_pos hr _)).mpr
  have he:((-r)^N)^2=r^(2*N):=by
    rw [←pow_mul,Nat.mul_comm N 2,pow_mul,neg_sq,←pow_mul]
  rw [he] at hM
  calc
    _≤_:=hM
    _=collectiveBound m r N*r^(2*N):=by unfold collectiveBound;ring

lemma collectiveBound_tendsto {r:ℝ}(hr:0<r)(hr1:r<1)(m:ℕ):
    Tendsto (collectiveBound m r) atTop (𝓝 (((m-1:ℕ):ℝ)/4)) := by
  have hs:Tendsto (fun N:ℕ=>(-r)^N) atTop (𝓝 0):=
    tendsto_pow_atTop_nhds_zero_of_abs_lt_one (by rw [abs_neg,abs_of_nonneg hr.le];exact hr1)
  have hC:Tendsto (fun N:ℕ=>Real.sqrt (1+((m-1:ℕ):ℝ)*(-r)^N)) atTop (𝓝 1):=by
    have h: Tendsto (fun N:ℕ=>1+((m-1:ℕ):ℝ)*(-r)^N) atTop (𝓝 1):=by
      simpa using (tendsto_const_nhds (x:=(1:ℝ))).add (hs.const_mul ((m-1:ℕ):ℝ))
    simpa using h.sqrt
  have hA:Tendsto (fun N:ℕ=>Real.sqrt (1-(-r)^N)) atTop (𝓝 1):=by
    have h:Tendsto (fun N:ℕ=>1-(-r)^N) atTop (𝓝 1):=by
      simpa using (tendsto_const_nhds (x:=(1:ℝ))).sub hs
    simpa using h.sqrt
  have hd:Tendsto (fun N:ℕ=>(Real.sqrt (1+((m-1:ℕ):ℝ)*(-r)^N)+
      Real.sqrt (1-(-r)^N))^2) atTop (𝓝 (4:ℝ)):=by
    convert (hC.add hA).pow 2 using 1 <;> norm_num
  exact (tendsto_const_nhds (x:=((m-1:ℕ):ℝ))).div hd (by norm_num)

def collectiveValues (r:ℝ)(N:ℕ):Set ℝ :=
  Set.range (fun M:WeightedStep (powerGram (negativeGram m r) N) (uniformPrior m)=>
    collectiveError M/r^(2*N))
def collectiveNormalized (r:ℝ)(N:ℕ):ℝ:=sInf (collectiveValues (m:=m) r N)

theorem collective_prefactor_limit {r:ℝ}(hm:2≤m)(hr:0<r)(hr1:r<1)(hre:r≤1/((m-1:ℕ):ℝ)):
    Tendsto (collectiveNormalized (m:=m) r) atTop (𝓝 (((m-1:ℕ):ℝ)/4)) := by
  have nonempty(N:ℕ):(collectiveValues (m:=m) r N).Nonempty:=by
    obtain ⟨M,hM⟩:=collective_measure_upper hm hr hr1 hre N
    exact ⟨_,⟨M,rfl⟩⟩
  have bdd(N:ℕ):BddBelow (collectiveValues (m:=m) r N):=by
    refine ⟨0,?_⟩
    intro x hx
    obtain ⟨M,rfl⟩:=hx
    exact div_nonneg (collectiveError_nonneg M) (pow_nonneg hr.le _)
  have lower(N:ℕ):(((m-1:ℕ):ℝ)/4)/denominator m (r^N)≤collectiveNormalized (m:=m) r N:=by
    apply le_csInf (nonempty N)
    intro x hx
    obtain ⟨M,rfl⟩:=hx
    have h:=collective_error_lower hr.le N M
    have hd:0<denominator m (r^N):=lt_of_lt_of_le (by norm_num) (denominator_ge_one m (pow_nonneg hr.le _))
    apply (div_le_div_iff₀ hd (pow_pos hr _)).mpr
    nlinarith only [h]
  have upper(N:ℕ):collectiveNormalized (m:=m) r N≤collectiveBound m r N:=by
    obtain ⟨M,hM⟩:=collective_measure_upper hm hr hr1 hre N
    exact (csInf_le (bdd N) ⟨M,rfl⟩).trans hM
  have hl:Tendsto (fun N:ℕ=>(((m-1:ℕ):ℝ)/4)/denominator m (r^N)) atTop
      (𝓝 (((m-1:ℕ):ℝ)/4)) := by
    have h:=(tendsto_const_nhds (x:=((m-1:ℕ):ℝ)/4)).div
      (denominator_tendsto hr.le hr1 m) (by norm_num)
    have he:((fun _:ℕ=>((m-1:ℕ):ℝ)/4)/(fun N:ℕ=>denominator m (r^N)))=
        (fun N:ℕ=>(((m-1:ℕ):ℝ)/4)/denominator m (r^N)):=by
      funext N
      exact Pi.div_apply _ _ _
    rw [he,div_one] at h
    exact h
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le hl
    (collectiveBound_tendsto hr hr1 m) lower upper

#print axioms symmetric_collective_measure
#print axioms collective_measure_upper
#print axioms collective_prefactor_limit
end PurePrefactor
end

