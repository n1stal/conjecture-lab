module
public import FPIStability
public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Topology.Connected.Basic

@[expose] public section
open scoped Topology Matrix
open Filter Set Metric
namespace A38FPI
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
noncomputable section

abbrev Lattice := Fin 3→ℤ
def shift (k:Lattice) : S3 := fun i=>(k i:ℝ)*(2*Real.pi)

@[simp] theorem shift_zero : shift (0:Lattice)=0 := by
  funext i;simp [shift]
theorem shift_inj : Function.Injective shift := by
  intro k l h
  funext i
  have he:=congrFun h i
  change (k i:ℝ)*(2*Real.pi)=(l i:ℝ)*(2*Real.pi) at he
  have hc: (k i:ℝ)=(l i:ℝ):=mul_right_cancel₀ (by positivity: (2:ℝ)*Real.pi≠0) he
  exact_mod_cast hc

theorem step_shift (α:ℝ) (x:S3) (k:Lattice) :
    step α (x+shift k)=step α x+shift k := by
  have ha:(x+shift k) 0-(x+shift k) 2=(x 0-x 2)+((k 0-k 2:ℤ):ℝ)*(2*Real.pi):=by
    simp only [Pi.add_apply,shift,Int.cast_sub]
    ring
  have h3:g3 ((x+shift k) 0) ((x+shift k) 1) ((x+shift k) 2)=g3 (x 0) (x 1) (x 2):=by
    unfold g3
    rw [ha,Real.cos_add_int_mul_two_pi]
    simp [shift,Real.sin_add_int_mul_two_pi,Real.cos_add_int_mul_two_pi]
  have h2:g2 ((x+shift k) 0) ((x+shift k) 1) ((x+shift k) 2)=g2 (x 0) (x 1) (x 2):=by
    unfold g2
    rw [ha,Real.sin_add_int_mul_two_pi,Real.cos_add_int_mul_two_pi]
    simp [shift,Real.sin_add_int_mul_two_pi,Real.cos_add_int_mul_two_pi]
  funext i
  fin_cases i
  · change (x+shift k) 0+A α-Real.sin ((x+shift k) 0)=x 0+A α-Real.sin (x 0)+shift k 0
    simp [shift,Real.sin_add_int_mul_two_pi] <;> ring
  · change (x+shift k) 1+b α-g3 ((x+shift k) 0) ((x+shift k) 1) ((x+shift k) 2)=x 1+b α-g3 (x 0) (x 1) (x 2)+shift k 1
    rw [h3,Pi.add_apply]
    ring
  · change (x+shift k) 2+d α-g2 ((x+shift k) 0) ((x+shift k) 1) ((x+shift k) 2)=x 2+d α-g2 (x 0) (x 1) (x 2)+shift k 2
    rw [h2,Pi.add_apply]
    ring

theorem step_shift_sub (α:ℝ) (x:S3) (k:Lattice) :
    step α (x-shift k)=step α x-shift k := by
  have h:=step_shift α (x-shift k) k
  rw [sub_add_cancel] at h
  exact eq_sub_of_add_eq h.symm

theorem root_cont : Continuous root := by
  apply continuous_pi
  intro i;fin_cases i <;> simp [root,state3] <;> fun_prop

theorem orbit_cont (n:ℕ) : Continuous (fun α=>orbit α n) := by
  induction n with
  | zero=>simp only [orbit];exact continuous_const
  | succ n ih=>
    apply continuous_pi
    intro i
    fin_cases i <;> simp [orbit,step,A,b,d,g3,g2] <;> fun_prop

def Y (r α:ℝ) : S3 := scaleL r (root α)
def scaledOrbit (r α:ℝ) (k:Lattice) (n:ℕ) : S3 :=
  scaleL r (orbit α n-shift k)

theorem Y_cont (r:ℝ) : Continuous (Y r) := (scaleL r).continuous.comp root_cont
theorem scaledOrbit_cont (r:ℝ) (k:Lattice) (n:ℕ) :
    Continuous (fun α=>scaledOrbit r α k n) :=
  (scaleL r).continuous.comp ((orbit_cont n).sub continuous_const)

theorem Y_fixed (r α:ℝ) (hr:r≠0) :
    scaledBase r (Y r α)+scaleL r (desired α)=Y r α := by
  unfold scaledBase Y
  rw [unscale_scale _ hr,←map_add,←step_base,step_root]

theorem scaledOrbit_succ (r α:ℝ) (k:Lattice) (n:ℕ) (hr:r≠0) :
    scaledOrbit r α k (n+1)=scaledBase r (scaledOrbit r α k n)+scaleL r (desired α) := by
  unfold scaledOrbit scaledBase
  rw [orbit,←step_shift_sub,unscale_scale _ hr,step_base,map_add]

def Basin (α:ℝ) (k:Lattice) : Prop :=
  Tendsto (orbit α) atTop (𝓝 (root α+shift k))

theorem scaled_tendsto_iff (r α:ℝ) (hr:r≠0) (k:Lattice) :
    Tendsto (scaledOrbit r α k) atTop (𝓝 (Y r α)) ↔ Basin α k := by
  constructor
  · intro h
    have h':Tendsto (fun n=>unscaleL r (scaledOrbit r α k n)) atTop
          (𝓝 (unscaleL r (Y r α))) :=
      (unscaleL r).continuous.continuousAt.tendsto.comp h
    simp only [scaledOrbit,Y,unscale_scale _ hr] at h'
    have hh:=h'.add (tendsto_const_nhds (x:=shift k) (f:=atTop))
    simpa only [sub_add_cancel,Basin] using hh
  · intro h
    change Tendsto (orbit α) atTop (𝓝 (root α+shift k)) at h
    have h':Tendsto (fun n=>orbit α n-shift k) atTop (𝓝 (root α)) := by
      have hh:=h.sub (tendsto_const_nhds (x:=shift k) (f:=atTop))
      simpa only [add_sub_cancel_right] using hh
    exact (scaleL r).continuous.continuousAt.tendsto.comp h'

/-- Uniform Lipschitz estimate on a small open ball in scaled coordinates;
the map derivative is independent of the target parameter. -/
theorem local_lip (α:ℝ) (h0:0≤α) (hα:α<Real.pi/6) :
    ∃ r q δ:ℝ, 0<r ∧ 0≤q ∧ q<1 ∧ 0<δ ∧
      ∀ x y:S3, ‖x-Y r α‖<δ → ‖y-Y r α‖<δ →
        ‖scaledBase r x-scaledBase r y‖≤q*‖x-y‖ := by
  obtain ⟨r,hr,hd⟩:=scale_contraction α h0 hα
  let q:ℝ:=(1+‖fderiv ℝ (scaledBase r) (Y r α)‖)/2
  have hq0:0≤q:=by positivity
  have hq1:q<1:=by dsimp [q,Y];linarith
  have hdq:‖fderiv ℝ (scaledBase r) (Y r α)‖<q:=by dsimp [q,Y];linarith
  let U : Set S3 := {x | ‖fderiv ℝ (scaledBase r) x‖<q}
  have hU:IsOpen U := isOpen_lt ((scaled_smooth r).continuous_fderiv (by norm_num)).norm continuous_const
  obtain ⟨δ,hδ,hsub⟩:=Metric.isOpen_iff.mp hU (Y r α) hdq
  refine ⟨r,q,δ,hr,hq0,hq1,hδ,?_⟩
  intro x y hx hy
  have hx':x∈Metric.ball (Y r α) δ:=by simpa [Metric.mem_ball,dist_eq_norm] using hx
  have hy':y∈Metric.ball (Y r α) δ:=by simpa [Metric.mem_ball,dist_eq_norm] using hy
  have hb:∀ z∈Metric.ball (Y r α) δ, ‖fderiv ℝ (scaledBase r) z‖≤q:=
    fun z hz=>le_of_lt (hsub hz)
  exact Convex.norm_image_sub_le_of_norm_fderiv_le
    (fun z _=>(scaled_smooth r).differentiable (by norm_num) z) hb
    (convex_ball _ _) hy' hx'

/-- Entry into the scaled local contraction ball forces convergence, uniformly
over nearby target parameters and arbitrary lattice lifts. -/
theorem converges_from_entry (α0 β r q δ:ℝ) (k:Lattice) (N:ℕ)
    (hr:0<r) (hq0:0≤q) (hq1:q<1) (hδ:0<δ)
    (hLip:∀ x y:S3, ‖x-Y r α0‖<δ→‖y-Y r α0‖<δ→
      ‖scaledBase r x-scaledBase r y‖≤q*‖x-y‖)
    (hY:‖Y r β-Y r α0‖<δ/3)
    (hentry:‖scaledOrbit r β k N-Y r β‖<δ/3) :
    Basin β k := by
  apply (scaled_tendsto_iff r β hr.ne' k).mp
  let e:ℝ:=‖scaledOrbit r β k N-Y r β‖
  have he0:0≤e:=norm_nonneg _
  have hrec:∀ j:ℕ, ‖scaledOrbit r β k (N+j)-Y r β‖<δ/3 ∧
      ‖scaledOrbit r β k (N+j)-Y r β‖≤q^j*e := by
    intro j
    induction j with
    | zero=>
      rw [Nat.add_zero,pow_zero,one_mul]
      exact ⟨hentry,le_rfl⟩
    | succ j ih=>
      let x:=scaledOrbit r β k (N+j)
      have hx:‖x-Y r α0‖<δ:=by
        calc
          _ = ‖(x-Y r β)+(Y r β-Y r α0)‖ :=by congr 1;abel
          _ ≤ ‖x-Y r β‖+‖Y r β-Y r α0‖:=norm_add_le _ _
          _ < δ:=by dsimp [x];linarith [ih.1,hY]
      have hy:‖Y r β-Y r α0‖<δ:=by linarith
      have hs:‖scaledOrbit r β k (N+(j+1))-Y r β‖≤q*‖x-Y r β‖:=by
        have heq:scaledOrbit r β k (N+(j+1))-Y r β=
            scaledBase r x-scaledBase r (Y r β):=by
          rw [show N+(j+1)=N+j+1 by omega,scaledOrbit_succ _ _ _ _ hr.ne']
          change scaledBase r x+scaleL r (desired β)-Y r β=_
          have hfix:=Y_fixed r β hr.ne'
          calc
            _ = (scaledBase r x+scaleL r (desired β))-
                 (scaledBase r (Y r β)+scaleL r (desired β)):=by rw [hfix]
            _ = _:=by abel
        rw [heq]
        exact hLip x (Y r β) hx hy
      constructor
      · exact hs.trans_lt ((mul_le_of_le_one_left (norm_nonneg _) hq1.le).trans_lt ih.1)
      · calc
          _ ≤ q*(q^j*e):=hs.trans (mul_le_mul_of_nonneg_left ih.2 hq0)
          _ = q^(j+1)*e:=by rw [pow_succ];ring
  apply Metric.tendsto_atTop.mpr
  intro ε hε
  have hp:Tendsto (fun j:ℕ=>q^j*e) atTop (𝓝 0) :=
    by simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq1).mul_const e
  obtain ⟨J,hJ⟩:=Metric.tendsto_atTop.mp hp ε hε
  refine ⟨N+J,?_⟩
  intro n hn
  let j:=n-N
  have hj:J≤j:=by dsimp [j];omega
  have hn':N+j=n:=by dsimp [j];omega
  have hh:=hJ j hj
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (mul_nonneg (pow_nonneg hq0 _) he0)] at hh
  rw [dist_eq_norm,←hn']
  exact (hrec j).2.trans_lt hh

theorem basin_interior (α:ℝ) (h0:0≤α) (hα:α<Real.pi/6) (k:Lattice)
    (hB:Basin α k) : α∈interior {β:ℝ | Basin β k} := by
  obtain ⟨r,q,δ,hr,hq0,hq1,hδ,hLip⟩:=local_lip α h0 hα
  have hh: Tendsto (scaledOrbit r α k) atTop (𝓝 (Y r α)) :=
    (scaled_tendsto_iff _ _ hr.ne' _).mpr hB
  obtain ⟨N,hN⟩:=Metric.tendsto_atTop.mp hh (δ/3) (by positivity)
  let U:Set ℝ:={β | ‖Y r β-Y r α‖<δ/3 ∧
    ‖scaledOrbit r β k N-Y r β‖<δ/3}
  have hU:IsOpen U := (isOpen_lt (((Y_cont r).sub continuous_const).norm) continuous_const).inter
    (isOpen_lt (((scaledOrbit_cont r k N).sub (Y_cont r)).norm) continuous_const)
  have hm:α∈U:=by
    refine ⟨by simpa using (show (0:ℝ)<δ/3 by positivity),?_⟩
    simpa [dist_eq_norm] using hN N le_rfl
  apply mem_interior_iff_mem_nhds.mpr
  apply Filter.mem_of_superset (hU.mem_nhds hm)
  intro β hβ
  exact converges_from_entry α β r q δ k N hr hq0 hq1 hδ hLip hβ.1 hβ.2

def CloseToLattice (α:ℝ) : Prop :=
  ∀ ε:ℝ, 0<ε→∃ n:ℕ,∃ k:Lattice, ‖orbit α n-(root α+shift k)‖<ε

theorem close_implies_basin (α:ℝ) (h0:0≤α) (hα:α<Real.pi/6)
    (h:CloseToLattice α) : ∃ k:Lattice,Basin α k := by
  obtain ⟨r,q,δ,hr,hq0,hq1,hδ,hLip⟩:=local_lip α h0 hα
  let ε:ℝ:=(δ/3)/(1+‖scaleL r‖)
  have hε:0<ε:=by dsimp [ε];positivity
  obtain ⟨N,k,hN⟩:=h ε hε
  have heq:scaledOrbit r α k N-Y r α=scaleL r (orbit α N-(root α+shift k)):=by
    unfold scaledOrbit Y
    rw [←map_sub]
    congr 1;abel
  have hentry:‖scaledOrbit r α k N-Y r α‖<δ/3:=by
    rw [heq]
    calc
      _ ≤ ‖scaleL r‖*‖orbit α N-(root α+shift k)‖ := (scaleL r).le_opNorm _
      _ ≤ ‖scaleL r‖*ε:=mul_le_mul_of_nonneg_left hN.le (norm_nonneg _)
      _ < (1+‖scaleL r‖)*ε:=by nlinarith [hε]
      _ = δ/3:=by dsimp [ε];field_simp [show (1:ℝ)+‖scaleL r‖≠0 by positivity]
  refine ⟨k,converges_from_entry α α r q δ k N hr hq0 hq1 hδ hLip ?_ hentry⟩
  simpa using (show (0:ℝ)<δ/3 by positivity)

theorem basin_disjoint (α:ℝ) {k l:Lattice} (hk:Basin α k) (hl:Basin α l) : k=l := by
  apply shift_inj
  have he:=tendsto_nhds_unique hk hl
  exact add_left_cancel he

theorem root_zero : root 0=0 := by
  funext i;fin_cases i <;> simp [root,state3]
theorem orbit_zero (n:ℕ) : orbit 0 n=0 := by
  induction n with
  | zero=>rfl
  | succ n ih=>rw [orbit,ih,←root_zero,step_root]
theorem basin_zero : Basin 0 0 := by
  unfold Basin
  rw [show orbit 0=(fun _=>0) by funext n; exact orbit_zero n,root_zero,shift_zero,zero_add]
  exact tendsto_const_nhds

theorem noncanonical_barrier (α:ℝ) (hα:α<Real.pi/6) (hb:0<b α)
    (N:ℕ) (hN:(orbit α N) 1≥2*Real.pi) : ¬Basin α 0 := by
  intro hB
  have hh:∀ j:ℕ,(orbit α (N+j)) 1≥2*Real.pi:=by
    intro j;induction j with
    | zero=>simpa
    | succ j ih=>
      rw [show N+(j+1)=N+j+1 by omega,orbit]
      exact le_trans (by linarith) (top_barrier α _ ih hb)
  have ht:=((continuous_apply (1:Fin 3)).tendsto (root α+shift 0)).comp hB
  have hv:Tendsto (fun n=>(orbit α n) 1) atTop (𝓝 (2*α)):=by
    simpa [Function.comp_def,root,state3] using ht
  have hEv: ∀ᶠ n in atTop, 2*Real.pi≤(orbit α n) 1 := eventually_atTop.mpr ⟨N,fun n hn=>by
    have he:N+(n-N)=n:=by omega
    simpa [he] using hh (n-N)⟩
  have hle:=ge_of_tendsto hv hEv
  linarith [Real.pi_pos]

/-- Connected attraction basins cannot change winding label if every target
gets arbitrarily close to the maximal lattice. -/
theorem connected_counterexample (αstar:ℝ) (hstar0:0<αstar) (hstar:αstar<Real.pi/6)
    (hbad:¬Basin αstar 0) :
    ∃ α:ℝ,0<α ∧ α≤αstar ∧ ¬CloseToLattice α := by
  by_contra! h
  let I:Set ℝ:=Set.Icc 0 αstar
  let U:Set ℝ:=interior {β | Basin β 0}
  let V:Set ℝ:=⋃ k:{k:Lattice // k≠0},interior {β | Basin β k.val}
  have hU:IsOpen U:=isOpen_interior
  have hV:IsOpen V:=isOpen_iUnion fun _=>isOpen_interior
  have hd:Disjoint U V:=by
    rw [Set.disjoint_left]
    intro β hβ hβ'
    obtain ⟨k,hk⟩:=Set.mem_iUnion.mp hβ'
    have h0:Basin β 0:=interior_subset hβ
    have hk':Basin β k.val:=interior_subset hk
    exact k.property (basin_disjoint β hk' h0)
  have hzero: (0:ℝ)∈U:=basin_interior 0 le_rfl (by positivity) 0 basin_zero
  have hcover:I⊆U∪V:=by
    intro α hα
    have h0:0≤α:=hα.1
    have hlt:α<Real.pi/6:=hα.2.trans_lt hstar
    by_cases he:α=0
    · exact Or.inl (he ▸ hzero)
    have hp:0<α:=lt_of_le_of_ne h0 (Ne.symm he)
    obtain ⟨k,hk⟩:=close_implies_basin α h0 hlt (h α hp hα.2)
    have hi:=basin_interior α h0 hlt k hk
    by_cases hk0:k=0
    · subst k
      exact Or.inl hi
    · exact Or.inr (Set.mem_iUnion.mpr ⟨⟨k,hk0⟩,hi⟩)
  have hI:IsPreconnected I:=isPreconnected_Icc
  have hIU:I⊆U:=hI.subset_left_of_subset_union hU hV hd hcover
    ⟨0,⟨le_rfl,hstar0.le⟩,hzero⟩
  exact hbad (interior_subset (hIU ⟨hstar0.le,le_rfl⟩))

#print axioms connected_counterexample
#print axioms close_implies_basin
end
end A38FPI
