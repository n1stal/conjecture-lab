module
public import VolumeChambers
public import QubitFaceSeparation
@[expose] public section
open Finset Matrix MeasureTheory Set Filter
open scoped BigOperators ENNReal Topology ComplexConjugate ComplexOrder
namespace AbsoluteVolume
noncomputable section
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.style.haveILetI false
set_option linter.unnecessarySimpa false
set_option linter.unreachableTactic false
set_option maxHeartbeats 3600000

theorem diagState_continuous(m n:ℕ):Continuous (@diagState m n):=by
  apply continuous_matrix
  intro p q
  by_cases h:p=q
  · subst q
    simpa [diagState,Matrix.diagonal_apply,Function.comp_def] using Complex.continuous_ofReal.comp
      (continuous_apply (coord m n p))
  · simpa [diagState,Matrix.diagonal_apply,h] using (continuous_const : Continuous (fun _:Fin (physDim m n)→ℝ=>(0:ℂ)))

theorem absSep_closed(m n:ℕ):IsClosed {x:Fin (physDim m n)→ℝ|absSep x}:=by
  have e:{x:Fin (physDim m n)→ℝ|absSep x}=
    ⋂ U:unitary (Phys m n),(fun x=>(U:Phys m n)*diagState x*(U:Phys m n)ᴴ) ⁻¹'
      {X:Phys m n|PPTBoundary.Separable X}:=by ext x;simp [absSep]
  rw [e]
  apply isClosed_iInter;intro U
  exact QubitCollar.separable_closed.preimage
    ((continuous_const.mul (diagState_continuous m n)).mul continuous_const)

theorem absPPT_closed(m n:ℕ):IsClosed {x:Fin (physDim m n)→ℝ|absPPT x}:=by
  have e:{x:Fin (physDim m n)→ℝ|absPPT x}=
    ⋂ U:unitary (Phys m n),(fun x=> HildebrandPhysical.pt ((U:Phys m n)*diagState x*(U:Phys m n)ᴴ)) ⁻¹'
      {X:Phys m n|X.PosSemidef}:=by ext x;simp [absPPT]
  rw [e]
  apply isClosed_iInter;intro U
  have hPSD:IsClosed {X:Phys m n|X.PosSemidef}:=isClosed_setOfPred_posSemidef
  exact hPSD.preimage
    (PPTBoundary.pt_cont_pos.comp ((continuous_const.mul (diagState_continuous m n)).mul continuous_const))

theorem spectralCAS_closed(m D:ℕ):IsClosed {x:Fin D→ℝ|spectralCAS m x}:=by
  have e:{x:Fin D→ℝ|spectralCAS m x}=
      ⋂ r:Fin D,⋂ s:Fin D,{x:Fin D→ℝ|alpha m*(x r-x s)≤ x s}:=by ext x;simp [spectralCAS]
  rw [e]
  apply isClosed_iInter;intro r;apply isClosed_iInter;intro s
  exact isClosed_le (by fun_prop) (continuous_apply s)

/-- Exact source spectral ratio characterization of CAS on normalized
nonnegative spectra; a zero minimum would contradict trace one. -/
theorem spectralCAS_ratio{m D:ℕ}(hm:2≤ m)(x:Fin D→ℝ)(hx:∀i,0≤ x i)(ht:∑i,x i=1):
    spectralCAS m x ↔ (∀r,0< x r)∧∀r s,x r/x s≤((m:ℝ)+1)/((m:ℝ)-1):=by
  have ap:=alpha_pos hm
  have mp:(1:ℝ)<m:=by
    have h:(2:ℝ)≤m:=by exact_mod_cast hm
    linarith
  have ratio:1+1/alpha m=((m:ℝ)+1)/((m:ℝ)-1):=by
    unfold alpha
    field_simp [show (m:ℝ)-1≠0 by linarith] <;> ring
  constructor
  · intro h
    have pos(r:Fin D):0< x r:=by
      by_contra! hn
      have zr:x r=0:=le_antisymm hn (hx r)
      have zs(s:Fin D):x s=0:=by
        have e:=h s r
        rw [zr,sub_zero] at e
        have p:=nonpos_of_mul_nonpos_right e ap
        exact le_antisymm p (hx s)
      simp [zs] at ht
    refine ⟨pos,fun r s=>?_⟩
    have e:=h r s
    rw [←ratio]
    apply (div_le_iff₀ (pos s)).2
    have a: x r-x s≤ x s/alpha m:=(le_div_iff₀ ap).2 (by simpa [mul_comm] using e)
    linarith only [a,show (1+1/alpha m)*x s=x s+x s/alpha m by ring]
  · rintro ⟨pos,h⟩ r s
    have e:=h r s
    rw [←ratio] at e
    have z: x r≤(1+1/alpha m)*x s:=(div_le_iff₀ (pos s)).1 e
    have ee:x r-x s≤ x s/alpha m:=by linarith only [z,show (1+1/alpha m)*x s=x s+x s/alpha m by ring]
    have a: (x r-x s)*alpha m≤ x s:=(le_div_iff₀ ap).1 ee
    simpa [mul_comm] using a

/-- Full unordered eigenvalue probability simplex in the trace-one
coordinate chart, with actual AS, APPT and CAS predicates. -/
def fullAS(m n:ℕ):Set (Coords (physDim m n-1)):=
  {x|x∈simplex (physDim m n-1)∧absSep (completeSpectrum x)}
def fullAPPT(m n:ℕ):Set (Coords (physDim m n-1)):=
  {x|x∈simplex (physDim m n-1)∧absPPT (completeSpectrum x)}
def fullCAS(m n:ℕ):Set (Coords (physDim m n-1)):=
  {x|x∈simplex (physDim m n-1)∧spectralCAS m (completeSpectrum x)}

theorem fullAS_closed(m n:ℕ):IsClosed (fullAS m n):=
  (simplex_closed _).inter ((absSep_closed m n).preimage (complete_continuous _))
theorem fullAPPT_closed(m n:ℕ):IsClosed (fullAPPT m n):=
  (simplex_closed _).inter ((absPPT_closed m n).preimage (complete_continuous _))
theorem fullCAS_closed(m n:ℕ):IsClosed (fullCAS m n):=
  (simplex_closed _).inter ((spectralCAS_closed m _).preimage (complete_continuous _))

theorem simplex_perm_mem{D:ℕ}(hD:0< D)(π:Equiv.Perm (Fin D))(x:Coords (D-1)):
    permCoords π x∈simplex (D-1)↔x∈simplex (D-1):=by
  change x∈permCoords π ⁻¹' simplex _ ↔ _
  rw [perm_simplex_preimage hD]

theorem fullAS_perm{m n:ℕ}(hD:0< physDim m n)(π:Equiv.Perm (Fin (physDim m n))):
    permCoords π ⁻¹' fullAS m n=fullAS m n:=by
  ext x
  change permCoords π x∈simplex _∧absSep (completeSpectrum (permCoords π x)) ↔
    x∈simplex _∧absSep (completeSpectrum x)
  rw [simplex_perm_mem hD,complete_perm hD,absSep_perm_iff]
theorem fullAPPT_perm{m n:ℕ}(hD:0< physDim m n)(π:Equiv.Perm (Fin (physDim m n))):
    permCoords π ⁻¹' fullAPPT m n=fullAPPT m n:=by
  ext x
  change permCoords π x∈simplex _∧absPPT (completeSpectrum (permCoords π x)) ↔
    x∈simplex _∧absPPT (completeSpectrum x)
  rw [simplex_perm_mem hD,complete_perm hD,absPPT_perm_iff]
theorem fullCAS_perm{m n:ℕ}(hD:0< physDim m n)(π:Equiv.Perm (Fin (physDim m n))):
    permCoords π ⁻¹' fullCAS m n=fullCAS m n:=by
  ext x
  change permCoords π x∈simplex _∧spectralCAS m (completeSpectrum (permCoords π x)) ↔
    x∈simplex _∧spectralCAS m (completeSpectrum x)
  rw [simplex_perm_mem hD,complete_perm hD,spectralCAS_perm_iff]

theorem simplex_chamber_eq{m n:ℕ}(hD:0< physDim m n):
    simplex (physDim m n-1)∩descendingChamber (physDim m n)=orderedRegion m n:=by
  ext x
  change x∈simplex _∧Antitone (completeSpectrum x) ↔
    (∀r,0≤ completeSpectrum x r)∧Antitone (completeSpectrum x)
  rw [simplex_complete_nonneg hD]
theorem fullAS_chamber_eq{m n:ℕ}(hD:0< physDim m n):
    fullAS m n∩descendingChamber (physDim m n)=orderedAS m n:=by
  ext x
  change (x∈simplex _∧absSep (completeSpectrum x))∧Antitone (completeSpectrum x) ↔
    ((∀r,0≤ completeSpectrum x r)∧Antitone (completeSpectrum x))∧absSep (completeSpectrum x)
  rw [simplex_complete_nonneg hD]
  tauto
theorem fullAPPT_chamber_eq{m n:ℕ}(hD:0< physDim m n):
    fullAPPT m n∩descendingChamber (physDim m n)=orderedAPPT m n:=by
  ext x
  change (x∈simplex _∧absPPT (completeSpectrum x))∧Antitone (completeSpectrum x) ↔
    ((∀r,0≤ completeSpectrum x r)∧Antitone (completeSpectrum x))∧absPPT (completeSpectrum x)
  rw [simplex_complete_nonneg hD]
  tauto
theorem fullCAS_chamber_eq{m n:ℕ}(hD:0< physDim m n):
    fullCAS m n∩descendingChamber (physDim m n)=orderedCAS m n:=by
  ext x
  change (x∈simplex _∧spectralCAS m (completeSpectrum x))∧Antitone (completeSpectrum x) ↔
    ((∀r,0≤ completeSpectrum x r)∧Antitone (completeSpectrum x))∧spectralCAS m (completeSpectrum x)
  rw [simplex_complete_nonneg hD]
  tauto

def fullVolAS(m n:ℕ):ℝ:=volume.real (fullAS m n)/simplexMass (physDim m n-1)
def fullVolAPPT(m n:ℕ):ℝ:=volume.real (fullAPPT m n)/simplexMass (physDim m n-1)
def fullVolCAS(m n:ℕ):ℝ:=volume.real (fullCAS m n)/simplexMass (physDim m n-1)

theorem full_ordered_volume_eq{m n:ℕ}(hD:0< physDim m n):
    fullVolAS m n=orderedVolAS m n∧fullVolAPPT m n=orderedVolAPPT m n∧
      fullVolCAS m n=orderedVolCAS m n:=by
  let D:=physDim m n
  let C:ℝ:=Fintype.card (Equiv.Perm (Fin D))
  have cp:0< C:=by
    change (0:ℝ)<(Fintype.card (Equiv.Perm (Fin D)):ℝ)
    exact_mod_cast Fintype.card_pos (α:=Equiv.Perm (Fin D))
  have base:=symmetric_chamber_volume hD (simplex (D-1)) (fun _ h=> h)
    (simplex_measurable _) (perm_simplex_preimage hD)
  rw [simplex_chamber_eq hD] at base
  have mass: simplexMass (D-1)=C*volume.real (orderedRegion m n):=base
  have a:=symmetric_chamber_volume hD (fullAS m n) (fun _ h=> h.1)
    (fullAS_closed m n).measurableSet (fullAS_perm hD)
  have p:=symmetric_chamber_volume hD (fullAPPT m n) (fun _ h=> h.1)
    (fullAPPT_closed m n).measurableSet (fullAPPT_perm hD)
  have c:=symmetric_chamber_volume hD (fullCAS m n) (fun _ h=> h.1)
    (fullCAS_closed m n).measurableSet (fullCAS_perm hD)
  rw [fullAS_chamber_eq hD] at a
  rw [fullAPPT_chamber_eq hD] at p
  rw [fullCAS_chamber_eq hD] at c
  refine ⟨?_,?_,?_⟩
  · unfold fullVolAS orderedVolAS
    rw [a,mass]
    exact mul_div_mul_left _ _ cp.ne'
  · unfold fullVolAPPT orderedVolAPPT
    rw [p,mass]
    exact mul_div_mul_left _ _ cp.ne'
  · unfold fullVolCAS orderedVolCAS
    rw [c,mass]
    exact mul_div_mul_left _ _ cp.ne'

/-- The complete full-unordered uniform spectral simplex result for Tran's
question, covering every fixed local dimension m≥2 as n→∞. This is not
a measure on density matrices or a fixed-dimension equality AS=APPT. -/
theorem full_uniform_spectral_volume_limits{m:ℕ}(hm:2≤ m):
    Tendsto (fun n:ℕ=> fullVolAS m n/fullVolCAS m n) atTop (𝓝 (limitConstant m)) ∧
    Tendsto (fun n:ℕ=> fullVolAPPT m n/fullVolCAS m n) atTop (𝓝 (limitConstant m)) ∧
    Tendsto (fun n:ℕ=> fullVolAS m n/fullVolAPPT m n) atTop (𝓝 (1:ℝ)):=by
  obtain ⟨a,b,c⟩:=literal_ordered_volume_limits hm
  refine ⟨a.congr' ?_,b.congr' ?_,c.congr' ?_⟩ <;>
    filter_upwards [eventually_ge_atTop m] with n hn <;>
    obtain ⟨aa,bb,cc⟩:=full_ordered_volume_eq (physDim_pos hm hn) <;>
    simp only [aa,bb,cc]

#print axioms spectralCAS_ratio
#print axioms full_ordered_volume_eq
#print axioms full_uniform_spectral_volume_limits
end
end AbsoluteVolume
