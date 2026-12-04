module
public import CausalProof.MonodromyNecessity

@[expose] public section
noncomputable section

namespace CommonMonodromy
open SameOrderBox MeasureTheory
open scoped BigOperators ENNReal
set_option maxHeartbeats 6000000
set_option maxRecDepth 4096
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.style.haveILetI false

local instance (p:Prop):Decidable p:=Classical.propDecidable p

variable {Ω M:Type*}[FunLike M (Set Ω) ℝ≥0∞][OuterMeasureClass M Ω]
variable {d:ℕ → ℕ}[∀j,NeZero (d j)]{X Y A:Type*}

/-- Cumulative local nonhalting mass for arbitrary ordinary tape
distribution, independent of the uniform resource prefix. -/
def gDeficit {I:Type*}(μ:M)(S:Ω → GLocal d I A)(x:I)(n:ℕ):ℝ≥0∞ :=
  tapeEventMass μ (fun ω w => ¬gHalt (S ω) x n w)

def gTapeAS {I:Type*}(μ:M)(S:Ω → GLocal d I A):Prop :=
  ∀ x n (ε:ℝ≥0∞),0 < ε → ∃ m,n ≤ m∧gDeficit μ S x m < ε

def gPairMass (μ:M)(P:Ω → GProtocol d X Y A)(x:X)(y:Y)(n:ℕ)(a b:A):ℝ≥0∞ :=
  tapeEventMass μ (fun ω w => (P ω).alice.output x n w=some a ∧
    (P ω).bob.output y n ((gMap (P ω) x y).apply n w)=some b)

variable [Fintype X][Fintype Y][Fintype A]

def gTarget (π:X → Y → Equiv.Perm A)(x:X)(y:Y)(a b:A):ℝ≥0∞ :=
  @ite ℝ≥0∞ (b=π x y a) (Classical.propDecidable (b=π x y a))
    (1/(Fintype.card A:ℝ≥0∞)) 0

/-- Literal exact uniform permutation law, including arbitrary ordinary
tapes and unbounded-in-advance almost-sure finite local stopping. -/
def gTapeExact (μ:M)(P:Ω → GProtocol d X Y A)(π:X → Y → Equiv.Perm A):Prop :=
  gTapeAS μ (fun ω => (P ω).alice) ∧
  gTapeAS μ (fun ω => (P ω).bob) ∧
  ∀ x y a b,(⨆ n,gPairMass μ P x y n a b)=gTarget π x y a b

theorem gTapeDense {I:Type*}[Fintype I](μ:M)(S:Ω → GLocal d I A)
    (h:gTapeAS μ S):∀ᵐ ω ∂μ,gDense (S ω) := by
  classical
  unfold gDense
  apply ae_all_iff.mpr;intro x
  apply ae_all_iff.mpr;intro n
  apply ae_all_iff.mpr;intro a
  apply ae_iff.mpr
  let B:Set Ω:={ω | ¬∃ (m:ℕ) (b:History d m),
      Extends d n m a b ∧ gHalt (S ω) x m b}
  change μ B=0
  by_contra hB
  have hp:0 < μ B/(capacity d n:ℝ≥0∞):=
    ENNReal.div_pos hB (ENNReal.natCast_ne_top _)
  obtain ⟨m,hm,hlt⟩:=h x n _ hp
  have hb:μ B/(capacity d n:ℝ≥0∞) ≤ gDeficit μ S x m:=by
    unfold gDeficit
    apply tape_cylinder_lower μ hm a B
    intro b he ω hω hhalt
    exact hω ⟨m,b,he,hhalt⟩
  exact (not_lt_of_ge hb) hlt

theorem gTapeLegal (μ:M)(P:Ω → GProtocol d X Y A)(π:X → Y → Equiv.Perm A)
    (h:gTapeExact μ P π):∀ᵐ ω ∂μ,Legal (P ω) π := by
  classical
  unfold Legal
  apply ae_all_iff.mpr;intro x
  apply ae_all_iff.mpr;intro y
  apply ae_all_iff.mpr;intro n
  apply ae_all_iff.mpr;intro w
  apply ae_all_iff.mpr;intro a
  apply ae_all_iff.mpr;intro b
  by_cases hh:b=π x y a
  · exact ae_of_all μ (fun _ _ _ => hh)
  · let B:Set Ω:={ω | (P ω).alice.output x n w=some a ∧
        (P ω).bob.output y n ((gMap (P ω) x y).apply n w)=some b}
    have hz:gPairMass μ P x y n a b=0:=by
      apply le_antisymm _ bot_le
      have hu:=le_iSup (fun m => gPairMass μ P x y m a b) n
      rw [h.2.2 x y a b,gTarget,ite_eq_right hh] at hu
      exact hu
    have hb:μ B/(capacity d n:ℝ≥0∞) ≤ gPairMass μ P x y n a b:=by
      unfold gPairMass tapeEventMass
      apply ENNReal.div_le_div_right
      exact Finset.single_le_sum
        (f:=fun u:History d n => μ {ω |
          (P ω).alice.output x n u=some a ∧
          (P ω).bob.output y n ((gMap (P ω) x y).apply n u)=some b})
        (fun _ _ => zero_le) (Finset.mem_univ w)
    have h0:μ B=0:=by
      rw [hz] at hb
      have h':μ B/(capacity d n:ℝ≥0∞)=0:=le_antisymm hb bot_le
      exact (ENNReal.div_eq_zero_iff.mp h').resolve_right (ENNReal.natCast_ne_top _)
    apply ae_iff.mpr
    apply measure_mono_null _ h0
    intro ω hω
    by_contra hne
    exact hω (fun ha hb => False.elim (hne ⟨ha,hb⟩))

def GoodTape (P:Ω → GProtocol d X Y A)(π:X → Y → Equiv.Perm A)(ω:Ω):Prop :=
  gDense (P ω).alice ∧ gDense (P ω).bob ∧ Legal (P ω) π

theorem gGoodAE (μ:M)(P:Ω → GProtocol d X Y A)(π:X → Y → Equiv.Perm A)
    (h:gTapeExact μ P π):∀ᵐ ω ∂μ,GoodTape P π ω := by
  filter_upwards [gTapeDense μ (fun ω => (P ω).alice) h.1,
    gTapeDense μ (fun ω => (P ω).bob) h.2.1,gTapeLegal μ P π h] with ω ha hb hp
  exact ⟨ha,hb,hp⟩

/-- Every actual target label is supported by a good ordinary seed
and some finite halted base-input cylinder. This is needed per orbit,
not merely for a single orbit that happens to carry the chosen seed. -/
theorem good_seed_halts_at (μ:M)(P:Ω → GProtocol d X Y A)(π:X → Y → Equiv.Perm A)
    (h:gTapeExact μ P π)(x0:X)(y0:Y)(a:A):
    ∃ ω,GoodTape P π ω ∧ ∃ (n:ℕ) (w:History d n),(P ω).alice.output x0 n w=some a := by
  classical
  by_contra hn
  have hAE:=gGoodAE μ P π h
  have hnull:μ {ω | ¬GoodTape P π ω}=0:=ae_iff.mp hAE
  let b:=π x0 y0 a
  have hz (n:ℕ):gPairMass μ P x0 y0 n a b=0:=by
    unfold gPairMass tapeEventMass
    have hh (w:History d n):
        μ {ω | (P ω).alice.output x0 n w=some a ∧
          (P ω).bob.output y0 n ((gMap (P ω) x0 y0).apply n w)=some b}=0:=by
      apply measure_mono_null _ hnull
      intro ω hω hgood
      exact hn ⟨ω,hgood,n,w,hω.1⟩
    simp [hh]
  have hl:=h.2.2 x0 y0 a b
  simp only [hz,iSup_const] at hl
  have hp:gTarget π x0 y0 a b≠0:=by
    unfold gTarget
    rw [ite_eq_left (show b=π x0 y0 a from rfl)]
    intro hz
    rcases ENNReal.div_eq_zero_iff.mp hz with h0|h0
    · exact one_ne_zero h0
    · exact ENNReal.natCast_ne_top _ h0
  exact hp hl.symm

/-- Full arbitrary classical tape necessity in the normalized
permutation scenario, at every orbit of the target monodromy. -/
theorem normalized_exact_necessary (q:ℕ)[NeZero q]
    (μ:M)(P:Ω → GProtocol (constantSizes q) X Y A)
    (π:X → Y → Equiv.Perm A)(x0:X)(y0:Y)
    (hn:Normalized π x0 y0)(h:gTapeExact μ P π):
    ∀ a:A,Admissible q (OrbitGroup (monodromy π) a) := by
  intro a
  obtain ⟨ω,⟨ha,hb,hp⟩,n,w,hw⟩:=good_seed_halts_at μ P π h x0 y0 a
  exact halted_orbit_admissible q (P ω) π x0 y0 hn ha hb hp w a hw

/-- Relabeling leaves local stopping cylinder deficits literally unchanged. -/
lemma gauge_AS {I:Type*}(μ:M)(S:Ω → GLocal d I A)(ρ:I → Equiv.Perm A)
    (h:gTapeAS μ S):gTapeAS μ (fun ω => relabelLocal (S ω) ρ) := by
  intro x n ε hε
  obtain ⟨m,hm,hlt⟩:=h x n ε hε
  refine ⟨m,hm,?_⟩
  have he:∀ (ω:Ω)(w:History d m),
      gHalt (relabelLocal (S ω) ρ) x m w↔gHalt (S ω) x m w:=by
    intro ω w
    unfold gHalt
    change (∃ v, ((S ω).output x m w).map (ρ x)=some v) ↔
      (∃ v,(S ω).output x m w=some v)
    cases he:(S ω).output x m w <;> simp [he]
  unfold gDeficit tapeEventMass at *
  simpa only [he] using hlt

lemma gauge_cell (μ:M)(P:Ω → GProtocol d X Y A)(π:X → Y → Equiv.Perm A)
    (x0:X)(y0:Y)(x:X)(y:Y)(n:ℕ)(a b:A):
    gPairMass μ (fun ω => gaugeProtocol (P ω) π x0 y0) x y n
      (((π x0 y0)⁻¹*π x y0) a) ((π x0 y)⁻¹ b)=
      gPairMass μ P x y n a b := by
  classical
  unfold gPairMass tapeEventMass
  congr 1
  apply Finset.sum_congr rfl
  intro w _
  congr 1
  ext ω
  change (Option.map ((π x0 y0)⁻¹*π x y0)
      ((P ω).alice.output x n w)=some (((π x0 y0)⁻¹*π x y0) a) ∧
    Option.map (π x0 y).symm
      ((P ω).bob.output y n ((gMap (P ω) x y).apply n w))=some ((π x0 y)⁻¹ b)) ↔ _
  cases ha:(P ω).alice.output x n w <;>
    cases hb:(P ω).bob.output y n ((gMap (P ω) x y).apply n w) <;> simp [ha,hb]

lemma normalize_target (π:X → Y → Equiv.Perm A)(x0:X)(y0:Y)(x:X)(y:Y)(a b:A):
    gTarget (normalize π x0 y0) x y (((π x0 y0)⁻¹*π x y0) a)
      ((π x0 y)⁻¹ b)=gTarget π x y a b := by
  classical
  have hh:normalize π x0 y0 x y * ((π x0 y0)⁻¹*π x y0)=
      (π x0 y)⁻¹*π x y:=by simp [normalize,mul_assoc]
  have he:normalize π x0 y0 x y (((π x0 y0)⁻¹*π x y0) a)=
      (π x0 y)⁻¹ (π x y a):=congrArg (fun p:Equiv.Perm A => p a) hh
  unfold gTarget
  rw [he]
  simp

theorem gauge_exact (μ:M)(P:Ω → GProtocol d X Y A)(π:X → Y → Equiv.Perm A)
    (x0:X)(y0:Y)(h:gTapeExact μ P π):
    gTapeExact μ (fun ω => gaugeProtocol (P ω) π x0 y0) (normalize π x0 y0) := by
  refine ⟨gauge_AS μ (fun ω => (P ω).alice) _ h.1,
    gauge_AS μ (fun ω => (P ω).bob) _ h.2.1,?_⟩
  intro x y a b
  let ρ:Equiv.Perm A:=(π x0 y0)⁻¹*π x y0
  let σ:Equiv.Perm A:=(π x0 y)⁻¹
  obtain ⟨a',rfl⟩:=ρ.surjective a
  obtain ⟨b',rfl⟩:=σ.surjective b
  dsimp only [ρ,σ]
  simp_rw [gauge_cell μ P π x0 y0 x y]
  rw [h.2.2,normalize_target]

theorem permutation_exact_necessary (q:ℕ)[NeZero q]
    (μ:M)(P:Ω → GProtocol (constantSizes q) X Y A)
    (π:X → Y → Equiv.Perm A)(x0:X)(y0:Y)(h:gTapeExact μ P π):
    ∀ a:A,Admissible q (OrbitGroup (monodromy (normalize π x0 y0)) a) :=
  normalized_exact_necessary q μ (fun ω => gaugeProtocol (P ω) π x0 y0)
    (normalize π x0 y0) x0 y0
    ⟨normalize_row π x0 y0,normalize_col π x0 y0⟩ (gauge_exact μ P π x0 y0 h)

#print axioms good_seed_halts_at
#print axioms permutation_exact_necessary
end CommonMonodromy
