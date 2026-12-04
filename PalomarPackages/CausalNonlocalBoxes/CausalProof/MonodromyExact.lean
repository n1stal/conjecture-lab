module
public import CausalProof.ProgramTapeBridge

@[expose] public section
noncomputable section
namespace CommonMonodromy
open SameOrderBox MeasureTheory
open scoped ENNReal
set_option maxRecDepth 4096
set_option maxHeartbeats 6000000
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

variable {q:ℕ}[NeZero q]{X Y A:Type}
variable [Fintype X][Fintype Y][Fintype A][Nonempty A]

/-- Finite deterministic resource budget, for every ordinary seed
and every actual local history, not merely almost surely. -/
def StopsBy {Ω:Type}(P:Ω → GProtocol (constantSizes q) X Y A)(n:ℕ):Prop :=
  (∀ o x (w:History (constantSizes q) n),gHalt (P o).alice x n w)∧
  (∀ o y (w:History (constantSizes q) n),gHalt (P o).bob y n w)

/-- A fixed finite raw local history strategy suffices under the
group condition. The seed space is only the finite uniform set of
output labels; every local history stops by a deterministic bound. -/
theorem labeled_stops_by {G:Subgroup (Equiv.Perm A)}
    (P:SyncProgram q G G X Y)(f:X → Y → G)(hP:GroupSupport P f)
    (ρ:X → Equiv.Perm A)(σ:Y → Equiv.Perm A)(x0:X)(y0:Y):
    StopsBy (labelProtocol P ρ σ) P.length := by
  constructor
  · intro o x w
    obtain ⟨g,h,hg,hh,hrel⟩:=compiled_after P f hP x y0 P.length le_rfl w
    refine ⟨(ρ x).symm (g.val o),?_⟩
    change ((compileProtocol P).alice.output x P.length w).map
      (fun v => (ρ x).symm (v.val o))=some _
    rw [hg];rfl
  · intro o y w
    let T:=gMap (compileProtocol P) x0 y
    let u:=T.symm.apply P.length w
    have hu:T.apply P.length u=w:=T.apply_symm_right w
    obtain ⟨g,h,hg,hh,hrel⟩:=compiled_after P f hP x0 y P.length le_rfl u
    refine ⟨(σ y).symm (h.val o),?_⟩
    change ((compileProtocol P).bob.output y P.length w).map
      (fun v => (σ y).symm (v.val o))=some _
    change (compileProtocol P).bob.output y P.length (T.apply P.length u)=some h at hh
    rw [hu] at hh
    rw [hh];rfl

theorem whole_raw_finite_sufficient (hq:2≤q)
    (π:X → Y → Equiv.Perm A)(x0:X)(y0:Y)
    (had:Admissible q (monodromy (normalize π x0 y0))):
    ∃ (n:ℕ)(P:A → GProtocol (constantSizes q) X Y A),
      StopsBy P n∧gTapeExact (uniformOuter A) P π := by
  let π':=normalize π x0 y0
  let G:=monodromy π'
  let f:X → Y → G:=fun x y => ⟨π' x y,generator_mem π' x y⟩
  obtain ⟨P,hP⟩:=solvable_support hq had f
  let ρ:X → Equiv.Perm A:=fun x => (π x0 y0)⁻¹*π x y0
  let σ:Y → Equiv.Perm A:=fun y => (π x0 y)⁻¹
  have hf:∀ x y,(f x y).val*ρ x=σ y*π x y:=by
    intro x y
    simp [f,π',ρ,σ,normalize,mul_assoc]
  exact ⟨P.length,labelProtocol P ρ σ,
    labeled_stops_by P f hP ρ σ x0 y0,
    labeled_tape_exact P f hP ρ σ π hf x0 y0⟩

/-- Exact if and only if in a *single literal raw model*: arbitrary
ordinary shared and private tapes with normalized outer probability
and almost-sure finite common fixed-order local stopping. The
resource pairing is the actual modular-box recursive history map,
not an unrestricted permutation surrogate. -/
theorem raw_common_order_exact_iff (hq:2≤q)
    (π:X → Y → Equiv.Perm A)(x0:X)(y0:Y):
    (∃ (Ω:Type)(μ:OuterMeasure Ω)
      (P:Ω → GProtocol (constantSizes q) X Y A),
        μ Set.univ=1∧gTapeExact μ P π)↔
      Admissible q (monodromy (normalize π x0 y0)) := by
  constructor
  · rintro ⟨Ω,μ,P,hμ,hP⟩
    exact whole_exact_necessary q μ P π x0 y0 hP
  · intro had
    obtain ⟨n,P,hs,hP⟩:=whole_raw_finite_sufficient hq π x0 y0 had
    exact ⟨A,uniformOuter A,P,uniformOuter_univ,hP⟩

/-- In the same raw model, a finite common deterministic stopping
bound and one uniform finite shared label are already equivalent
to the arbitrary ordinary-tape exact simulation. -/
theorem raw_common_order_bounded_iff (hq:2≤q)
    (π:X → Y → Equiv.Perm A)(x0:X)(y0:Y):
    (∃ (n:ℕ)(P:A → GProtocol (constantSizes q) X Y A),
      StopsBy P n∧gTapeExact (uniformOuter A) P π)↔
      (∃ (Ω:Type)(μ:OuterMeasure Ω)
        (P:Ω → GProtocol (constantSizes q) X Y A),
          μ Set.univ=1∧gTapeExact μ P π) := by
  rw [raw_common_order_exact_iff hq π x0 y0]
  constructor
  · rintro ⟨n,P,hs,hP⟩
    exact whole_exact_necessary q (uniformOuter A) P π x0 y0 hP
  · exact whole_raw_finite_sufficient hq π x0 y0

#print axioms whole_raw_finite_sufficient
#print axioms raw_common_order_exact_iff
#print axioms raw_common_order_bounded_iff
end CommonMonodromy
