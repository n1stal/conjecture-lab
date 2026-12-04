module
public import CausalProof.WholeMonodromy
public import CausalProof.SyncProgramLaw

@[expose] public section
noncomputable section

namespace CommonMonodromy
open scoped BigOperators
set_option maxHeartbeats 6000000
set_option maxRecDepth 4096
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.style.haveILetI false

local instance (p:Prop):Decidable p:=Classical.propDecidable p

namespace SyncProgram
variable {q:ℕ}[NeZero q]{X Y A B C D:Type}

/-- Actual local output postprocessing pushes forward the exact
recursive physical law, with arbitrary (not necessarily injective)
local functions. -/
theorem law_postcomp_push [Fintype A][Fintype B]
    (P:SyncProgram q A B X Y)(f:X → A → C)(g:Y → B → D)
    (x:X)(y:Y)(c:C)(d:D):
    (P.postcomp f g).law x y c d=
      ∑ a:A,∑ b:B,if f x a=c∧g y b=d then P.law x y a b else 0 := by
  classical
  induction P with
  | stop u v => 
    simp only [postcomp,law]
    rw [Finset.sum_eq_single (u x)]
    · rw [Finset.sum_eq_single (v y)]
      · simp
      · intro b _ hb
        have he:v y≠b:=Ne.symm hb
        simp [he]
      · simp
    · intro a _ ha
      have he:u x≠a:=Ne.symm ha
      simp [he]
    · simp
  | next u v P ih => 
    let s:=SameOrderBox.bitProduct (u x) (v y) q
    let w:ZMod q → A → B → ℚ:=fun z a b => P.law (x,z) (y,z+s) a b
    have he:∀ z:ZMod q,
        (P.postcomp (fun p => f p.1) (fun p => g p.1)).law (x,z) (y,z+s) c d
      =∑ a:A,∑ b:B,if f x a=c∧g y b=d then w z a b else 0:=by
      intro z; exact ih _ _ _ _
    change (∑ z:ZMod q,
        (P.postcomp (fun p => f p.1) (fun p => g p.1)).law (x,z) (y,z+s) c d)/(q:ℚ)=
      ∑ a:A,∑ b:B,if f x a=c∧g y b=d then (∑ z:ZMod q,w z a b)/(q:ℚ) else 0
    simp_rw [he]
    calc
      _=(∑ a:A,∑ z:ZMod q,∑ b:B,
          if f x a=c∧g y b=d then w z a b else 0)/(q:ℚ):=by rw [Finset.sum_comm]
      _=(∑ a:A,∑ b:B,∑ z:ZMod q,
          if f x a=c∧g y b=d then w z a b else 0)/(q:ℚ):=by
        congr 1
        exact Finset.sum_congr rfl (fun a _ => Finset.sum_comm)
      _=_:=by
        simp only [Finset.sum_div]
        apply Finset.sum_congr rfl
        intro a _
        apply Finset.sum_congr rfl
        intro b _
        by_cases h:f x a=c∧g y b=d
        · simp [h]
        · simp [h]

theorem law_postcomp_equiv
    (P:SyncProgram q A B X Y)(ρ:X → A≃C)(σ:Y → B≃D)
    (x:X)(y:Y)(a:A)(b:B):
    (P.postcomp (fun x a => ρ x a) (fun y b => σ y b)).law x y (ρ x a) (σ y b)=
      P.law x y a b := by
  classical
  induction P with
  | stop f g => simp [postcomp,law]
  | next f g P ih => 
    simp only [postcomp,law]
    congr 1
    apply Finset.sum_congr rfl
    intro z _
    exact ih _ _ _ _

end SyncProgram

variable {q:ℕ}[NeZero q]{X Y A:Type}[Fintype A]

/-- Independent ordinary uniform base label followed by the exact
physical finite program chosen for that label. -/
def sharedBaseLaw (P:A → SyncProgram q A A X Y)(x:X)(y:Y)(a b:A):ℚ :=
  (∑ o:A,(P o).law x y a b)/(Fintype.card A:ℚ)

def UniformFiniteExact (q:ℕ)[NeZero q](π:X → Y → Equiv.Perm A):Prop :=
  ∃ P:A → SyncProgram q A A X Y,∀ x y a b,
    sharedBaseLaw P x y a b=if b=π x y a then 1/(Fintype.card A:ℚ) else 0

/-- Uniformize the target simply by a shared base label. For every
actual paired group output (g,h=πg), there is exactly one base label
which maps to a specified Alice label, and its Bob label is forced.
This works regardless of the intermediate distribution of group shares. -/
theorem permutation_from_group (π:X → Y → Equiv.Perm A)
    (G:Subgroup (Equiv.Perm A))(f:X → Y → G)
    (hf:∀ x y,(f x y).val=π x y)
    (P:SyncProgram q G G X Y)(hP:GroupSupport P f):
    UniformFiniteExact q π := by
  classical
  letI:Fintype G:=Fintype.ofFinite _
  let Q:A → SyncProgram q A A X Y:=fun o => P.postcomp
    (fun _ g => g.val o) (fun _ g => g.val o)
  refine ⟨Q,?_⟩
  intro x y a b
  have hz:∀ g h:G,h≠f x y*g → P.law x y g h=0:=by
    intro g h hh
    apply P.zero_if_unattained
    intro tape j he
    have hr:=hP x y tape j
    rw [he] at hr
    exact hh hr
  have hsum(g h:G):
      (∑ o:A,if g.val o=a∧h.val o=b then P.law x y g h else 0)=
        if b=π x y a then P.law x y g h else 0 := by
    by_cases hh:h=f x y*g
    · subst h
      let o: A:=g.val.symm a
      rw [Finset.sum_eq_single o]
      · have h0:g.val o=a:=g.val.apply_symm_apply a
        have h1:(f x y*g).val o=π x y a:=by
          change (f x y).val (g.val o)=_
          rw [hf,h0]
        rw [h0,h1]
        by_cases hb:b=π x y a
        · rw [ite_eq_left ⟨rfl,hb.symm⟩,ite_eq_left hb]
        · rw [ite_eq_right (fun hh => hb hh.2.symm),ite_eq_right hb]
      · intro z _ hne
        have h0:g.val z≠a:=by
          intro he
          apply hne
          exact (g.val.eq_symm_apply).2 he
        simp [h0]
      · simp
    · have he:=hz g h hh
      simp [he]
  have htotal:(∑ o:A,(Q o).law x y a b)=if b=π x y a then 1 else 0 := by
    simp_rw [Q,SyncProgram.law_postcomp_push]
    calc
      _=∑ g:G,∑ o:A,∑ h:G,
        if g.val o=a∧h.val o=b then P.law x y g h else 0:=Finset.sum_comm
      _=∑ g:G,∑ h:G,∑ o:A,
        if g.val o=a∧h.val o=b then P.law x y g h else 0:=
          Finset.sum_congr rfl (fun g _ => Finset.sum_comm)
      _=∑ g:G,∑ h:G,if b=π x y a then P.law x y g h else 0:=by simp_rw [hsum]
      _=_:=by
        by_cases hb:b=π x y a
        · simp only [hb,ite_true,eq_self,P.left_mass,P.left_norm]
        · simp [hb]
  unfold sharedBaseLaw
  rw [htotal]
  split <;> simp_all

/-- The solvable q-admissible monodromy condition constructs a finite
literal program. A shared base label suffices to make the original
target permutation law exactly uniform. -/
theorem normalized_whole_sufficient (hq:2 ≤ q)[Fintype X][Fintype Y]
    (π:X → Y → Equiv.Perm A)(had:Admissible q (monodromy π)):
    UniformFiniteExact q π := by
  let G:=monodromy π
  let f:X → Y → G:=fun x y => ⟨π x y,generator_mem π x y⟩
  obtain ⟨P,hP⟩:=solvable_support hq had f
  exact permutation_from_group π G f (fun _ _ => rfl) P hP

theorem whole_finite_sufficient (hq:2 ≤ q)[Fintype X][Fintype Y]
    (π:X → Y → Equiv.Perm A)(x0:X)(y0:Y)
    (had:Admissible q (monodromy (normalize π x0 y0))):
    UniformFiniteExact q π := by
  classical
  let π':=normalize π x0 y0
  obtain ⟨P,hP⟩:=normalized_whole_sufficient hq π' had
  let ρ:X → Equiv.Perm A:=fun x => (π x0 y0)⁻¹*π x y0
  let σ:Y → Equiv.Perm A:=fun y => (π x0 y)⁻¹
  let Q:A → SyncProgram q A A X Y:=fun o => (P o).postcomp
    (fun x a => (ρ x).symm a) (fun y b => (σ y).symm b)
  refine ⟨Q,?_⟩
  intro x y a b
  have he:sharedBaseLaw Q x y a b=sharedBaseLaw P x y (ρ x a) (σ y b):=by
    unfold sharedBaseLaw
    congr 1
    apply Finset.sum_congr rfl
    intro o _
    have hh:=SyncProgram.law_postcomp_equiv (P o) (fun x => (ρ x).symm)
      (fun y => (σ y).symm) x y (ρ x a) (σ y b)
    simpa [Q] using hh
  rw [he,hP]
  have hperm:π' x y*(ρ x)=(σ y)*π x y:=by
    simp [π',ρ,σ,normalize,mul_assoc]
  have hcell:π' x y (ρ x a)=σ y (π x y a):=
    congrArg (fun p:Equiv.Perm A => p a) hperm
  rw [hcell]
  simp

/-- Exact whole-monodromy classification. Arbitrary ordinary-tape
almost-sure same-order simulations force the condition, and the
condition already suffices via a finite actual common-order program
with one uniform ordinary shared base label. -/
theorem whole_common_order_classification (hq:2 ≤ q)[Fintype X][Fintype Y]
    (π:X → Y → Equiv.Perm A)(x0:X)(y0:Y):
    (Admissible q (monodromy (normalize π x0 y0)) → UniformFiniteExact q π) ∧
    (∀ (Ω:Type)(μ:MeasureTheory.OuterMeasure Ω)
      (P:Ω → GProtocol (constantSizes q) X Y A),gTapeExact μ P π → 
      Admissible q (monodromy (normalize π x0 y0))) :=
  ⟨whole_finite_sufficient hq π x0 y0,
    fun Ω μ P h => whole_exact_necessary q μ P π x0 y0 h⟩

#print axioms SyncProgram.law_postcomp_push
#print axioms permutation_from_group
#print axioms whole_common_order_classification
end CommonMonodromy
