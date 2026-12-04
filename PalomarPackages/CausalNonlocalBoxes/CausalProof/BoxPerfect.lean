module

public import CausalProof.BoxLaw

@[expose] public section


/-! The exact finite law is uniform as soon as its four support relations hold.
This counts the ACTUAL output distribution, not just support. -/
namespace SameOrderBox
open scoped BigOperators
open Finset
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

section Equivalence
variable {Ω : Type*} [Fintype Ω] [DecidableEq Ω]

theorem filter_perm_card (T : Ω≃Ω) (p : Ω→Prop) [DecidablePred p] :
    ((Finset.univ : Finset Ω).filter (fun a=>p (T a))).card =
      ((Finset.univ : Finset Ω).filter p).card := by
  classical
  have he : (((Finset.univ : Finset Ω).filter (fun a=>p (T a))).map T.toEmbedding) =
      (Finset.univ : Finset Ω).filter p := by
    ext b
    constructor
    · intro hb
      obtain ⟨a,ha,rfl⟩:=Finset.mem_map.mp hb
      exact Finset.mem_filter.mpr ⟨mem_univ _,(mem_filter.mp ha).2⟩
    · intro hb
      refine Finset.mem_map.mpr ⟨T.symm b,?_ ,T.apply_symm_apply b⟩
      exact mem_filter.mpr ⟨mem_univ _,by simpa using (mem_filter.mp hb).2⟩
  rw [←he,Finset.card_map]
end Equivalence

variable {d : ℕ→ℕ} [∀ j,NeZero (d j)]
  {e n : ℕ} [NeZero e]

noncomputable def countA (P:FiniteProtocol d e n) (x:Bool) (v:ZMod e) : ℕ :=
  ((Finset.univ : Finset (History d n)).filter (fun a=>P.outputA x a=v)).card

noncomputable def countB (P:FiniteProtocol d e n) (y:Bool) (v:ZMod e) : ℕ :=
  ((Finset.univ : Finset (History d n)).filter (fun a=>P.outputB y a=v)).card

theorem support_count_relation (P:FiniteProtocol d e n) (hP:finiteSupport P)
    (x y:Bool) (v:ZMod e) :
    countA P x v=countB P y (v+bitProduct x y e) := by
  classical
  let T := wiringEquiv d P.inputA P.inputB x y n
  have he : ((Finset.univ : Finset (History d n)).filter (fun a=>P.outputA x a=v)) =
    (Finset.univ : Finset (History d n)).filter
      (fun a=>P.outputB y (T a)=v+bitProduct x y e) := by
    ext a
    simp only [mem_filter,mem_univ,true_and]
    have h := hP x y a
    change P.outputB y (T a)=_ at h
    rw [h]
    exact ⟨fun ha=>congrArg (fun z=>z+bitProduct x y e) ha,add_right_cancel⟩
  unfold countA countB
  rw [he]
  exact filter_perm_card T (fun a=>P.outputB y a=v+bitProduct x y e)

theorem support_count_uniform (P:FiniteProtocol d e n) (hP:finiteSupport P) :
    ∃ c:ℕ, (∀ (x:Bool)(v:ZMod e),countA P x v=c) ∧ e*c=capacity d n := by
  have h00 : ∀ v:ZMod e,countA P false v=countB P false v := by
    intro v;simpa [bitProduct] using support_count_relation P hP false false v
  have h01 : ∀ v:ZMod e,countA P false v=countB P true v := by
    intro v;simpa [bitProduct] using support_count_relation P hP false true v
  have h10 : ∀ v:ZMod e,countA P true v=countB P false v := by
    intro v;simpa [bitProduct] using support_count_relation P hP true false v
  have h11 : ∀ v:ZMod e,countA P true v=countB P true (v+1) := by
    intro v;simpa [bitProduct] using support_count_relation P hP true true v
  have hinv : ∀ v:ZMod e,countA P false (v+1)=countA P false v := by
    intro v
    exact (h01 (v+1)).trans ((h11 v).symm.trans ((h10 v).trans (h00 v).symm))
  have hnat : ∀ k:ℕ,countA P false (k:ZMod e)=countA P false 0 := by
    intro k
    induction k with
    | zero => rw [Nat.cast_zero]
    | succ k ih => rw [Nat.cast_succ,hinv,ih]
  let c := countA P false 0
  have hF : ∀ v:ZMod e,countA P false v=c := by
    intro v
    have h:=hnat v.val
    rw [ZMod.natCast_zmod_val] at h
    exact h
  have hA : ∀ x v,countA P x v=c := by
    intro x v
    cases x
    · exact hF v
    · exact (h10 v).trans ((h00 v).symm.trans (hF v))
  have hsum : (∑v:ZMod e,countA P false v)=capacity d n := by
    classical
    unfold countA
    rw [Finset.sum_card_fiberwise_eq_card_filter]
    simp
  simp only [hA,Finset.sum_const,card_univ,ZMod.card,Nat.nsmul_eq_mul] at hsum
  exact ⟨c,hA,hsum⟩

/-- An exact support relation for all four external inputs already enforces
the correct standard e-box joint probabilities. -/
theorem perfect_support_actual_law (P:FiniteProtocol d e n) (hP:finiteSupport P)
    (x y:Bool)(z:ZMod e×ZMod e) :
    outputLaw P x y z=targetLaw e x y z := by
  classical
  obtain ⟨c,hc,hcard⟩:=support_count_uniform P hP
  unfold outputLaw uniformPush
  rw [history_card,targetLaw_formula]
  by_cases hz:z.2=z.1+bitProduct x y e
  · have hs : ((Finset.univ : Finset (History d n)).filter
      (fun a=>outputPair P x y a=z))=
      (Finset.univ : Finset (History d n)).filter (fun a=>P.outputA x a=z.1) := by
      ext a
      constructor
      · intro ha
        have h := (Finset.mem_filter.mp ha).2
        exact Finset.mem_filter.mpr ⟨mem_univ _,congrArg Prod.fst h⟩
      · intro ha
        have hA := (Finset.mem_filter.mp ha).2
        refine Finset.mem_filter.mpr ⟨mem_univ _,?_⟩
        change (P.outputA x a,P.outputB y ((finiteMap P x y).apply n a))=z
        apply Prod.ext hA
        rw [hP x y a,hA,hz]
    rw [hs,ite_eq_left hz]
    change (countA P x z.1:ℚ)/(capacity d n:ℚ)=1/(e:ℚ)
    rw [hc]
    have he:(0:ℚ)<e := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne e)
    have hD:(0:ℚ)<capacity d n := by exact_mod_cast capacity_pos d n
    apply (div_eq_div_iff hD.ne' he.ne').mpr
    have hr:(e:ℚ)*c=capacity d n := by exact_mod_cast hcard
    rw [one_mul,mul_comm]
    exact hr
  · have hs : ((Finset.univ : Finset (History d n)).filter
      (fun a=>outputPair P x y a=z))=∅ := by
      ext a
      constructor
      · intro hu
        have h := (Finset.mem_filter.mp hu).2
        have ha := congrArg Prod.fst h
        have hb := congrArg Prod.snd h
        change P.outputA x a=z.1 at ha
        change P.outputB y ((finiteMap P x y).apply n a)=z.2 at hb
        exact False.elim (hz (hb.symm.trans (by rw [hP x y a,ha])))
      · intro hu
        simp at hu
    rw [hs,card_empty,ite_eq_right hz,Nat.cast_zero,zero_div]

#print axioms support_count_uniform
#print axioms perfect_support_actual_law
end SameOrderBox
