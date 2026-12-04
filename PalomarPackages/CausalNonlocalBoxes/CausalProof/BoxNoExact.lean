module

public import CausalProof.BoxProtocol

@[expose] public section


/-! A finite combinatorial halting-cylinder argument. It does not assume a
uniform stopping bound, and uses only compatibility of the actual physical
triangular wiring maps and positive mass of every finite cylinder. -/
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SameOrderBox
open PrefixShift
variable {d : ℕ → ℕ} {e : ℕ}

structure DensePredicate (d : ℕ → ℕ) where
  holds : (n : ℕ) → History d n → Prop
  persistent : ∀ {n m} {a : History d n} {b : History d m},
    Extends d n m a b → holds n a → holds m b
  dense : ∀ n (a : History d n), ∃ (m : ℕ) (b : History d m),
    Extends d n m a b ∧ holds m b

namespace DensePredicate

def and (P Q : DensePredicate d) : DensePredicate d where
  holds n a := P.holds n a ∧ Q.holds n a
  persistent he h := ⟨P.persistent he h.1,Q.persistent he h.2⟩
  dense n a := by
    obtain ⟨m,b,hab,hp⟩ := P.dense n a
    obtain ⟨k,c,hbc,hq⟩ := Q.dense m b
    exact ⟨k,c,extends_trans hab hbc,P.persistent hbc hp,hq⟩

def pull (P : DensePredicate d) (T : PrefixShift d) : DensePredicate d where
  holds n a := P.holds n (T.apply n a)
  persistent he h := P.persistent (T.apply_extends he) h
  dense n a := by
    obtain ⟨m,b,hab,hb⟩ := P.dense n (T.apply n a)
    have he := T.symm.apply_extends hab
    rw [apply_symm_left] at he
    exact ⟨m,T.symm.apply m b,he,by
      rw [apply_symm_right]
      exact hb⟩

theorem finite_joint (P : ℕ → DensePredicate d) (k n : ℕ) (a : History d n) :
    ∃ (m : ℕ) (b : History d m), Extends d n m a b ∧
      ∀ j<k, (P j).holds m b := by
  induction k with
  | zero => exact ⟨n,a,.refl _,fun _ hj => (Nat.not_lt_zero _ hj).elim⟩
  | succ k ih =>
    obtain ⟨m,b,hab,hb⟩ := ih
    obtain ⟨l,c,hbc,hc⟩ := (P k).dense m b
    refine ⟨l,c,extends_trans hab hbc,?_⟩
    intro j hj
    by_cases he : j=k
    · simpa [he] using hc
    · exact (P j).persistent hbc (hb j (by omega))

end DensePredicate

def localDense (S : LocalStrategy d e) (hS : DenseHalt S) (x : Bool) :
    DensePredicate d where
  holds n a := Halt S x n a
  persistent := halt_persistent S x
  dense := hS x

def loop (P : Protocol d e) : PrefixShift d :=
  thenMap (protocolMap P false true).symm
    (thenMap (protocolMap P true true)
      (thenMap (protocolMap P true false).symm (protocolMap P false false)))

/-- Three intermediate histories of the four-input consistency walk. -/
def walkB0 (P : Protocol d e) : PrefixShift d := protocolMap P false false
def walkA1 (P : Protocol d e) : PrefixShift d :=
  thenMap (protocolMap P true false).symm (walkB0 P)
def walkB1 (P : Protocol d e) : PrefixShift d :=
  thenMap (protocolMap P true true) (walkA1 P)

theorem loop_eq (P : Protocol d e) (n : ℕ) (a : History d n) :
    (loop P).apply n a = (protocolMap P false true).symm.apply n
      ((walkB1 P).apply n a) := by
  change (thenMap (protocolMap P false true).symm (walkB1 P)).apply n a = _
  rw [apply_thenMap]

theorem walkA1_eq (P : Protocol d e) (n : ℕ) (a : History d n) :
    (walkA1 P).apply n a = (protocolMap P true false).symm.apply n
      ((walkB0 P).apply n a) := by
  unfold walkA1
  rw [apply_thenMap]

theorem walkB1_eq (P : Protocol d e) (n : ℕ) (a : History d n) :
    (walkB1 P).apply n a = (protocolMap P true true).apply n
      ((walkA1 P).apply n a) := by
  unfold walkB1
  rw [apply_thenMap]

/-- The four support constraints telescope to addition of 1, with all
histories being actual corresponding transcripts of the four wirings. -/
theorem support_walk (P : Protocol d e) (hP : PrefixSupport P)
    (n : ℕ) (a : History d n) (v0 w0 v1 w1 v0' : ZMod e)
    (h0 : P.alice.output false n a = some v0)
    (hb0 : P.bob.output false n ((walkB0 P).apply n a) = some w0)
    (ha1 : P.alice.output true n ((walkA1 P).apply n a) = some v1)
    (hb1 : P.bob.output true n ((walkB1 P).apply n a) = some w1)
    (h0' : P.alice.output false n ((loop P).apply n a) = some v0') :
    v0' = v0+1 := by
  have e00 := hP false false n a v0 w0 h0 hb0
  have h10 : P.bob.output false n
      ((protocolMap P true false).apply n ((walkA1 P).apply n a)) = some w0 := by
    rw [walkA1_eq, apply_symm_right]
    exact hb0
  have e10 := hP true false n _ v1 w0 ha1 h10
  have h11 : P.bob.output true n
      ((protocolMap P true true).apply n ((walkA1 P).apply n a)) = some w1 := by
    rw [← walkB1_eq]
    exact hb1
  have e11 := hP true true n _ v1 w1 ha1 h11
  have h01 : P.bob.output true n
      ((protocolMap P false true).apply n ((loop P).apply n a)) = some w1 := by
    rw [loop_eq, apply_symm_right]
    exact hb1
  have e01 := hP false true n _ v0' w1 h0' h01
  simp [bitProduct] at e00 e10 e11 e01
  calc
    v0' = w1 := e01.symm
    _ = v1+1 := e11
    _ = w0+1 := congrArg (fun a => a+1) e10.symm
    _ = v0+1 := congrArg (fun a => a+1) e00

def haltContexts (P : Protocol d e) (hA : DenseHalt P.alice)
    (hB : DenseHalt P.bob) (j : ℕ) : DensePredicate d :=
  let T := (loop P).power j
  DensePredicate.and ((localDense P.alice hA false).pull T)
    (DensePredicate.and ((localDense P.bob hB false).pull (thenMap (walkB0 P) T))
      (DensePredicate.and ((localDense P.alice hA true).pull (thenMap (walkA1 P) T))
        ((localDense P.bob hB true).pull (thenMap (walkB1 P) T))))

theorem contexts_halts (P : Protocol d e) (hA : DenseHalt P.alice)
    (hB : DenseHalt P.bob) (j n : ℕ) (a : History d n)
    (h : (haltContexts P hA hB j).holds n a) :
    Halt P.alice false n (((loop P).power j).apply n a) ∧
    Halt P.bob false n ((walkB0 P).apply n (((loop P).power j).apply n a)) ∧
    Halt P.alice true n ((walkA1 P).apply n (((loop P).power j).apply n a)) ∧
    Halt P.bob true n ((walkB1 P).apply n (((loop P).power j).apply n a)) := by
  simpa only [haltContexts,DensePredicate.and,DensePredicate.pull,localDense,apply_thenMap]
    using h

/-- Every *actual* local halting prefix for Alice input 0 has product
alphabet size divisible by e. No bound on the subsequently required
prefix extension is assumed. -/
theorem halted_prefix_divides (P : Protocol d e) (hA : DenseHalt P.alice)
    (hB : DenseHalt P.bob) (hP : PrefixSupport P)
    (n : ℕ) (a : History d n) (v : ZMod e)
    (hv : P.alice.output false n a = some v) :
    e ∣ capacity d n := by
  let D := capacity d n
  obtain ⟨m,b,hab,hAll⟩ := DensePredicate.finite_joint (haltContexts P hA hB)
    (D+1) n a
  let T := loop P
  let out (j : ℕ) : ZMod e := (P.alice.output false m ((T.power j).apply m b)).getD 0
  have hctx : ∀ j≤D, Halt P.alice false m ((T.power j).apply m b) ∧
      Halt P.bob false m ((walkB0 P).apply m ((T.power j).apply m b)) ∧
      Halt P.alice true m ((walkA1 P).apply m ((T.power j).apply m b)) ∧
      Halt P.bob true m ((walkB1 P).apply m ((T.power j).apply m b)) :=
    fun j hj => contexts_halts P hA hB j m b (hAll j (by omega))
  have hOut : ∀ j≤D, P.alice.output false m ((T.power j).apply m b) = some (out j) := by
    intro j hj
    rcases (hctx j hj).1 with ⟨w,hw⟩
    simp only [out,hw,Option.getD_some]
  have hStep : ∀ j<D, out (j+1)=out j+1 := by
    intro j hj
    obtain ⟨_,⟨w0,hw0⟩,⟨v1,hv1⟩,⟨w1,hw1⟩⟩ := hctx j (by omega)
    apply support_walk P hP m ((T.power j).apply m b)
      (out j) w0 v1 w1 (out (j+1)) (hOut j (by omega)) hw0 hv1 hw1
    have he := hOut (j+1) (by omega)
    simpa only [PrefixShift.power,apply_thenMap,T] using he
  have hTel : ∀ j≤D, out j=out 0+(j:ZMod e) := by
    intro j
    induction j with
    | zero => intro _; simp
    | succ j ih =>
      intro hj
      rw [hStep j (by omega), ih (by omega), Nat.cast_succ, add_assoc]
  have h0 : out 0=v := by
    have h := P.alice.stable false hab hv
    have h' := hOut 0 (Nat.zero_le _)
    rw [PrefixShift.power,apply_ident,h] at h'
    exact Option.some.inj h'.symm
  have hend : out D=v := by
    have he := (T.power D).apply_extends hab
    have hfix : (T.power D).apply n a=a := T.apply_exponent a
    rw [hfix] at he
    have h := P.alice.stable false he hv
    exact Option.some.inj ((hOut D le_rfl).symm.trans h)
  have hz : (D:ZMod e)=0 := by
    have h := hTel D le_rfl
    rw [h0,hend] at h
    exact add_left_cancel (h.symm.trans (add_zero v).symm)
  exact (ZMod.natCast_eq_zero_iff D e).mp hz

theorem dense_no_exact (P : Protocol d e) (hA : DenseHalt P.alice)
    (hB : DenseHalt P.bob) (hP : PrefixSupport P) :
    ∃ n, e ∣ capacity d n := by
  obtain ⟨n,a,_,v,hv⟩ := hA false 0 ()
  exact ⟨n,halted_prefix_divides P hA hB hP n a v hv⟩

/-- The literal almost-sure stopping / exact finite-alphabet law endpoint. -/
theorem same_order_exact_necessary [∀ j, NeZero (d j)]
    (P : Protocol d e) (h : ExactTarget P) :
    ∃ n, e ∣ capacity d n :=
  dense_no_exact P (almostSure_dense P.alice h.1) (almostSure_dense P.bob h.2.1)
    (exactTarget_support P h)

#print axioms halted_prefix_divides
#print axioms same_order_exact_necessary
end SameOrderBox
