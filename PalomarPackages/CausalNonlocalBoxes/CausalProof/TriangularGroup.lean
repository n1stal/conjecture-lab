module
public import CausalProof.BoxShift
public import Mathlib.GroupTheory.Solvable
public import Mathlib.GroupTheory.Index
public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.Data.Fintype.Pi

@[expose] public section
noncomputable section

namespace CommonMonodromy
open SameOrderBox
set_option maxRecDepth 4096
set_option maxHeartbeats 5000000
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.style.haveILetI false

/-- The actual triangular-translation subgroup at a finite resource
prefix. This is not the whole permutation group of the histories. -/
theorem shiftPerm_one (d:ℕ→ℕ)(n:ℕ):
    shiftEquiv d (identity d n)=(1:Equiv.Perm (History d n)) := by
  ext a
  exact run_identity d a

theorem shiftPerm_mul (d:ℕ→ℕ){n:ℕ}(S T:Shift d n):
    shiftEquiv d (comp d S T)=shiftEquiv d S*shiftEquiv d T := by
  ext a
  exact run_comp d S T a

theorem shiftPerm_inv (d:ℕ→ℕ){n:ℕ}(T:Shift d n):
    shiftEquiv d (inverse d T)=(shiftEquiv d T)⁻¹ := by
  ext a
  rfl

theorem shiftPerm_injective (d:ℕ→ℕ)(n:ℕ):
    Function.Injective (fun T:Shift d n=>shiftEquiv d T) := by
  induction n with
  | zero =>
    intro S T _
    cases S; cases T; rfl
  | succ n ih =>
    intro S T h
    change Shift d n × (History d n→ZMod (d n)) at S T
    rcases S with ⟨S,s⟩
    rcases T with ⟨T,t⟩
    have hp:shiftEquiv d S=shiftEquiv d T:=by
      ext a
      have hh:=congrArg (fun E:Equiv.Perm (History d (n+1))=>E (a,0)) h
      exact congrArg Prod.fst hh
    have hc:s=t:=by
      funext a
      have hh:=congrArg (fun E:Equiv.Perm (History d (n+1))=>E (a,0)) h
      simpa [shiftEquiv,run] using congrArg Prod.snd hh
    exact Prod.ext (ih hp) hc

def triangle (d:ℕ→ℕ)(n:ℕ):Subgroup (Equiv.Perm (History d n)) where
  carrier := {p | ∃ T:Shift d n,shiftEquiv d T=p}
  one_mem' := ⟨identity d n,shiftPerm_one d n⟩
  mul_mem' := by
    rintro p r ⟨S,rfl⟩ ⟨T,rfl⟩
    exact ⟨comp d S T,shiftPerm_mul d S T⟩
  inv_mem' := by
    rintro p ⟨T,rfl⟩
    exact ⟨inverse d T,shiftPerm_inv d T⟩

def ofShift (d:ℕ→ℕ){n:ℕ}(T:Shift d n):triangle d n :=
  ⟨shiftEquiv d T,⟨T,rfl⟩⟩

def repr {d:ℕ→ℕ}{n:ℕ}(p:triangle d n):Shift d n := Classical.choose p.property

lemma repr_spec {d:ℕ→ℕ}{n:ℕ}(p:triangle d n):
    shiftEquiv d (repr p)=p.val := Classical.choose_spec p.property

lemma repr_ofShift {d:ℕ→ℕ}{n:ℕ}(T:Shift d n):
    repr (ofShift d T)=T := shiftPerm_injective d n (repr_spec _)

lemma ofShift_repr {d:ℕ→ℕ}{n:ℕ}(p:triangle d n):
    ofShift d (repr p)=p := Subtype.ext (repr_spec p)

lemma repr_one (d:ℕ→ℕ)(n:ℕ):
    repr (1:triangle d n)=identity d n := by
  apply shiftPerm_injective d n
  change shiftEquiv d (repr (1:triangle d n))=shiftEquiv d (identity d n)
  rw [repr_spec,shiftPerm_one]
  rfl

lemma repr_mul {d:ℕ→ℕ}{n:ℕ}(p r:triangle d n):
    repr (p*r)=comp d (repr p) (repr r) := by
  apply shiftPerm_injective d n
  change shiftEquiv d (repr (p*r))=shiftEquiv d (comp d (repr p) (repr r))
  rw [repr_spec,shiftPerm_mul,repr_spec,repr_spec]
  rfl

lemma repr_inv {d:ℕ→ℕ}{n:ℕ}(p:triangle d n):
    repr p⁻¹=inverse d (repr p) := by
  apply shiftPerm_injective d n
  change shiftEquiv d (repr p⁻¹)=shiftEquiv d (inverse d (repr p))
  rw [repr_spec,shiftPerm_inv,repr_spec]
  rfl

def reprEquiv (d:ℕ→ℕ)(n:ℕ):Shift d n≃triangle d n where
  toFun := ofShift d
  invFun := repr
  left_inv := repr_ofShift
  right_inv := ofShift_repr

/-- Last-level truncation is a group homomorphism; its kernel consists
of translations by functions of the earlier history. -/
def truncate (d:ℕ→ℕ)(n:ℕ):triangle d (n+1)→*triangle d n where
  toFun p := ofShift d (repr p).1
  map_one' := by
    rw [repr_one]
    apply Subtype.ext
    exact shiftPerm_one d n
  map_mul' p r := by
    rw [repr_mul]
    apply Subtype.ext
    exact shiftPerm_mul d (repr p).1 (repr r).1

theorem trunc_kernel_comm (d:ℕ→ℕ)(n:ℕ)
    (p r:(truncate d n).ker):p*r=r*p := by
  apply Subtype.ext
  apply (reprEquiv d (n+1)).symm.injective
  change repr (p.val*r.val)=repr (r.val*p.val)
  rw [repr_mul,repr_mul]
  have hp:(repr p.val).1=identity d n:=by
    apply shiftPerm_injective d n
    have h:=MonoidHom.mem_ker.mp p.property
    exact (congrArg Subtype.val h).trans (shiftPerm_one d n).symm
  have hr:(repr r.val).1=identity d n:=by
    apply shiftPerm_injective d n
    have h:=MonoidHom.mem_ker.mp r.property
    exact (congrArg Subtype.val h).trans (shiftPerm_one d n).symm
  apply Prod.ext
  · change comp d (repr p.val).1 (repr r.val).1=
      comp d (repr r.val).1 (repr p.val).1
    rw [hp,hr]
  · funext a
    change (repr r.val).2 a+(repr p.val).2 (run d (repr r.val).1 a)=
      (repr p.val).2 a+(repr r.val).2 (run d (repr p.val).1 a)
    simp [hp,hr,run_identity,add_comm]

/-- A finite prefix group of genuine common-order translations is
solvable, by successive abelian last-digit kernels. -/
theorem triangle_solvable (d:ℕ→ℕ)(n:ℕ):
    Group.IsSolvable (triangle d n) := by
  induction n with
  | zero =>
    apply Group.isSolvable_of_comm
    intro p r
    apply (reprEquiv d 0).symm.injective
    exact Subsingleton.elim _ _
  | succ n ih =>
    let f:=truncate d n
    letI : Group.IsSolvable (triangle d n):=ih
    letI : Group.IsSolvable f.ker:=Group.isSolvable_of_comm (trunc_kernel_comm d n)
    exact Group.isSolvable_of_ker_le_range f.ker.subtype f (by simp)

variable (d:ℕ→ℕ) [∀j,NeZero (d j)]

@[instance_reducible] noncomputable def shiftFintype : (n:ℕ)→Fintype (Shift d n)
  | 0 => by change Fintype Unit; infer_instance
  | n+1 => by
    letI := shiftFintype n
    change Fintype (Shift d n × (History d n→ZMod (d n)))
    infer_instance

instance (n:ℕ):Fintype (Shift d n) := shiftFintype d n

theorem shift_card_step (n:ℕ):
    Fintype.card (Shift d (n+1))=
      Fintype.card (Shift d n)*(d n)^(capacity d n) := by
  classical
  change Fintype.card (Shift d n × (History d n→ZMod (d n)))=_
  rw [Fintype.card_prod,Fintype.card_fun,ZMod.card,history_card]

def constantSizes (q:ℕ):ℕ→ℕ := fun _=>q

instance (q:ℕ)[NeZero q](j:ℕ):NeZero (constantSizes q j):=‹NeZero q›

/-- Homogeneous q-box triangular groups have order exactly a q-power. -/
theorem triangle_card_power (q:ℕ)[NeZero q](n:ℕ):
    ∃ k:ℕ,Nat.card (triangle (constantSizes q) n)=q^k := by
  classical
  have h:∀ m:ℕ,∃ k,Fintype.card (Shift (constantSizes q) m)=q^k:=by
    intro m
    induction m with
    | zero => exact ⟨0,by simp [Shift]⟩
    | succ m ih =>
      obtain ⟨k,hk⟩:=ih
      refine ⟨k+capacity (constantSizes q) m,?_⟩
      calc
        Fintype.card (Shift (constantSizes q) (m+1)) = Fintype.card (Shift (constantSizes q) m)*q^(capacity (constantSizes q) m) := shift_card_step (constantSizes q) m
        _ = _ := by rw [hk,pow_add]
  obtain ⟨k,hk⟩:=h n
  refine ⟨k,?_⟩
  exact (Nat.card_congr (reprEquiv (constantSizes q) n).symm).trans
    ((Nat.card_eq_fintype_card).trans hk)

#print axioms triangle_solvable
#print axioms triangle_card_power
end CommonMonodromy
