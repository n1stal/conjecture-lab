module

public import CausalProof.BoxPerfect

@[expose] public section


/-! Literal fixed-length stopping strategies, with exact cylinder-event
probabilities at every longer prefix. This supplies sufficiency in the
same actual almost-sure probability model as the necessity theorem. -/
namespace SameOrderBox
open Finset
open scoped BigOperators
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
variable {d:ℕ→ℕ} [∀j,NeZero (d j)] {e n:ℕ}

theorem restrict_append' (a:History d n) (k:ℕ)
    (b:History (fun j=>d (n+j)) k) :
    restrict d n (n+k) (Nat.le_add_right _ _) (append d a k b)=a :=
  restrict_of_extends (append_extends d a k b)

theorem restrict_apply (T:PrefixShift d) {n m:ℕ}(h:n≤m)(a:History d m) :
    restrict d n m h (T.apply m a)=T.apply n (restrict d n m h a) :=
  restrict_of_extends (T.apply_extends (restrict_extends d h a))

/-- Count of an actual finite cylinder union at a later prefix. -/
theorem prefix_filter_card (p:History d n→Prop) [DecidablePred p] (k:ℕ) :
    ((Finset.univ:Finset (History d (n+k))).filter
      (fun a=>p (restrict d n (n+k) (Nat.le_add_right _ _) a))).card =
    ((Finset.univ:Finset (History d n)).filter p).card*
      capacity (fun j=>d (n+j)) k := by
  classical
  let E := appendEquiv d n k
  let C := ((Finset.univ:Finset (History d n)).filter p).product
    (Finset.univ:Finset (History (fun j=>d (n+j)) k))
  have he : ((Finset.univ:Finset (History d (n+k))).filter
      (fun a=>p (restrict d n (n+k) (Nat.le_add_right _ _) a))) = C.map E.toEmbedding := by
    ext a
    constructor
    · intro ha
      let u:=E.symm a
      have hm : E u=a:=E.apply_symm_apply a
      have hp : p u.1 := by
        have hraw: p (restrict d n (n+k) (Nat.le_add_right _ _) a):=(mem_filter.mp ha).2
        rw [←hm] at hraw
        change p (restrict d n (n+k) (Nat.le_add_right _ _) (append d u.1 k u.2)) at hraw
        simpa only [restrict_append'] using hraw
      exact Finset.mem_map.mpr ⟨u,Finset.mem_product.mpr
        ⟨mem_filter.mpr ⟨mem_univ _,hp⟩,mem_univ _⟩,hm⟩
    · intro ha
      obtain ⟨u,hu,rfl⟩:=Finset.mem_map.mp ha
      have hp :=(mem_filter.mp (Finset.mem_product.mp hu).1).2
      refine mem_filter.mpr ⟨mem_univ _,?_⟩
      change p (restrict d n (n+k) (Nat.le_add_right _ _) (append d u.1 k u.2))
      rwa [restrict_append']
  rw [he,Finset.card_map]
  simp [C,Finset.card_product]

def fixedLocal (f:Inputs d) (out:Bool→History d n→ZMod e) :
    LocalStrategy d e where
  input := f
  output x m a := if h:n≤m then some (out x (restrict d n m h a)) else none
  stable := by
    intro x m k a b v he hv
    by_cases hm:n≤m
    · rw [dite_eq_left hm] at hv
      have hk:n≤k:=hm.trans (extends_length he)
      rw [dite_eq_left hk,restrict_through_extends hm he]
      exact hv
    · rw [dite_eq_right hm] at hv
      contradiction

def fixedProtocol (P:FiniteProtocol d e n) : Protocol d e where
  alice := fixedLocal P.inputA P.outputA
  bob := fixedLocal P.inputB P.outputB

theorem fixed_local_AS (f:Inputs d) (out:Bool→History d n→ZMod e) :
    AlmostSure (fixedLocal f out) := by
  intro x m ε hε
  let k:=max m n
  have hn:n≤k:=le_max_right _ _
  refine ⟨k,le_max_left _ _,?_⟩
  have hs:haltSet (fixedLocal f out) x k=Finset.univ:=by
    classical
    ext a
    simp only [haltSet,mem_filter,mem_univ,true_and]
    exact ⟨fun _=>trivial,fun _=>⟨out x (restrict d n k hn a),by simp [fixedLocal,hn]⟩⟩
  have hp:(capacity d k:ℚ)≠0:=by exact_mod_cast (Nat.ne_of_gt (capacity_pos d k))
  rw [haltMass,hs,card_univ,history_card,div_self hp]
  linarith only [hε]

variable [NeZero e]
theorem fixed_pairMass_before (P:FiniteProtocol d e n) (x y:Bool) (m:ℕ)
    (hm:m<n)(v w:ZMod e) :
    pairMass (fixedProtocol P) x y m v w=0 := by
  classical
  have hs:pairSet (fixedProtocol P) x y m v w=∅:=by
    ext a
    simp [pairSet,fixedProtocol,fixedLocal,show ¬ n≤m by omega]
  rw [pairMass,hs,Finset.card_empty,Nat.cast_zero,zero_div]

theorem fixed_pairMass_after (P:FiniteProtocol d e n)(x y:Bool)(m:ℕ)
    (hm:n≤m)(v w:ZMod e) :
    pairMass (fixedProtocol P) x y m v w=outputLaw P x y (v,w) := by
  classical
  obtain ⟨k,rfl⟩:=Nat.exists_eq_add_of_le hm
  let p:History d n→Prop:=fun a=>outputPair P x y a=(v,w)
  have hs:pairSet (fixedProtocol P) x y (n+k) v w =
      ((Finset.univ:Finset (History d (n+k))).filter
        (fun a=>p (restrict d n (n+k) (Nat.le_add_right _ _) a))) := by
    ext a
    simp only [pairSet,mem_filter,mem_univ,true_and,fixedProtocol,fixedLocal,
      dite_eq_left (Nat.le_add_right n k),Option.some.injEq,p,outputPair]
    change (P.outputA x (restrict d n (n+k) hm a)=v ∧
      P.outputB y (restrict d n (n+k) hm ((finiteMap P x y).apply (n+k) a))=w) ↔ _
    rw [restrict_apply]
    constructor
    · intro h
      exact Finset.mem_filter.mpr ⟨mem_univ _,Prod.ext h.1 h.2⟩
    · intro ha
      have h := (Finset.mem_filter.mp ha).2
      exact ⟨congrArg Prod.fst h,congrArg Prod.snd h⟩
  have hc := prefix_filter_card (d:=d) (n:=n) p k
  rw [pairMass,hs,hc,capacity_append,Nat.cast_mul,Nat.cast_mul]
  unfold outputLaw uniformPush
  rw [history_card]
  change (((Finset.univ:Finset (History d n)).filter p).card:ℚ)*
      (capacity (fun j=>d (n+j)) k:ℚ) /
      ((capacity d n:ℚ)*(capacity (fun j=>d (n+j)) k:ℚ)) =
    (((Finset.univ:Finset (History d n)).filter p).card:ℚ)/(capacity d n:ℚ)
  have hp:(capacity d n:ℚ)≠0 := by exact_mod_cast Nat.ne_of_gt (capacity_pos d n)
  have hq:(capacity (fun j=>d (n+j)) k:ℚ)≠0 := by
    exact_mod_cast Nat.ne_of_gt (capacity_pos (fun j=>d (n+j)) k)
  field_simp

theorem fixed_exact (P:FiniteProtocol d e n)(hP:finiteSupport P) :
    ExactTarget (fixedProtocol P) := by
  refine ⟨fixed_local_AS P.inputA P.outputA,fixed_local_AS P.inputB P.outputB,?_⟩
  intro x y v w
  constructor
  · intro m
    by_cases hm:n≤m
    · rw [fixed_pairMass_after P x y m hm,perfect_support_actual_law P hP,targetLaw_formula]
      rfl
    · rw [fixed_pairMass_before P x y m (by omega)]
      unfold targetMass
      split <;> positivity
  · intro ε hε
    refine ⟨n,?_⟩
    rw [fixed_pairMass_after P x y n le_rfl,perfect_support_actual_law P hP,targetLaw_formula]
    change targetMass e x y v w-ε<targetMass e x y v w
    linarith only [hε]

/-- Full fixed-common-order exact interconversion criterion in the literal
actual local stopping/cumulative-probability model. -/
theorem same_order_exact_iff (hd:∀j,2≤d j) :
    (∃P:Protocol d e,ExactTarget P) ↔ ∃n,e∣capacity d n := by
  constructor
  · rintro ⟨P,hP⟩
    exact same_order_exact_necessary P hP
  · rintro ⟨n,hn⟩
    exact ⟨fixedProtocol (carryProtocol d e n),
      fixed_exact _ (carry_support_of_dvd hd hn)⟩

#print axioms prefix_filter_card
#print axioms fixed_exact
#print axioms same_order_exact_iff
end SameOrderBox
