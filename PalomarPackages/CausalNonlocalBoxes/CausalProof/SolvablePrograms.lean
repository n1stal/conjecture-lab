module
public import CausalProof.SyncProgram
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.Algebra.Group.IsCommutative
public import Mathlib.Tactic.Group

@[expose] public section
noncomputable section

namespace CommonMonodromy
open SameOrderBox
open scoped BigOperators IsMulCommutative
set_option maxHeartbeats 6000000
set_option maxRecDepth 4096
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.style.haveILetI false

/-- A genuine common-order finite local program realizes a G-valued
multiplication relation on every independent resource tape. Final
uniformization is accomplished later by a shared right translation. -/
def GroupSupport {q:ℕ}{G X Y:Type}[Group G](P:SyncProgram q G G X Y)
    (f:X → Y → G):Prop :=
  ∀ x y (tape:ℕ → ZMod q)(j:ℕ),
    (P.evaluate x y tape j).2=f x y*(P.evaluate x y tape j).1

lemma pow_mod_period {G:Type}[Group G](g:G)(m t:ℕ)(h:g^m=1):
    g^(t%m)=g^t := by
  calc
    _=g^(t%m)*1:=by simp
    _=g^(t%m)*g^(m*(t/m)):=by rw [pow_mul,h,one_pow]
    _=g^(t%m+m*(t/m)):=by rw [pow_add]
    _=g^t:=by rw [Nat.mod_add_div]

lemma pow_zmod_increment {G:Type}[Group G](g:G){m:ℕ}[NeZero m]
    (h:g^m=1)(a:ZMod m):
    g^(a+1).val=g*g^a.val := by
  rw [ZMod.val_add,ZMod.val_one_eq_one_mod,pow_mod_period g m _ h,pow_add,
    pow_mod_period g m 1 h,pow_one]
  exact (Commute.self_pow g a.val).eq.symm

/-- A single selected input cell is represented by an exact q-power
modular box mapped to powers of the group value. -/
def cellProgram {q k:ℕ}[NeZero q]{G X Y:Type}[Group G]
    [DecidableEq X][DecidableEq Y](g:G)(x0:X)(y0:Y):
    SyncProgram q G G X Y :=
  ((powerBox q k).precomp (fun x => decide (x=x0)) (fun y => decide (y=y0))).postcomp
    (fun _ a => g^a.val) (fun _ b => g^b.val)

theorem cell_support {q k:ℕ}[NeZero q]{G X Y:Type}[Group G]
    [DecidableEq X][DecidableEq Y](hq:2 ≤ q)(g:G)(hg:g^(q^k)=1)(x0:X)(y0:Y):
    GroupSupport (cellProgram (q:=q) (k:=k) g x0 y0)
      (fun x y => if x=x0∧y=y0 then g else 1) := by
  intro x y tape j
  let a:=(powerBox q k).evaluate (decide (x=x0)) (decide (y=y0)) tape j
  have h: a.2=a.1+bitProduct (decide (x=x0)) (decide (y=y0)) (q^k):=
    powerBox_support q k hq _ _ tape j
  simp only [cellProgram,SyncProgram.evaluate_postcomp,SyncProgram.evaluate_precomp]
  change g^a.2.val=(if x=x0∧y=y0 then g else 1)*g^a.1.val
  by_cases hx:x=x0 <;> by_cases hy:y=y0
  · have he:a.2=a.1+1:=by simpa [bitProduct,hx,hy] using h
    rw [he,ite_eq_left ⟨hx,hy⟩]
    letI : NeZero (q^k):=⟨pow_ne_zero _ (NeZero.ne q)⟩
    exact pow_zmod_increment g hg a.1
  · have he:a.2=a.1:=by simpa [bitProduct,hx,hy] using h
    simp [he,hx,hy]
  · have he:a.2=a.1:=by simpa [bitProduct,hx,hy] using h
    simp [he,hx,hy]
  · have he:a.2=a.1:=by simpa [bitProduct,hx,hy] using h
    simp [he,hx,hy]

/-- Sequential composition and multiplication of outputs for an
abelian table, using only local stored outputs between blocks. -/
def multiplyPrograms {q:ℕ}{G X Y:Type}[Group G]
    (P Q:SyncProgram q G G X Y):SyncProgram q G G X Y :=
  P.seq ((Q.precomp Prod.fst Prod.fst).postcomp
    (fun p u => p.2*u) (fun p v => p.2*v))

theorem multiply_support {q:ℕ}{G X Y:Type}[CommGroup G]
    {P Q:SyncProgram q G G X Y}{f g:X → Y → G}
    (hP:GroupSupport P f)(hQ:GroupSupport Q g):
    GroupSupport (multiplyPrograms P Q) (fun x y => f x y*g x y) := by
  intro x y tape j
  simp only [multiplyPrograms,SyncProgram.evaluate_seq,SyncProgram.evaluate_postcomp,
    SyncProgram.evaluate_precomp]
  rw [hP x y tape j,hQ x y tape (j+P.length)]
  ac_rfl

lemma card_power_period {q k:ℕ}{G:Type}[Group G](h:Nat.card G∣q^k)(g:G):
    g^(q^k)=1 :=
  orderOf_dvd_iff_pow_eq_one.mp ((orderOf_dvd_natCard g).trans h)

/-- Every finite table in a finite abelian group whose order divides
a q-power has an exact finite common-order multiplication program.
The cell decomposition is literal, not a communication simulation. -/
theorem abelian_support {q:ℕ}[NeZero q](hq:2 ≤ q)
    {G X Y:Type}[CommGroup G][Finite G][Fintype X][Fintype Y]
    (hk:∃ k:ℕ,Nat.card G∣q^k)(f:X → Y → G):
    ∃ P:SyncProgram q G G X Y,GroupSupport P f := by
  classical
  obtain ⟨k,hk⟩:=hk
  have hex:∀ s:Finset (X×Y),∃ P:SyncProgram q G G X Y,
      GroupSupport P (fun x y => ∏ p∈s,if p=(x,y) then f p.1 p.2 else 1):=by
    intro s
    induction s using Finset.induction_on with
    | empty => 
      refine ⟨.stop (fun _ => 1) (fun _ => 1),?_⟩
      intro x y tape j
      simp [SyncProgram.evaluate]
    | insert p s hp ih => 
      obtain ⟨P,hP⟩:=ih
      let Q:=cellProgram (q:=q) (k:=k) (f p.1 p.2) p.1 p.2
      have hQ:=cell_support hq (f p.1 p.2) (card_power_period hk _) p.1 p.2
      refine ⟨multiplyPrograms Q P,?_⟩
      intro x y tape j
      have hh:=multiply_support hQ hP x y tape j
      dsimp only at hh ⊢
      rw [Finset.prod_insert hp]
      have he:(p=(x,y))↔x=p.1∧y=p.2:=by
        constructor
        · rintro rfl;exact ⟨rfl,rfl⟩
        · rintro ⟨hx,hy⟩;exact Prod.ext hx.symm hy.symm
      simpa only [he] using hh
  obtain ⟨P,hP⟩:=hex Finset.univ
  refine ⟨P,?_⟩
  intro x y tape j
  have he:(∏ p:X×Y,if p=(x,y) then f p.1 p.2 else 1)=f x y:=by
    rw [Finset.prod_eq_single (x,y)]
    · simp
    · intro p _ hp;simp [hp]
    · simp
  rw [hP x y tape j]
  dsimp only
  rw [he]

/-- The normal abelian extension step. Quotient outputs are known
locally; the residual kernel-valued function uses precisely those
augmented local inputs as a new finite table. -/
theorem extension_support {q:ℕ}[NeZero q](hq:2 ≤ q)
    {G X Y:Type}[Group G][Finite G][Fintype X][Fintype Y]
    (N:Subgroup G)[N.Normal][IsMulCommutative N]
    (hk:∃ k:ℕ,Nat.card N∣q^k)(f:X → Y → G)
    (P:SyncProgram q (G⧸N) (G⧸N) X Y)
    (hP:GroupSupport P (fun x y => QuotientGroup.mk' N (f x y))):
    ∃ Q:SyncProgram q G G X Y,GroupSupport Q f := by
  classical
  letI:Fintype (G⧸N):=Fintype.ofFinite _
  let mk:=QuotientGroup.mk' N
  let s:(G⧸N) → G:=Function.surjInv (QuotientGroup.mk'_surjective N)
  have hs:∀ a,mk (s a)=a:=Function.rightInverse_surjInv _
  let raw:(X×(G⧸N)) → (Y×(G⧸N)) → G:=
    fun xa yb => (s yb.2)⁻¹*f xa.1 yb.1*s xa.2
  let kerFun:(X×(G⧸N)) → (Y×(G⧸N)) → N:=
    fun xa yb => if h:raw xa yb∈N then ⟨raw xa yb,h⟩ else 1
  obtain ⟨K,hK⟩:=abelian_support hq hk kerFun
  let Q:=P.seq (K.postcomp (fun xa u => s xa.2*(u:G))
    (fun yb v => s yb.2*(v:G)))
  refine ⟨Q,?_⟩
  intro x y tape j
  let a:=P.evaluate x y tape j
  let b:=K.evaluate (x,a.1) (y,a.2) tape (j+P.length)
  have hQ:a.2=mk (f x y)*a.1:=hP x y tape j
  have hraw:raw (x,a.1) (y,a.2)∈N:=by
    apply (QuotientGroup.eq_one_iff _).mp
    change mk ((s a.2)⁻¹*f x y*s a.1)=1
    simp only [map_mul,map_inv,hs,hQ]
    group
  have hB:b.2=kerFun (x,a.1) (y,a.2)*b.1:=hK _ _ _ _
  have he:(kerFun (x,a.1) (y,a.2):G)= (s a.2)⁻¹*f x y*s a.1:=by
    simp [kerFun,raw,hraw]
  simp only [Q,SyncProgram.evaluate_seq,SyncProgram.evaluate_postcomp]
  change s a.2*(b.2:G)=f x y*(s a.1*(b.1:G))
  rw [hB]
  change s a.2*((kerFun (x,a.1) (y,a.2):G)*(b.1:G))=_
  rw [he]
  group

/-- Induction on a terminating derived series, rather than an
unstated construction of general group representations. -/
theorem derived_support (q:ℕ)[NeZero q](hq:2 ≤ q):
    ∀ l:ℕ,∀ (G:Type)[Group G][Finite G],
      Subgroup.derivedSeries G l=⊥ → (∃ k:ℕ,Nat.card G∣q^k) → 
      ∀ (X Y:Type)[Fintype X][Fintype Y](f:X → Y → G),
        ∃ P:SyncProgram q G G X Y,GroupSupport P f := by
  intro l
  induction l with
  | zero => 
    intro G instG instF hsol hk X Y iX iY f
    refine ⟨.stop (fun _ => 1) (fun _ => 1),?_⟩
    intro x y tape j
    have h : f x y=1:=by
      apply Subgroup.mem_bot.mp
      rw [←hsol,Subgroup.derivedSeries_zero]
      exact Subgroup.mem_top _
    simp [SyncProgram.evaluate,h]
  | succ l ih => 
    intro G instG instF hsol hk X Y iX iY f
    let N:=Subgroup.derivedSeries G l
    letI : N.Normal:=Subgroup.derivedSeries_normal G l
    letI : IsMulCommutative N:=
      (Subgroup.commutator_self_eq_bot_iff).mp (by simpa only [N,Subgroup.derivedSeries_succ] using hsol)
    have hQ:Subgroup.derivedSeries (G⧸N) l=⊥:=by
      rw [←Subgroup.map_derivedSeries_eq (QuotientGroup.mk'_surjective N)]
      exact QuotientGroup.map_mk'_self N
    obtain ⟨k,hk⟩:=hk
    have hNcard:Nat.card N∣q^k:=N.card_subgroup_dvd_card.trans hk
    have hQcard:Nat.card (G⧸N)∣q^k:=N.card_quotient_dvd_card.trans hk
    obtain ⟨P,hP⟩:=ih (G⧸N) hQ ⟨k,hQcard⟩ X Y
      (fun x y => QuotientGroup.mk' N (f x y))
    exact extension_support hq N ⟨k,hNcard⟩ f P hP

/-- Full constructive support theorem for every finite solvable
q-smooth group, with arbitrary finite local input sets. -/
theorem solvable_support {q:ℕ}[NeZero q](hq:2 ≤ q)
    {G X Y:Type}[Group G][Finite G][Fintype X][Fintype Y]
    (h:Admissible q G)(f:X → Y → G):
    ∃ P:SyncProgram q G G X Y,GroupSupport P f := by
  obtain ⟨⟨l,hl⟩,hc⟩:=h
  exact derived_support q hq l G hl hc X Y f

#print axioms abelian_support
#print axioms extension_support
#print axioms solvable_support
end CommonMonodromy
