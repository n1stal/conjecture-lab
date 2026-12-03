module
public import ThreeProfilePacking
@[expose] public section
namespace GillBell.Three
open scoped BigOperators
noncomputable section
variable {Y Z : Type} [Fintype Y] [DecidableEq Y] [DecidableEq Z]
def genuine (W:Y→Fin 3→Z→Bool→ℝ) (y:Y) : Prop := ∃p q,field W y p≠field W y q

theorem exists_two_genuine [Nonempty Y] [Nonempty Z] (W:Y→Fin 3→Z→Bool→ℝ) 
    (L:ℝ) (hf:ProperFacet W L) (hm:∀b a,payoff W b a≤L) :
    ∃u v:Y,u≠v ∧ genuine W u ∧ genuine W v := by
  classical
  by_contra! no
  have only : ∃y₀:Y,∀y,y≠y₀→¬genuine W y := by
    by_cases h:∃y,genuine W y
    · obtain ⟨y₀,hy⟩:=h
      exact ⟨y₀,fun y hne hh=>no y₀ y (Ne.symm hne) hy hh⟩
    · exact ⟨Classical.ofNonempty,fun y _ h'=>h ⟨y,h'⟩⟩
  obtain ⟨y₀,ho⟩:=only
  have same (b b':Y→Z) (hh:b y₀=b' y₀) (a:Word) :
      payoff W b a=payoff W b' a := by
    apply Finset.sum_congr rfl
    intro y _
    by_cases e:y=y₀
    · subst y; rw [hh]
    · have e':field W y (b y)=field W y (b' y):=by
        by_contra hh';exact ho y e ⟨_,_,hh'⟩
      exact congrFun e' a
  have allflat (b:Y→Z) (i:Fin 3) : 
      (∑y,W y i (b y) false)=(∑y,W y i (b y) true) := by
    have ex (s:Bool) : ∃a:Word,payoff W b a=L ∧ a i=s := by
      obtain ⟨b',a,h,e,v⟩:=facet_event_coverage W L hf y₀ i (b y₀) s
      exact ⟨a,(same b b' e.symm a).trans h,v⟩
    obtain ⟨a,h,e⟩:=ex true
    obtain ⟨a',h',e'⟩:=ex false
    have h₀:=column_optimal W L hm b a h i false
    have h₁:=column_optimal W L hm b a' h' i true
    rw [e] at h₀;rw [e'] at h₁
    exact le_antisymm h₀ h₁
  have any (b:Y→Z) (a a':Word) : payoff W b a=payoff W b a' := by
    unfold payoff
    rw [Finset.sum_comm,Finset.sum_comm (s:=Finset.univ) (t:=Finset.univ) 
      (f:=fun y i=>W y i (b y) (a' i))]
    apply Finset.sum_congr rfl
    intro i _
    cases a i <;> cases a' i <;>first | rfl | exact allflat b i | exact (allflat b i).symm
  have hall (b:Y→Z) (a:Word) : payoff W b a=L := by
    obtain ⟨b',a',h,e,_⟩:=facet_event_coverage W L hf y₀ 0 (b y₀) false
    exact (any b a a').trans ((same b b' e.symm a').trans h)
  exact hf.2 y₀ 0 Classical.ofNonempty false 0 (fun b a=>by simp [hall])

omit [DecidableEq Z] in theorem replace_label (W:Y→Fin 3→Z→Bool→ℝ)
    (b:Y→Z) (a:Word) (y:Y) (p:Z) (e:field W y p a=field W y (b y) a) :
    payoff W (Function.update b y p) a=payoff W b a := by
  apply Finset.sum_congr rfl
  intro j _
  by_cases h:j=y
  · subst j;simpa only [field,Function.update_self] using e
  · simp [Function.update_of_ne h]

open Packing in theorem two_genuine_impossible (W:Y→Fin 3→Z→Bool→ℝ)
    (L:ℝ) (hf:ProperFacet W L) (hm:∀b a,payoff W b a≤L) (hn:NoQ W L)
    (site:Bool→Y) (inv:Y→Bool) (left:Function.LeftInverse inv site)
    (p q:Bool→Z) (d:∀j,field W (site j) (p j)≠field W (site j) (q j)) : False := by
  classical
  let enc (j:Bool) (r:Z) : Bool := decide (field W (site j) r=field W (site j) (q j))
  have label (j:Bool) (r:Z) : field W (site j) r=
      if enc j r then field W (site j) (q j) else field W (site j) (p j) := by
    rcases two_profiles W L hf hm hn (site j) (p j) (q j) (d j) r with h|h
    · simp [enc,h,d j]
    · simp [enc,h]
  let both (j:Bool):=roster W L (site j) (p j)∩roster W L (site j) (q j)
  have one (j:Bool) : (both j).card≤1:=one_inter W L hf hm hn (site j) _ _ (d j)
  have common (j:Bool) : ∃u:Word,∀a∈both j,a=u := by
    by_cases e:(both j).Nonempty
    · obtain ⟨u,hu⟩:=e
      exact ⟨u,fun a ha=>Finset.card_le_one.mp (one j) a ha u hu⟩
    · exact ⟨fun _=>false,fun a ha=>False.elim (e ⟨a,ha⟩)⟩
  choose anchor hanchor using common
  let τ:=fun j i=>bit (anchor j i)
  let resp (a:Word) (j:Bool) : Bool:=decide (field W (site j) (p j) a<field W (site j) (q j) a)
  let R:= {v:(Y→Z)×Word // payoff W v.1 v.2=L}
  let A:R→Word:=fun r=>r.1.2
  let B:R→Bool→Bool:=fun r j=>enc j (r.1.1 (site j))
  have stable (r:R) (j:Bool) : B r j=resp (A r) j ∨ ∀i,bit (A r i)=τ j i := by
    let b:=r.1.1;let a:=r.1.2;let y:=site j
    have h:payoff W b a=L:=r.2
    have eq:=congrFun (label j (b y)) a
    have opt (v:Z) : field W y v a≤field W y (b y) a:=row_optimal W L hm b a h y v
    by_cases ec:enc j (b y)=true
    · rw [ec] at eq
      simp only [ite_true] at eq
      by_cases ep:field W y (p j) a<field W y (q j) a
      · left;change enc j (b y)=decide (field W y (p j) a<field W y (q j) a);simp only [ec,ep,decide_true]
      · have eqp:field W y (p j) a=field W y (b y) a :=by have v:=opt (p j);linarith [not_lt.mp ep]
        have mem (v:Z) (ev:field W y v a=field W y (b y) a) : a∈roster W L y v :=by
          apply (mem_roster W L y v a).mpr
          exact ⟨Function.update b y v,(replace_label W b a y v ev).trans h,Function.update_self ..⟩
        have ha:=hanchor j a (Finset.mem_inter.mpr ⟨mem _ eqp,mem _ eq.symm⟩)
        right;intro i;exact congrArg (fun a:Word=>bit (a i)) ha
    · left
      have ec':enc j (b y)=false:=by simpa using ec
      rw [ec'] at eq
      simp only [Bool.false_eq_true,ite_false] at eq
      have hq:=opt (q j)
      have hp':¬field W y (p j) a<field W y (q j) a:=by linarith
      change enc j (b y)=decide (field W y (p j) a<field W y (q j) a)
      simp only [ec',hp',decide_false]
  let lift (h:Bool→Bool) (y:Y):=if h (inv y) then q (inv y) else p (inv y)
  have lift_eq (h:Bool→Bool) (j:Bool) : enc j (lift h (site j))=h j := by
    cases e:h j <;>simp [lift,left j,e,enc,d j]
  let F (w:Word×(Bool→Bool)) := L-payoff W (lift w.2) w.1
  have fc (z:Coef (Fin 3) Bool) (hz:∀r,ev τ z (A r) (B r)=0) :
      ∃k:ℝ,∀w:Word×(Bool→Bool),ev τ z w.1 w.2=k*F w := by
    let H:Y→Fin 3→Z→Bool→ℝ:=fun y i o s=>
      (if y=site false then z.2.1 i*bit s else 0) +
      ∑j:Bool,if y=site j then (z.2.2 j i*(bit s-τ j i))*bit (enc j o) else 0
    have evH (b:Y→Z) (a:Word) : payoff H b a=ev τ z a (fun j=>enc j (b (site j)))-z.1 := by
      have hA : (∑ y,∑ i,if y=site false then z.2.1 i*bit (a i) else 0) =
          ∑i,z.2.1 i*bit (a i) := by
        rw [Finset.sum_comm];simp [Finset.sum_ite_eq']
      have hB : (∑ y,∑ i,∑ j:Bool,if y=site j then
          (z.2.2 j i*(bit (a i)-τ j i))*bit (enc j (b y)) else 0) =
          ∑ j:Bool,( (∑i,z.2.2 j i*bit (a i))-(∑i,z.2.2 j i*τ j i))*
            bit (enc j (b (site j))) := by
        conv_lhs => arg 2;ext y;rw [Finset.sum_comm]
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro j _
        rw [Finset.sum_comm]
        simp [Finset.sum_ite_eq',mul_sub,sub_mul,Finset.sum_sub_distrib,Finset.sum_mul]
      unfold payoff H
      simp only [Finset.sum_add_distrib,hA,hB]
      unfold ev
      ring
    have neg (b:Y→Z) (a:Word) : z.1-payoff (fun y i o s=> -H y i o s) b a=
        ev τ z a (fun j=>enc j (b (site j))) :=by
      have he:=evH b a
      simp [payoff,Finset.sum_neg_distrib] at he ⊢
      linarith
    obtain ⟨k,hk⟩:=hf.1 (fun y i o s=> -H y i o s) z.1 (fun b a h=>by
      rw [neg];exact hz ⟨(b,a),h⟩)
    refine ⟨k,fun w=>?_⟩
    have hh:=hk (lift w.2) w.1
    rw [neg] at hh
    simpa only [lift_eq,F] using hh
  have hk:=support_packing τ A B resp stable F fc
  norm_num at hk

theorem three_binary_all_outputs_violation [Nonempty Y] [Nonempty Z]
    (W:Y→Fin 3→Z→Bool→ℝ) (L:ℝ) (hf:ProperFacet W L) (hm:∀b a,payoff W b a≤L) :
    ∃a₀ a₁ b₀ b₁ ε u v,0<ε ∧ L<restrictedBornScore W a₀ a₁ b₀ b₁ ε u v := by
  classical
  by_contra! hn
  obtain ⟨u,v,huv,⟨p₀,q₀,d₀⟩,⟨p₁,q₁,d₁⟩⟩:=exists_two_genuine W L hf hm
  let site (j:Bool):=if j then v else u
  let inv (y:Y):=decide (y=v)
  let p (j:Bool):=if j then p₁ else p₀
  let q (j:Bool):=if j then q₁ else q₀
  apply two_genuine_impossible W L hf hm hn site inv _ p q
  · intro j;cases j <;>simp_all [site,p,q]
  · intro j;cases j <;>simp_all [site,inv]

#print axioms three_binary_all_outputs_violation
end
end GillBell.Three
