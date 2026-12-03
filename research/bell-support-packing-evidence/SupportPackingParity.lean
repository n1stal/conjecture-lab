module
public import SupportPackingBridge
@[expose] public section
namespace GillBell.Packing
open scoped BigOperators
noncomputable section
variable {A B X Y : Type} [Fintype A] [Fintype B] [Fintype X] [Fintype Y]
variable [DecidableEq A] [DecidableEq X] [DecidableEq Y]
def signed (b:Bool) : ℝ := if b then -1 else 1

omit [Fintype A] [Fintype X] [Fintype Y] [DecidableEq A] [DecidableEq X] [DecidableEq Y] in
theorem pack_patterns {P:Type} [Fintype P] (f:P→A→Bool) (hinj:Function.Injective f)
    (v:A→ℝ) (C:B→A→ℝ) (hv:∀i,v i≠0)
    (hc:∀p,∃j e,∀i,C j i=signed e*signed (f p i)*v i) :
    Fintype.card P≤2*Fintype.card B := by
  classical
  choose j e hj using hc
  have hpair : Function.Injective (fun p=> (e p,j p)) := by
    intro p q he
    have he1 : e p=e q := congrArg Prod.fst he
    have he2 : j p=j q := congrArg Prod.snd he
    apply hinj
    funext i
    have hh := (hj p i).symm.trans ((congrArg (fun j=>C j i) he2).trans (hj q i))
    rw [he1] at hh
    have hss := (mul_left_inj' (hv i)).mp hh
    have hn : signed (e q)≠0 := by cases e q <;> norm_num [signed]
    have hsig := (mul_right_inj' hn).mp hss
    have si:Function.Injective signed := by
      intro x y hxy
      cases x <;> cases y <;> norm_num [signed] at *
    exact si hsig
  simpa using Fintype.card_le_of_injective _ hpair

theorem pack_arithmetic (d n:ℕ) (hd:3≤d) (hn:2^(d-1)≤2*n) :
    2^d<d*(n+1) := by
  by_cases he:d=3
  · subst d
    norm_num at hn ⊢
    omega
  · have hd':4≤d:=by omega
    have h :2^d=2^(d-1)*2:=by
      rw [←Nat.pow_succ]
      congr 1
      omega
    rw [h,Nat.mul_add,Nat.mul_one]
    have h4:=Nat.mul_le_mul_right 2 hn
    have h5:=Nat.mul_le_mul_right n hd'
    omega

omit [Fintype X] in
/-- Parameterize 2^(d−1) locally distinguishable even Alice flips by choosing
the other d−1 coordinates freely and correcting the parity at the anchor. -/
theorem parity_cover_count (ax:A→X) (ha:Function.Injective ax) (a₀:A)
    (v:A→ℝ) (C:B→A→ℝ) (hv:∀i,v i≠0)
    (hcov:∀t:Finset X, Even t.card→∃j e,∀i,C j i=signed e*signed (decide (ax i∈t))*v i) :
    2^(Fintype.card A-1)≤2*Fintype.card B := by
  classical
  let Z:={i:A//i≠a₀}
  let η:Z→X:=fun i=>ax i.1
  have hη : Function.Injective η:=ha.comp Subtype.val_injective
  let raw:(Z→Bool)→Finset X:=fun p=>(Finset.univ.filter (fun u=>p u=true)).image η
  have hmem (p:Z→Bool) (u:Z) : η u∈raw p↔p u=true := by
    simp [raw,hη.eq_iff]
  have hnot (p:Z→Bool) : ax a₀∉raw p := by
    intro h
    obtain ⟨u,_,hu⟩:=Finset.mem_image.mp h
    exact u.2 (ha hu)
  let full:(Z→Bool)→Finset X := fun p=>if Even (raw p).card then raw p else insert (ax a₀) (raw p)
  have heven (p:Z→Bool):Even (full p).card := by
    by_cases h:Even (raw p).card
    · simp [full,h]
    · simp [full,h,Finset.card_insert_of_notMem (hnot p),Nat.even_add_one]
  have hlocal (p:Z→Bool) (u:Z) : η u∈full p↔p u=true := by
    have hne:η u ≠ ax a₀ := fun hh=>u.2 (ha hh)
    by_cases h:Even (raw p).card
    · simpa [full,h] using hmem p u
    · simpa [full,h,hne] using hmem p u
  let f:(Z→Bool)→A→Bool := fun p i=>decide (ax i∈full p)
  have hf:Function.Injective f := by
    intro p q he
    funext i
    have h := congrFun he i.1
    change decide (η i∈full p)=decide (η i∈full q) at h
    simpa [hlocal] using h
  have h := pack_patterns f hf v C hv (fun p=>hcov (full p) (heven p))
  have hz:Fintype.card Z=Fintype.card A-1 := by
    change Fintype.card {i:A // ¬i=a₀}=_
    rw [Fintype.card_subtype_compl (fun i:A=>i=a₀)]
    simp
  simpa [hz] using h

theorem parity_physical_violation (W:X→Y→Bool→Bool→ℝ) (L:ℝ) (hf:ProperFacet W L)
    (hm:∀a b,payoff W a b≤L) (ax:A→X) (byy:B→Y) (rx:X→A) (ry:Y→B)
    (ha:Function.LeftInverse rx ax) (hb:Function.LeftInverse ry byy) (a₀:A) (j₀:B)
    (hs:∀i j,cross W i (byy j)≠0 ↔ ∃k,ax k=i) (hd:3≤Fintype.card A)
    (hcov:∀t:Finset X,Even t.card→∃j e,∀i,cross W (ax i) (byy j)=
      signed e*signed (decide (ax i∈t))*cross W (ax i) (byy j₀)) :
    ∃ a₂ a₃ b₂ b₃ ε u v,0<ε ∧ L<restrictedBornScore (swapW W) a₂ a₃ b₂ b₃ ε u v := by
  have hn:=parity_cover_count ax ha.injective a₀
    (fun i=>cross W (ax i) (byy j₀)) (fun j i=>cross W (ax i) (byy j))
    (fun i=>(hs (ax i) j₀).2 ⟨i,rfl⟩) hcov
  exact physical_surplus_violation W L hf hm ax byy rx ry ha hb (byy j₀) hs
    (pack_arithmetic _ _ hd hn)
#print axioms parity_physical_violation
end
end GillBell.Packing

