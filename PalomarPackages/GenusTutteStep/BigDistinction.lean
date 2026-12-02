module
public import SparsePaving
public import PolynomialEvent
@[expose] public section
namespace GenusTutteStep
open Classical Finset Matroid
noncomputable section
set_option linter.unusedSectionVars false

variable {E:Type*} [Fintype E] [DecidableEq E]

def interTest {k:ℕ}(i j:Fin k)(h:i<j):Test k := Sum.inr (⟨(i,j),h⟩, false)

@[simp] theorem interTest_set {k:ℕ}(A:Tuple E k)(i j:Fin k)(h:i<j):
    testSet A (interTest i j h)=A i∩A j:=rfl

def bigWitnessProfile (r p g:ℕ)(s:Test (g+1)→ℕ×ℕ):Prop :=
  (∀i:Fin g,s (.inl i.castSucc)=(r,r-1)) ∧
  (∀(i j:Fin g)(h:i<j),(s (interTest i.castSucc j.castSucc h)).1=p) ∧
  (s (.inl (Fin.last g))).1=1 ∧
  ∀i:Fin g,(s (interTest i.castSucc (Fin.last g) (Fin.castSucc_lt_last i))).1=1

abbrev CommonPoint {g:ℕ}(H:Fin g→Finset E) := {e:E // ∀i,e∈H i}
abbrev BigWitness (M:Matroid E)(r p g:ℕ) :=
  {A:Tuple E (g+1)//bigWitnessProfile r p g (genusProfile M A)}

theorem big_witness_first {g r p:ℕ}(M:Matroid E)(H:Fin g→Finset E)
    (hr:0 < r)(hd:∀S:Finset E,rankN M S=(if ∃i,S=H i then r-1 else min r S.card))
    (A:BigWitness M r p g)(i:Fin g) : ∃j,A.val i.castSucc=H j := by
  have h:=A.property.1 i
  change ((A.val i.castSucc).card,rankN M (A.val i.castSucc))=(r,r-1) at h
  have hc:(A.val i.castSucc).card=r:=congrArg Prod.fst h
  have hR:rankN M (A.val i.castSucc)=r-1:=congrArg Prod.snd h
  rw [hd] at hR
  by_contra hn
  rw [ite_eq_right hn,hc,min_self] at hR
  omega

theorem big_witness_injective {g r p:ℕ}(M:Matroid E)(H:Fin g→Finset E)
    (hr:0 < r)(hp:p < r)(hd:∀S:Finset E,rankN M S=(if ∃i,S=H i then r-1 else min r S.card))
    (A:BigWitness M r p g) : Function.Injective (fun i=>Classical.choose (big_witness_first M H hr hd A i)) := by
  intro i j h
  by_contra hn
  change Classical.choose (big_witness_first M H hr hd A i)=Classical.choose (big_witness_first M H hr hd A j) at h
  have hA: A.val i.castSucc=A.val j.castSucc := by
    rw [Classical.choose_spec (big_witness_first M H hr hd A i), Classical.choose_spec (big_witness_first M H hr hd A j),h]
  have hc : (A.val i.castSucc).card=r:=congrArg Prod.fst (A.property.1 i)
  rcases lt_or_gt_of_ne hn with hij|hji
  · have hi:=A.property.2.1 i j hij
    change (A.val i.castSucc∩A.val j.castSucc).card=p at hi
    rw [←hA,inter_self,hc] at hi
    omega
  · have hi:=A.property.2.1 j i hji
    change (A.val j.castSucc∩A.val i.castSucc).card=p at hi
    rw [←hA,inter_self,hc] at hi
    omega

def bigPerm {g r p:ℕ}(M:Matroid E)(H:Fin g→Finset E)
    (hr:0 < r)(hp:p < r)(hd:∀S:Finset E,rankN M S=(if ∃i,S=H i then r-1 else min r S.card))
    (A:BigWitness M r p g):Equiv.Perm (Fin g) :=
  Equiv.ofBijective _ ⟨big_witness_injective M H hr hp hd A,
    Finite.surjective_of_injective (big_witness_injective M H hr hp hd A)⟩

@[simp] theorem bigPerm_spec {g r p:ℕ}(M:Matroid E)(H:Fin g→Finset E)
    (hr:0 < r)(hp:p < r)(hd:∀S:Finset E,rankN M S=(if ∃i,S=H i then r-1 else min r S.card))
    (A:BigWitness M r p g)(i:Fin g):A.val i.castSucc=H (bigPerm M H hr hp hd A i) :=
  Classical.choose_spec (big_witness_first M H hr hd A i)

theorem big_witness_last {g r p:ℕ}(M:Matroid E)(A:BigWitness M r p g) :
    ∃ e:E,A.val (Fin.last g)={e} := Finset.card_eq_one.mp A.property.2.2.1

def bigPoint {g r p:ℕ}(M:Matroid E)(H:Fin g→Finset E)
    (hr:0 < r)(hp:p < r)(hd:∀S:Finset E,rankN M S=(if ∃i,S=H i then r-1 else min r S.card))
    (A:BigWitness M r p g):CommonPoint H := ⟨Classical.choose (big_witness_last M A),by
  intro j
  obtain ⟨i,hi⟩:∃i,bigPerm M H hr hp hd A i=j:=(bigPerm M H hr hp hd A).surjective j
  rw [←hi,←bigPerm_spec M H hr hp hd A i]
  have h:=A.property.2.2.2 i
  change (A.val i.castSucc∩A.val (Fin.last g)).card=1 at h
  rw [Classical.choose_spec (big_witness_last M A)] at h
  by_contra hn
  have he:A.val i.castSucc∩{Classical.choose (big_witness_last M A)}=∅:=by
    ext z
    simp only [mem_inter,mem_singleton,notMem_empty,iff_false]
    rintro ⟨hz,rfl⟩
    exact hn hz
  simp [he] at h⟩

@[simp] theorem bigPoint_spec {g r p:ℕ}(M:Matroid E)(H:Fin g→Finset E)
    (hr:0 < r)(hp:p < r)(hd:∀S:Finset E,rankN M S=(if ∃i,S=H i then r-1 else min r S.card))
    (A:BigWitness M r p g):A.val (Fin.last g)={(bigPoint M H hr hp hd A).val} :=
  Classical.choose_spec (big_witness_last M A)

def bigTuple {g:ℕ}(H:Fin g→Finset E)(σ:Equiv.Perm (Fin g))(e:CommonPoint H):Tuple E (g+1) :=
  Fin.lastCases {e.val} (fun i=>H (σ i))

@[simp] theorem bigTuple_last {g:ℕ}(H:Fin g→Finset E)(σ:Equiv.Perm (Fin g))(e:CommonPoint H):
    bigTuple H σ e (Fin.last g)={e.val}:=by simp [bigTuple]
@[simp] theorem bigTuple_castSucc {g:ℕ}(H:Fin g→Finset E)(σ:Equiv.Perm (Fin g))(e:CommonPoint H)(i:Fin g):
    bigTuple H σ e i.castSucc=H (σ i):=by simp [bigTuple]

theorem bigTuple_witness {g r p:ℕ}(M:Matroid E)(H:Fin g→Finset E)
    (hd:∀S:Finset E,rankN M S=(if ∃i,S=H i then r-1 else min r S.card))
    (hc:∀i,(H i).card=r)(hm:∀i j,i≠j→(H i∩H j).card=p)
    (σ:Equiv.Perm (Fin g))(e:CommonPoint H):bigWitnessProfile r p g (genusProfile M (bigTuple H σ e)) := by
  refine ⟨?_,?_,?_,?_⟩
  · intro i
    change ((bigTuple H σ e i.castSucc).card,rankN M (bigTuple H σ e i.castSucc))=(r,r-1)
    rw [bigTuple_castSucc,hc,hd,ite_eq_left ⟨σ i,rfl⟩]
  · intro i j hij
    change (bigTuple H σ e i.castSucc∩bigTuple H σ e j.castSucc).card=p
    rw [bigTuple_castSucc,bigTuple_castSucc]
    exact hm _ _ (fun h=>hij.ne (σ.injective h))
  · change (bigTuple H σ e (Fin.last g)).card=1
    simp
  · intro i
    change (bigTuple H σ e i.castSucc∩bigTuple H σ e (Fin.last g)).card=1
    rw [bigTuple_castSucc,bigTuple_last,inter_eq_right.mpr (singleton_subset_iff.mpr (e.property (σ i)))]
    simp

def bigWitnessEquiv {g r p:ℕ}(M:Matroid E)(H:Fin g→Finset E)
    (hr:0 < r)(hp:p < r)
    (hd:∀S:Finset E,rankN M S=(if ∃i,S=H i then r-1 else min r S.card))
    (hc:∀i,(H i).card=r)(hm:∀i j,i≠j→(H i∩H j).card=p):
    BigWitness M r p g ≃ Equiv.Perm (Fin g) × CommonPoint H where
  toFun A:=⟨bigPerm M H hr hp hd A,bigPoint M H hr hp hd A⟩
  invFun a:=⟨bigTuple H a.1 a.2,bigTuple_witness M H hd hc hm a.1 a.2⟩
  left_inv A:=by
    apply Subtype.ext
    funext i
    refine Fin.lastCases ?_ (fun j=>?_) i
    · change bigTuple H _ _ (Fin.last g)=A.val (Fin.last g)
      rw [bigTuple_last]
      exact (bigPoint_spec M H hr hp hd A).symm
    · change bigTuple H _ _ j.castSucc=A.val j.castSucc
      rw [bigTuple_castSucc]
      exact (bigPerm_spec M H hr hp hd A j).symm
  right_inv a:=by
    have hH:Function.Injective H:=by
      intro i j h
      by_contra hn
      have hh:=hm i j hn
      rw [←h,inter_self,hc] at hh
      omega
    apply Prod.ext
    · apply Equiv.ext
      intro i
      change bigPerm M H hr hp hd ⟨bigTuple H a.1 a.2,bigTuple_witness M H hd hc hm a.1 a.2⟩ i=a.1 i
      apply hH
      rw [←bigPerm_spec M H hr hp hd ⟨bigTuple H a.1 a.2,bigTuple_witness M H hd hc hm a.1 a.2⟩ i]
      exact bigTuple_castSucc H a.1 a.2 i
    · apply Subtype.ext
      have hh:=bigPoint_spec M H hr hp hd
        ⟨bigTuple H a.1 a.2,bigTuple_witness M H hd hc hm a.1 a.2⟩
      change bigTuple H a.1 a.2 (Fin.last g)={↑(bigPoint M H hr hp hd ⟨bigTuple H a.1 a.2,bigTuple_witness M H hd hc hm a.1 a.2⟩)} at hh
      rw [bigTuple_last] at hh
      exact singleton_inj.mp hh.symm

theorem big_witness_count {g r p:ℕ}(M:Matroid E)(H:Fin g→Finset E)
    (hr:0 < r)(hp:p < r)
    (hd:∀S:Finset E,rankN M S=(if ∃i,S=H i then r-1 else min r S.card))
    (hc:∀i,(H i).card=r)(hm:∀i j,i≠j→(H i∩H j).card=p):
    Nat.card (BigWitness M r p g)=Nat.card (Equiv.Perm (Fin g))*Nat.card (CommonPoint H) := by
  rw [Nat.card_congr (bigWitnessEquiv M H hr hp hd hc hm),Nat.card_prod]

theorem big_genus_ne {E':Type*}[Fintype E'][DecidableEq E'] {g r p:ℕ}
    (M:Matroid E)(M':Matroid E')(H:Fin g→Finset E)(H':Fin g→Finset E')
    (hr:0 < r)(hp:p < r)(hR:M.eRank.toNat=r)(hR':M'.eRank.toNat=r)
    (hd:SparseRank M r H)(hd':SparseRank M' r H')
    (hc:∀i,(H i).card=r)(hc':∀i,(H' i).card=r)
    (hm:∀i j,i≠j→(H i∩H j).card=p)(hm':∀i j,i≠j→(H' i∩H' j).card=p)
    (hne:Nat.card (CommonPoint H)≠Nat.card (CommonPoint H')) :
    genusTutte M (g+1)≠genusTutte M' (g+1) := by
  intro he
  have h:=genus_event_eq M M' r hR hR'
    (profile_valid M r H hd hc) (profile_valid M' r H' hd' hc') he (bigWitnessProfile r p g)
  change Nat.card (BigWitness M r p g)=Nat.card (BigWitness M' r p g) at h
  rw [big_witness_count M H hr hp hd hc hm,big_witness_count M' H' hr hp hd' hc' hm'] at h
  have hpos:0<Nat.card (Equiv.Perm (Fin g)):=Nat.card_pos
  exact hne (Nat.eq_of_mul_eq_mul_left hpos h)

#print axioms big_genus_ne
#print axioms big_witness_count
end
end GenusTutteStep
