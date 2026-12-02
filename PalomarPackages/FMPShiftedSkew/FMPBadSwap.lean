module
public import FMPFamilies
@[expose] public section
namespace FMPShifted
noncomputable section
open Finset
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1000000
variable {n:ℕ} {src snk:Fin n→Point}

abbrev BadFamily (src snk:Fin n→Point) := {p:WrappedFamily src snk // HasCollision p}
noncomputable instance (src snk:Fin n→Point):Fintype (BadFamily src snk):=Fintype.ofFinite _

def firstTime (p:BadFamily src snk):ℕ := by
  classical
  exact Nat.find p.property

theorem firstTime_spec (p:BadFamily src snk):
    ∃ i j,Collision p.val (firstTime p) i j := by
  classical
  exact Nat.find_spec p.property

theorem firstTime_le (p:BadFamily src snk) (t:ℕ) (h:∃ i j,Collision p.val t i j):
    firstTime p≤t := by
  classical
  exact Nat.find_min' p.property h

def hitPairs (p:WrappedFamily src snk) (t:ℕ):Finset (Fin n×Fin n) := by
  classical
  exact univ.filter (fun ij=>Collision p t ij.1 ij.2)

theorem mem_hitPairs (p:WrappedFamily src snk) (t:ℕ) (ij:Fin n×Fin n):
    ij∈hitPairs p t ↔ Collision p t ij.1 ij.2 := by
  classical
  simp [hitPairs]

theorem hitPairs_nonempty (p:WrappedFamily src snk) (t:ℕ)
    (h:∃ i j,Collision p t i j):(hitPairs p t).Nonempty := by
  obtain ⟨i,j,hij⟩:=h
  refine ⟨(i,j),?_⟩
  classical
  simp [hitPairs,hij]

def pairCode (n:ℕ) := Fintype.equivFin (Fin n×Fin n)

def firstPair (p:WrappedFamily src snk) (t:ℕ) (h:∃ i j,Collision p t i j):Fin n×Fin n :=
  (pairCode n).symm (((hitPairs p t).image (pairCode n)).min'
    ((hitPairs_nonempty p t h).image _))

theorem firstPair_spec (p:WrappedFamily src snk) (t:ℕ) (h:∃ i j,Collision p t i j):
    Collision p t (firstPair p t h).1 (firstPair p t h).2 := by
  classical
  let s:Finset (Fin (Fintype.card (Fin n×Fin n))):=(hitPairs p t).image (pairCode n)
  have hm:s.min' ((hitPairs_nonempty p t h).image _) ∈ s :=min'_mem _ _
  obtain ⟨ij,hij,hcode⟩:=mem_image.mp hm
  have hpair:ij=firstPair p t h:=by
    unfold firstPair
    rw [←hcode,Equiv.symm_apply_apply]
  rw [←hpair]
  simpa [hitPairs] using hij

theorem firstPair_congr (p q:WrappedFamily src snk) (t u:ℕ)
    (hp:∃ i j,Collision p t i j) (hq:∃ i j,Collision q u i j)
    (h:hitPairs p t=hitPairs q u) :
    firstPair p t hp=firstPair q u hq := by
  unfold firstPair
  congr 1
  have he:((hitPairs p t).image (pairCode n))=((hitPairs q u).image (pairCode n)):=congrArg (fun s:Finset (Fin n×Fin n)=>s.image (pairCode n)) h
  apply le_antisymm
  · apply min'_le
    rw [he]
    exact min'_mem _ _
  · apply min'_le
    rw [←he]
    exact min'_mem _ _

def badPair (p:BadFamily src snk):Fin n×Fin n := firstPair p.val (firstTime p) (firstTime_spec p)

theorem badPair_spec (p:BadFamily src snk):
    Collision p.val (firstTime p) (badPair p).1 (badPair p).2 :=
  firstPair_spec _ _ _

def badSwap (p:BadFamily src snk):BadFamily src snk :=
  let t:=firstTime p
  let ij:=badPair p
  ⟨familySwap p.val t ij.1 ij.2 (badPair_spec p),
   ⟨t,ij.1,ij.2,familySwap_collision _ _ _ _ (badPair_spec p)⟩⟩

theorem badSwap_val (p:BadFamily src snk):
    (badSwap p).val=familySwap p.val (firstTime p) (badPair p).1 (badPair p).2 (badPair_spec p) := rfl

theorem badSwap_time (p:BadFamily src snk):firstTime (badSwap p)=firstTime p := by
  have hle:firstTime (badSwap p)≤firstTime p:=
    firstTime_le _ _ ⟨(badPair p).1,(badPair p).2,
      familySwap_collision _ _ _ _ (badPair_spec p)⟩
  apply le_antisymm hle
  obtain ⟨i,j,hij⟩:=firstTime_spec (badSwap p)
  apply firstTime_le p _
  refine ⟨i,j,?_⟩
  rw [badSwap_val] at hij
  exact (familySwap_collision_iff _ _ _ _ (badPair_spec p) i j _ hle).mp hij

theorem badSwap_pair (p:BadFamily src snk):badPair (badSwap p)=badPair p := by
  classical
  apply firstPair_congr
  rw [badSwap_time]
  ext ij
  rw [mem_hitPairs,mem_hitPairs,badSwap_val]
  exact familySwap_collision_iff _ _ _ _ (badPair_spec p) ij.1 ij.2 _ le_rfl

theorem badSwap_involutive : Function.Involutive (badSwap (src:=src) (snk:=snk)) := by
  intro p
  apply Subtype.ext
  have htime:=badSwap_time p
  have hpair:=badSwap_pair p
  -- The proof argument is irrelevant, so replacing the selected pair and
  -- time reduces exactly to the family involution.
  calc
    (badSwap (badSwap p)).val =
      familySwap (badSwap p).val (firstTime (badSwap p)) (badPair (badSwap p)).1
        (badPair (badSwap p)).2 (badPair_spec (badSwap p)) := badSwap_val _
    _=familySwap (badSwap p).val (firstTime p) (badPair p).1 (badPair p).2
      (familySwap_collision _ _ _ _ (badPair_spec p)) := by
        congr 1
        · exact congrArg Prod.fst hpair
        · exact congrArg Prod.snd hpair
    _=p.val:=familySwap_twice _ _ _ _ (badPair_spec p)

def familySign (p:WrappedFamily src snk):ℤ := (Equiv.Perm.sign p.1:ℤ)

theorem badSwap_sign (p:BadFamily src snk):
    familySign (badSwap p).val=-familySign p.val := by
  unfold familySign
  rw [badSwap_val,familySwap_perm,Equiv.Perm.sign_mul,Equiv.Perm.sign_swap (ne_of_lt (badPair_spec p).1)]
  simp

theorem bad_sign_sum : (∑ p:BadFamily src snk,familySign p.val)=0 := by
  classical
  apply Finset.sum_ninvolution badSwap
  · intro p
    rw [badSwap_sign]
    omega
  · intro p hp he
    have h:=badSwap_sign p
    rw [he] at h
    exact hp (by omega)
  · intro p
    exact mem_univ _
  · exact badSwap_involutive

end
end FMPShifted
