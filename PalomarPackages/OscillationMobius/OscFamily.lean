module
public import OscPacking
@[expose] public section
namespace Oscillation

def singleton : Block := ⟨1,0⟩

def endpoints (b:Bool) : List Block := if b then [singleton] else []

def family (b:Block) (r:ℕ) (l t:Bool) : List Block :=
  endpoints l ++ List.replicate r b ++ endpoints t

def firstStart (p s:ℕ) (b:Block) : ℕ :=
  if b.size≤2 ∨ b.phase=(p+s)%2 then s else s+1

def stride (b:Block) : ℕ :=
  if b.size≤2 ∨ b.size%2=1 then b.size+1 else b.size+2

theorem firstStart_ge (p s:ℕ) (b:Block) : s≤firstStart p s b := by
  unfold firstStart; split_ifs <;> omega

theorem firstStart_phase (p s:ℕ) (b:Block) (hb:b.Valid) :
    b.size≤2 ∨ b.phase=(p+firstStart p s b)%2 := by
  unfold firstStart
  split_ifs with h
  · exact h
  · right
    have hp:=hb.2.1
    omega

theorem firstStart_min {p s i:ℕ} {b:Block} (hi:s≤i)
    (hp:b.size≤2 ∨ b.phase=(p+i)%2) : firstStart p s b≤i := by
  unfold firstStart
  split_ifs with h
  · exact hi
  · by_contra hn
    have he:i=s:=by omega
    exact h (by simpa [he] using hp)

theorem packed_cons_iff {p s n:ℕ} {b:Block} {bs:List Block} (hb:b.Valid) :
    PackedAt p s n (b::bs) ↔
      firstStart p s b+b.size≤n ∧ PackedAt p (firstStart p s b+b.size+1) n bs := by
  constructor
  · rintro ⟨i,hi,hs,hp,ht⟩
    have hm:=firstStart_min hi hp
    exact ⟨by omega,packed_mono (by omega) le_rfl ht⟩
  · rintro ⟨h1,h2⟩
    exact ⟨_,firstStart_ge _ _ _,h1,firstStart_phase _ _ _ hb,h2⟩

theorem firstStart_repeat (p s:ℕ) (b:Block) (hb:b.Valid) :
    firstStart p (firstStart p s b+b.size+1) b=firstStart p s b+stride b := by
  have hphase := firstStart_phase p s b hb
  generalize hf : firstStart p s b = f at *
  unfold stride firstStart
  have hp := hb.2.1
  by_cases hsmall:b.size≤2
  · simp [hsmall]
    omega
  · have hpar := hphase.resolve_left hsmall
    split_ifs <;> omega

theorem firstStart_plus_two (p s:ℕ) (b:Block) :
    firstStart p (s+2) b=firstStart p s b+2 := by
  unfold firstStart
  split_ifs <;> omega

theorem singleton_valid : singleton.Valid := by norm_num [singleton,Block.Valid]
theorem singleton_start (p s:ℕ) : firstStart p s singleton=s := by simp [firstStart,singleton]

theorem packed_endpoints (p s n:ℕ) (t:Bool) : PackedAt p s n (endpoints t) ↔
    (t=true → s+1≤n) := by
  cases t
  · simp [endpoints,PackedAt]
  · change PackedAt p s n [singleton] ↔ (_ = true → s+1≤n)
    rw [packed_cons_iff singleton_valid,singleton_start]
    simp [singleton,PackedAt]

theorem packed_repeated (b:Block) (hb:b.Valid) (r p s n:ℕ) (t:Bool) :
    PackedAt p s n (List.replicate (r+1) b ++ endpoints t) ↔
      firstStart p s b+r*stride b+b.size+2*t.toNat≤n := by
  induction r generalizing s with
  | zero =>
    change PackedAt p s n (b::endpoints t) ↔ _
    rw [packed_cons_iff hb,packed_endpoints]
    cases t <;> simp
    omega
  | succ r ih =>
    rw [List.replicate_succ,List.cons_append,packed_cons_iff hb,ih,firstStart_repeat p s b hb]
    simp only [Nat.add_mul,Nat.one_mul]
    omega

theorem packed_family (b:Block) (hb:b.Valid) (r p n:ℕ) (l t:Bool) :
    PackedAt p 0 n (family b (r+1) l t) ↔
      firstStart p 0 b+r*stride b+b.size+2*(l.toNat+t.toNat)≤n := by
  cases l
  · change PackedAt p 0 n (List.replicate (r+1) b ++ endpoints t) ↔ _
    rw [packed_repeated b hb]
    simp
  · change PackedAt p 0 n (singleton :: (List.replicate (r+1) b ++ endpoints t)) ↔ _
    rw [packed_cons_iff singleton_valid,singleton_start]
    change 1≤n ∧ PackedAt p 2 n (List.replicate (r+1) b ++ endpoints t) ↔ _
    rw [packed_repeated b hb]
    have ht:=firstStart_plus_two p 0 b
    simp only [Nat.zero_add] at ht
    rw [ht]
    simp
    omega

#print axioms packed_family
end Oscillation
