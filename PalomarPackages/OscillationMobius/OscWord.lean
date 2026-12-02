module
public import OscPathDeletion
public import Mathlib.Data.List.Basic
@[expose] public section
namespace Oscillation

structure Block where
  size : ℕ
  phase : ℕ
  deriving DecidableEq

def Block.Valid (b:Block) : Prop :=
  0<b.size ∧ b.phase<2 ∧ (b.size≤2 → b.phase=0)

def canonical (n p:ℕ) : List Block :=
  if n=0 then [] else [⟨n,if n≤2 then 0 else p⟩]

def decode : List Block → Perm
  | [] => []
  | b::bs => piece b.size b.phase ++ (decode bs).map (·+b.size)

def sizeSum : List Block → ℕ
  | [] => 0
  | b::bs => b.size + sizeSum bs

theorem piece_mem_lt {n p x:ℕ} (hx:x∈piece n p) : x<n := by
  unfold piece at hx
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hx
  exact key_lt (key_lt i.isLt)

theorem decode_length (bs:List Block) : (decode bs).length=sizeSum bs := by
  induction bs with
  | nil => rfl
  | cons b bs ih => simp [decode,sizeSum,piece_length,ih]

theorem decode_mem_lt {bs:List Block} {x:ℕ} (hx:x∈decode bs) : x<sizeSum bs := by
  induction bs generalizing x with
  | nil => simp [decode] at hx
  | cons b bs ih =>
    simp only [decode,List.mem_append,List.mem_map] at hx
    rcases hx with hx|⟨y,hy,rfl⟩
    · have := piece_mem_lt hx; simp [sizeSum]; omega
    · have := ih hy; simp [sizeSum]; omega

theorem decode_append (as bs:List Block) :
    decode (as++bs) = decode as ++ (decode bs).map (·+sizeSum as) := by
  induction as with
  | nil => simp [decode,sizeSum]
  | cons a as ih =>
    simp only [List.cons_append,decode,ih,List.map_append,List.map_map,sizeSum,List.append_assoc]
    congr 2
    apply List.map_congr_left
    intro x _
    simp
    omega

theorem piece_small_phase {n p:ℕ} (hn:n≤2) (hp:p<2) : piece n p=piece n 0 := by
  have hh : n=0∨n=1∨n=2 := by omega
  have hpp : p=0∨p=1 := by omega
  rcases hh with rfl|rfl|rfl <;> rcases hpp with rfl|rfl <;> decide

theorem canonical_valid {n p:ℕ} (hp:p<2) :
    ∀ b∈canonical n p,b.Valid := by
  intro b hb
  unfold canonical at hb
  split at hb
  · simp at hb
  · simp only [List.mem_singleton] at hb
    subst b
    refine ⟨?_,?_,?_⟩
    · change 0<n; omega
    · change (if n≤2 then 0 else p)<2
      split_ifs <;> omega
    · change n≤2 → (if n≤2 then 0 else p)=0
      intro h; simp [h]

theorem canonical_size (n p:ℕ) : sizeSum (canonical n p)=n := by
  unfold canonical
  split <;> simp_all [sizeSum]

theorem canonical_decode {n p:ℕ} (hp:p<2) : decode (canonical n p)=piece n p := by
  unfold canonical
  split
  · subst n; rfl
  · simp only [decode,List.map_nil,List.append_nil]
    split_ifs with h
    · exact (piece_small_phase h hp).symm
    · rfl

/-- No nontrivial initial segment is a direct sum cut. -/
theorem piece_cross {n p k:ℕ} (hp:p<2) (hk:0<k) (hkn:k<n) :
    ∃ i, i<k ∧ k≤(piece n p)[i]! := by
  let i := if (k-1)%2=p ∨ k=1 then k-1 else k-2
  have hi:i<k := by dsimp [i]; split_ifs <;> omega
  refine ⟨i,hi,?_⟩
  rw [piece_at (by omega : i<n)]
  dsimp [i]
  unfold key
  split_ifs <;> omega

theorem piece_phase0 {n:ℕ} (hn:3≤n) : (piece n 0)[0]! = 2 := by
  rw [piece_at (by omega : 0<n)]
  unfold key
  split_ifs <;> omega

theorem piece_phase1 {n:ℕ} (hn:3≤n) : (piece n 1)[0]! = 1 := by
  rw [piece_at (by omega : 0<n)]
  unfold key
  split_ifs <;> norm_num at *
  omega

theorem piece_eq_phase {a b:Block} (ha:a.Valid) (hb:b.Valid)
    (hs:a.size=b.size) (he:piece a.size a.phase=piece b.size b.phase) :
    a=b := by
  have hp:a.phase=b.phase := by
    by_cases h:a.size≤2
    · rw [ha.2.2 h,hb.2.2 (by omega)]
    · have hpa:a.phase=0∨a.phase=1 := by have:=ha.2.1; omega
      have hpb:b.phase=0∨b.phase=1 := by have:=hb.2.1; omega
      rcases hpa with hpa|hpa <;> rcases hpb with hpb|hpb
      · omega
      · rw [hpa,hpb] at he
        have hh:=congrArg (fun q:Perm=>q[0]!) he
        rw [piece_phase0 (by omega),piece_phase1 (by omega)] at hh
        omega
      · rw [hpa,hpb] at he
        have hh:=congrArg (fun q:Perm=>q[0]!) he
        rw [piece_phase1 (by omega),piece_phase0 (by omega)] at hh
        omega
      · omega
  cases a; cases b; simp_all

#print axioms canonical_decode
#print axioms piece_cross
#print axioms piece_eq_phase
end Oscillation
