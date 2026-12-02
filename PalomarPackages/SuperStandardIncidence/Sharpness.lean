module
public import SourceFidelity
@[expose] public section
namespace SuperStandardIncidence

theorem game_tail_exists {n} (k t x : ℕ) (a : Word (n+1))
    (h : GameWin (n+1) (Board k t x) a) :
    ∃ b : Bool, GameWin n (Board k (t+1) (x+bit b)) (Fin.tail a) := by
  have aux (b : Bool) (hh : GameWin n (fun w => Board k t x (Fin.cons b w)) (Fin.tail a)) :
      GameWin n (Board k (t+1) (x+bit b)) (Fin.tail a) :=
    game_mono _ (fun w hw => (board_cons k t x b w).mp hw |>.2) hh
  simp only [GameWin] at h
  split at h
  · exact ⟨false,aux false h.1⟩
  · rcases h with h|h
    · exact ⟨false,aux false h⟩
    · exact ⟨true,aux true h⟩

theorem goodMask_at_zero_of_safe {n} (k t x : ℕ) (a : Word n) (hs : Safe k t x a) :
    let aw := weight a-prefixCount a 0
    let y := k-(n-0-aw)
    y+aw ≤ k ∧ ∀r ≤ n-0,2*(y+(prefixCount a (0+r)-prefixCount a 0)) ≤ t+0+r := by
  simp only [prefix_zero,Nat.sub_zero,Nat.zero_add]
  have hy : k-(n-weight a) ≤ x := by have hh:=hs.2.1; omega
  refine ⟨by have hh:=hs.1; omega,?_⟩
  intro r hr
  have hh:=hs.2.2 r hr
  omega

theorem game_goodMask {n} (k t x : ℕ) (a : Word n)
    (h : GameWin n (Board k t x) a) : GoodMask k t a := by
  induction n generalizing t x with
  | zero =>
    intro u hu
    have he:u=0:=by omega
    subst u
    exact goodMask_at_zero_of_safe k t x a (game_safe k t x a h)
  | succ n ih =>
    intro u hu
    cases u with
    | zero => exact goodMask_at_zero_of_safe k t x a (game_safe k t x a h)
    | succ u =>
      obtain ⟨b,hb⟩:=game_tail_exists k t x a h
      have hh:=(ih (t+1) (x+bit b) _ hb) u (by omega)
      dsimp only at hh ⊢
      rw [weight_head_tail,prefix_head_tail]
      have he : bit (a 0)+weight (Fin.tail a)-(bit (a 0)+prefixCount (Fin.tail a) u) =
          weight (Fin.tail a)-prefixCount (Fin.tail a) u := by omega
      have hn:n+1-(u+1)=n-u:=by omega
      rw [he,hn]
      refine ⟨hh.1,?_⟩
      intro r hr
      have hrs:u+1+r=(u+r)+1:=by omega
      rw [hrs,prefix_head_tail]
      have he' := hh.2 r hr
      omega

theorem game_board_iff {n} (k t x : ℕ) (a : Word n) :
    GameWin n (Board k t x) a ↔ Safe k t x a ∧ GoodMask k t a :=
  ⟨fun h=>⟨game_safe k t x a h,game_goodMask k t x a h⟩,
    fun h=>game_from_safe k t x a h.1 h.2⟩

theorem game_implies_row {n k : ℕ} (a : Word n) :
    GameWin n (StdFamily n k) a → RowFamily n k a := by
  have hb : ∀w : Word n, StdFamily n k w ↔ Board k 0 0 w := by
    intro w
    simp [StdFamily,Board,Standard]
  rw [game_congr a hb]
  intro h
  have hs:=game_safe k 0 0 a h
  exact ⟨by simpa using hs.1,by simpa [Standard] using hs.2.2,
    game_suffix k 0 0 a h⟩

def intervalWord (n lo hi : ℕ) : Word n :=
  fun i=>decide (lo ≤ i.val ∧ i.val<hi)

theorem prefix_interval (n lo hi : ℕ) (hlo:lo ≤ hi) (_hhi:hi ≤ n) (r : ℕ) (hr:r ≤ n) :
    prefixCount (intervalWord n lo hi) r=min hi r-lo := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [prefix_succ_at _ r (by omega),ih (by omega)]
    unfold intervalWord
    by_cases h : lo ≤ r ∧ r<hi
    · rw [show decide (lo ≤ (⟨r,by omega⟩:Fin n).val ∧ (⟨r,by omega⟩:Fin n).val<hi)=true from decide_eq_true h,bit_true]
      omega
    · have hf : decide (lo ≤ (⟨r,by omega⟩:Fin n).val ∧ (⟨r,by omega⟩:Fin n).val<hi)=false :=
        decide_eq_false h
      rw [hf,bit_false]
      omega

/-- The stated threshold is sharp for the claimed row family. -/
theorem superstandard_extra_row {n k : ℕ} (hn : 2*k ≤ n) (hsmall : n+1<3*k) :
    ∃ a:Word n, RowFamily n k a ∧ ¬GameWin n (StdFamily n k) a := by
  let s:=n-2*k+1
  let lo:=2*k-s-1
  let hi:=2*k-1
  have hs : 1 ≤ s ∧ s<k := by dsimp [s]; omega
  have hlo : lo ≤ hi := by dsimp [lo,hi]; omega
  have hhi : hi ≤ n := by dsimp [hi]; omega
  have hlen : hi-lo=s := by dsimp [lo,hi]; omega
  have hrest : n-lo=2*s := by dsimp [lo,s]; omega
  let a:=intervalWord n lo hi
  have hpre (r:ℕ)(hr:r ≤ n) : prefixCount a r=min hi r-lo := prefix_interval n lo hi hlo hhi r hr
  have hw : weight a=s := by
    unfold weight
    rw [hpre n (le_refl _),min_eq_left hhi,hlen]
  refine ⟨a,⟨by omega,?_ ,?_⟩,?_⟩
  · intro r hr
    rw [hpre r hr]
    dsimp [lo,hi] at *
    omega
  · intro r hr
    rw [hpre r hr,hw]
    dsimp [lo,hi] at *
    omega
  · intro h
    have hb : ∀w : Word n, StdFamily n k w ↔ Board k 0 0 w := by
      intro w
      simp [StdFamily,Board,Standard]
    have hg := game_goodMask k 0 0 a ((game_congr a hb).mp h)
    have hh := hg lo (by omega)
    dsimp only at hh
    have he : lo+s=hi := by omega
    have hlop := hpre lo (by omega)
    rw [min_eq_right hlo,Nat.sub_self] at hlop
    have hhip := hpre (lo+s) (by omega)
    rw [he,min_self,hlen] at hhip
    rw [hw,hlop,Nat.sub_zero,hrest] at hh
    have he' := hh.2 s (by omega)
    rw [he,hhip,Nat.sub_zero] at he'
    dsimp [hi] at *
    omega

#print axioms game_board_iff
#print axioms superstandard_extra_row

end SuperStandardIncidence
