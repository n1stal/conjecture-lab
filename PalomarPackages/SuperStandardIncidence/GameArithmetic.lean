module
public import GameStrategy
@[expose] public section
namespace SuperStandardIncidence

theorem goodMask_of_superstandard {n k : ℕ} (a : Word n)
    (hn : 3*k ≤ n+1) (h : RowFamily n k a) : GoodMask k 0 a := by
  obtain ⟨hsk,hpre,hsuf⟩:=h
  intro u hu
  dsimp only
  have hsu:=hsuf u hu
  have hau:=prefix_weight a hu
  have hwt : weight a-prefixCount a u≤k := by omega
  refine ⟨by omega,?_⟩
  intro r hr
  have hur : u+r≤n := by omega
  have hpr:=hpre (u+r) hur
  have har := prefix_weight a hur
  have ham:=prefix_mono a (by omega : u≤u+r)
  have hdiff:=prefix_diff_le a (by omega : u≤u+r) hur
  have hb : prefixCount a (u+r)-prefixCount a u≤r := by omega
  let A := weight a-prefixCount a u
  let B := prefixCount a (u+r)-prefixCount a u
  change 2*(k-(n-u-A)+B)≤0+u+r
  have hA : A≤k := hwt
  have hN : 2*A≤n-u := hsu
  have hB : B≤r := hb
  have hBA : B≤A := by dsimp [A,B]; omega
  have hBp : 2*B≤u+r := by dsimp [B]; omega
  by_cases hx : k≤n-u-A
  · omega
  · by_cases hlarge : 2*k≤u+r
    · omega
    · by_cases hsmall : u+r+2≤2*k
      · omega
      · have hborder : u+r+1=2*k := by omega
        by_contra! hc
        have hmax : A=k ∧ B=r ∧ n+1=3*k := by omega
        obtain ⟨h1,h2,h3⟩:=hmax
        have hrk : 2*r≤u+r := by omega
        omega

theorem initial_safe_of_superstandard {n k : ℕ} (a : Word n)
    (hn : 3*k≤n+1) (h : RowFamily n k a) : Safe k 0 0 a := by
  obtain ⟨hsk,hpre,hsuf⟩:=h
  simp only [Safe,Nat.zero_add]
  refine ⟨hsk,?_ ,hpre⟩
  have hh := hsuf 0 (Nat.zero_le _)
  simp only [prefix_zero,Nat.sub_zero] at hh
  omega

theorem game_standard_iff {n k : ℕ} (hn : 3*k≤n+1) (a : Word n) :
    GameWin n (StdFamily n k) a ↔ RowFamily n k a := by
  have hboard : ∀w : Word n, StdFamily n k w ↔ Board k 0 0 w := by
    intro w
    simp [StdFamily,Board,Standard]
  rw [game_congr a hboard]
  constructor
  · intro h
    have hs:=game_safe k 0 0 a h
    have hsu:=game_suffix k 0 0 a h
    refine ⟨by simpa using hs.1,?_,hsu⟩
    simpa [Standard] using hs.2.2
  · intro h
    exact game_from_safe k 0 0 a (initial_safe_of_superstandard a hn h)
      (goodMask_of_superstandard a hn h)

#print axioms game_standard_iff
end SuperStandardIncidence
