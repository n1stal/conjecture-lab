module
public import Base
public import Mathlib.Data.Nat.Find
@[expose] public section
namespace SunAdjacent
set_option linter.unusedSimpArgs false

structure Covers (n:ℕ)(b:Bounds):Prop where
  c : ∀ s:ℤ,b.cLo≤s→s≤b.cHi→Path n (n-1) n s
  a : ∀ s:ℤ,b.aLo≤s→s≤b.aHi→Path n 1 n s

theorem covers_base : Covers 9 base := ⟨baseC,baseA⟩

theorem covers_next {n:ℕ}{b:Bounds}(h:Good (n:ℤ) b)(hc:Covers n b):
    Covers (n+1) (next (n:ℤ) b) := by
  obtain ⟨o1,o2,o3,o4,o5,o6,o7,o8⟩:=h.overlaps
  have hn:2≤n := by exact_mod_cast (show (2:ℤ)≤n by linarith [h.n_ge])
  constructor
  · intro s hs hS
    simp only [next] at hs hS
    by_cases hh:s≤b.aHi+n+1
    · have ha:=hc.a (s-(n:ℤ)-1) (by omega) (by omega)
      have hpath:=ha.reverse.append
      convert hpath using 1
      · omega
      · push_cast; ring
    · have hpath:Path n (n-1) n (s-((n:ℤ)+1)*((n:ℤ)-1)) :=
        hc.c _ (by linarith) (by linarith)
      have hp:=hpath.reverse.append
      convert hp using 1
      · omega
      · push_cast [Nat.cast_sub (show 1≤n by omega)]; ring
  · intro s hs hS
    simp only [next] at hs hS
    by_cases hh:s≤b.cHi+((n:ℤ)+1)*n
    · let t:=s-((n:ℤ)+1)*n
      have ht:=hc.c t (by dsimp [t]; linarith) (by dsimp [t]; linarith)
      have hp:=(ht.low_low hn).append
      convert hp using 1
      dsimp [t]
      ring
    · have ha:=hc.a (s-((n:ℤ)+1)*n) (by linarith) (by linarith)
      have hp:=ha.append
      convert hp using 1
      ring

theorem all_bounds (n:ℕ)(hn:9≤n):∃ b:Bounds,Good (n:ℤ) b ∧ Covers n b := by
  have haux (k:ℕ):∃ b:Bounds,Good ((k+9:ℕ):ℤ) b∧Covers (k+9) b := by
    induction k with
    | zero=>exact ⟨base,good_base,covers_base⟩
    | succ k ih=>
      obtain ⟨b,hg,hc⟩:=ih
      refine ⟨next ((k+9:ℕ):ℤ) b,?_,?_⟩
      · convert hg.next using 1; push_cast; ring
      · convert covers_next hg hc using 1
  obtain ⟨b,hg,hc⟩:=haux (n-9)
  rw [Nat.sub_add_cancel hn] at hg hc
  exact ⟨b,hg,hc⟩

theorem every_between {n:ℕ}{b:Bounds}(h:Good (n:ℤ) b)(hc:Covers n b)
    (s:ℤ)(hs:b.cLo≤s)(hS:s≤b.cHi+shift n):
    ∃ l:List ℕ,l.Perm (List.range' 1 n)∧score l=s := by
  obtain ⟨o1,o2,o3,o4,o5,o6,o7,o8⟩:=h.overlaps
  have hn:2≤n:=by exact_mod_cast (show (2:ℤ)≤n by linarith [h.n_ge])
  by_cases hh:s≤b.cHi
  · obtain ⟨l,hp,_,_,he⟩:=hc.c s hs hh
    exact ⟨l,hp,he⟩
  · have ht:=hc.c (s-shift n) (by omega) (by omega)
    have hp:=ht.low_low hn
    obtain ⟨l,hl,_,_,he⟩:=hp
    refine ⟨l,hl,?_⟩
    rw [he]
    unfold shift
    ring

theorem pow_ge_index (m:ℕ):(m:ℤ)+1≤(2:ℤ)^m := by
  induction m with
  | zero=>norm_num
  | succ m ih=>
    rw [pow_succ]
    push_cast
    have hm:(0:ℤ)≤m:=by positivity
    linarith

theorem power_plus_one_between (c:ℤ)(hc:0<c):∃ m:ℕ,c≤(2:ℤ)^m+1 ∧ (2:ℤ)^m+1≤2*c := by
  have hx:∃ m:ℕ,c≤(2:ℤ)^m := by
    refine ⟨c.toNat,?_⟩
    have h:=pow_ge_index c.toNat
    rw [Int.toNat_of_nonneg (by omega : 0≤c)] at h
    omega
  let m:=Nat.find hx
  have hm:c≤(2:ℤ)^m:=Nat.find_spec hx
  refine ⟨m,by omega,?_⟩
  cases e:m with
  | zero=>norm_num; omega
  | succ k=>
    have hk:¬c≤(2:ℤ)^k := Nat.find_min hx (by change k<m; omega)
    rw [pow_succ]
    omega

theorem sun_conjecture_4_8_i (n:ℕ)(hn:1<n):
    ∃ l:List ℕ,l.Perm (List.range' 1 n) ∧ ∃ m:ℕ,score l=(2:ℤ)^m+1 := by
  by_cases h:n<9
  · exact small n hn h
  · obtain ⟨b,hG,hC⟩:=all_bounds n (by omega)
    obtain ⟨m,hm,hM⟩:=power_plus_one_between b.cLo hG.positive
    obtain ⟨l,hp,hs⟩:=every_between hG hC _ hm (hM.trans hG.power)
    exact ⟨l,hp,m,hs⟩

#print axioms sun_conjecture_4_8_i
#print axioms every_between
end SunAdjacent
