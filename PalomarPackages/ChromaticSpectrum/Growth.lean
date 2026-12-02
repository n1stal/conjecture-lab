module
public import Scale
public import Mathlib.Data.Nat.Find
@[expose] public section
namespace ChromaticSpectrum

theorem scale_interval (S n : ℕ) (hn : 3*16^S≤n) :
    ∃s:ℕ,S≤s ∧ 3*16^s≤n ∧ n<48*16^s := by
  have hEx : ∃t:ℕ,n<3*16^t := by
    refine ⟨n+1,?_⟩
    have h := (le_pow2 (n+1)).trans (Nat.pow_le_pow_left (by decide : 2≤16) (n+1))
    omega
  let t := Nat.find hEx
  have ht : n<3*16^t := Nat.find_spec hEx
  have hSt : S<t := by
    by_contra h
    have hle : t≤S := by omega
    have hp := Nat.pow_le_pow_right (by decide : 1≤16) hle
    omega
  let s := t-1
  have hst : s<t := by dsimp [s]; omega
  have hleft : 3*16^s≤n := Nat.le_of_not_gt (Nat.find_min hEx hst)
  have hts : t=s+1 := by dsimp [s]; omega
  rw [hts,pow_succ] at ht
  refine ⟨s,by dsimp [s]; omega,hleft,?_⟩
  nlinarith only [ht]

theorem power_scale (s : ℕ) : (4^s)^2=16^s := by
  rw [←pow_mul,mul_comm,pow_mul]
  rfl

theorem large_scale_image (S n d : ℕ) (hd:1≤d) (hS:8≤S) (hSd:d+5≤S)
    (hn:3*16^S≤n) :
    ∃s:ℕ,S≤s ∧ 3*16^s≤n ∧ n<48*16^s ∧ (2^s)^(16^s)≤spectrumCard n d := by
  obtain ⟨s,hs,hs1,hs2⟩ := scale_interval S n hn
  let w := n-3*16^s
  have hnum : 3*16^s+w=n := Nat.add_sub_of_le hs1
  have h := scale_spectrum s d w hd (by omega) (by omega)
  rw [power_scale,hnum] at h
  exact ⟨s,hs,hs1,hs2,h⟩

theorem quantitative_from_scale (n s C : ℕ) (hs : 8≤s) (hn : 3*16^s≤n)
    (hupper : n<48*16^s) (hC : (2^s)^(16^s)≤C) :
    n^n ≤ C^240 := by
  let k := 16^s
  have hnk : n≤48*k := by dsimp [k]; omega
  have hnpos : 1≤n := by
    have hp : 0<(16:ℕ)^s := by positivity
    omega
  have h48 : 48≤2^s := by
    exact (by decide : 48≤2^8).trans (Nat.pow_le_pow_right (by decide : 1≤2) hs)
  have hpow : n≤(2^s)^5 := by
    calc
      n≤48*k := hnk
      _≤2^s*k := Nat.mul_le_mul_right _ h48
      _=(2^s)^5 := by
        dsimp [k]
        rw [show (16:ℕ)=2^4 by rfl,←pow_mul,←pow_add,←pow_mul]
        congr 1
        omega
  have hCk : n^k≤C^5 := by
    calc
      _≤((2^s)^5)^k := Nat.pow_le_pow_left hpow _
      _=((2^s)^k)^5 := by simp only [←pow_mul]; congr 1; ring
      _≤C^5 := Nat.pow_le_pow_left hC _
  calc
    n^n≤n^(48*k) := Nat.pow_le_pow_right hnpos hnk
    _=(n^k)^48 := by rw [←pow_mul,mul_comm 48 k]
    _≤(C^5)^48 := Nat.pow_le_pow_left hCk _
    _=C^240 := by rw [←pow_mul]

theorem negative_integer_quantitative (d : ℕ) (hd : 1≤d) :
    ∃N:ℕ, ∀n:ℕ,N≤n → n^n≤(spectrumCard n d)^240 := by
  let S := max 8 (d+5)
  refine ⟨3*16^S,?_⟩
  intro n hn
  obtain ⟨s,hs,hs1,hs2,hC⟩ := large_scale_image S n d hd (by dsimp [S]; omega) (by dsimp [S]; omega) hn
  exact quantitative_from_scale n s _ (by dsimp [S] at hs; omega) hs1 hs2 hC

theorem negative_integer_superexponential (d : ℕ) (hd : 1≤d) (A : ℕ) :
    ∃N:ℕ, ∀n:ℕ,N≤n → A^n≤spectrumCard n d := by
  let S := max (max 8 (d+5)) (A^48)
  refine ⟨3*16^S,?_⟩
  intro n hn
  obtain ⟨s,hs,hs1,hs2,hC⟩ := large_scale_image S n d hd (by dsimp [S]; omega) (by dsimp [S]; omega) hn
  have hA : A^48≤2^s := (show A^48≤s by dsimp [S] at hs; omega).trans (le_pow2 s)
  by_cases h0 : A=0
  · subst A
    have hp : 0<n := by
      have hh : 0<(16:ℕ)^s := by positivity
      omega
    simp [zero_pow hp.ne']
  · calc
      A^n≤A^(48*16^s) := Nat.pow_le_pow_right (by omega) (by omega)
      _=(A^48)^(16^s) := by rw [←pow_mul]
      _≤(2^s)^(16^s) := Nat.pow_le_pow_left hA _
      _≤spectrumCard n d := hC

end ChromaticSpectrum
