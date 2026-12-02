module
public import GenusAsymptotic
@[expose] public section
namespace GenusTutteStep

theorem reconGenus_log_bound (m b:ℕ)(hmb:m^2≤16*b):
    reconGenus m ≤ 4*(Nat.sqrt b+1)*(Nat.log2 (b+1)+5):=by
  let s:=Nat.sqrt b+1
  have hb:b<s^2:=(Nat.lt_succ_sqrt' b)
  have hm:m≤4*s:=by
    apply (Nat.pow_le_pow_iff_left (by decide : 2≠0)).mp
    calc
      m^2≤16*b:=hmb
      _≤16*s^2:=Nat.mul_le_mul_left _ hb.le
      _=(4*s)^2:=by ring
  have hs:s≤b+1:=by dsimp [s];have := Nat.sqrt_le_self b;omega
  have hm':m≤4*(b+1):=hm.trans (Nat.mul_le_mul_left 4 hs)
  let L:=Nat.log2 (b+1)
  have hp : m≤2^(L+3):=calc
    m≤4*(b+1):=hm'
    _≤4*2^(L+1):=Nat.mul_le_mul_left _ Nat.lt_log2_self.le
    _=2^(L+3):=by rw [show L+3=(L+1)+2 by omega,pow_add];norm_num;ring
  have hfac : m.factorial≤2^(m*(L+3)):=calc
    m.factorial≤m^m:=Nat.factorial_le_pow m
    _≤(2^(L+3))^m:=Nat.pow_le_pow_left hp _
    _=2^(m*(L+3)):=by rw [←pow_mul];congr 1;ring
  have hlog:Nat.log2 m.factorial≤m*(L+3):=(Nat.pow_le_pow_iff_right (by decide : 1<2)).mp
      ((Nat.log2_self_le (Nat.factorial_ne_zero m)).trans hfac)
  have hg : reconGenus m≤m*(L+4)+4:=by unfold reconGenus;nlinarith only [hlog]
  calc
    reconGenus m≤m*(L+4)+4:=hg
    _≤4*s*(L+4)+4:=Nat.add_le_add_right (Nat.mul_le_mul_right _ hm) _
    _≤4*s*(L+5):=by
      have hs1:1≤s:=by dsimp [s];omega
      nlinarith only [hs1]

#print axioms reconGenus_log_bound
end GenusTutteStep
