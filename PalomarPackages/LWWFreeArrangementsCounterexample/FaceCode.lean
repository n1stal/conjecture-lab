module
public import FaceEnumeration
@[expose] public section
namespace LWWFree
open Finset

def encode (b:ℕ): (n:ℕ)→(Fin n→Fin b)→ℕ
  | 0,_ => 0
  | n+1,f => (f 0).val+b*encode b n (fun i=>f i.succ)

def decode (b:ℕ)(hb:0 < b): (n:ℕ)→ℕ→Fin n→Fin b
  | 0,_,i => Fin.elim0 i
  | n+1,m,i=>Fin.cases ⟨m%b,Nat.mod_lt _ hb⟩ (decode b hb n (m/b)) i

theorem decode_encode (b:ℕ)(hb:0 < b)(n:ℕ)(f:Fin n→Fin b):
    decode b hb n (encode b n f)=f := by
  induction n with
  | zero => funext i; exact Fin.elim0 i
  | succ n ih =>
    funext i
    induction i using Fin.cases with
    | zero =>
      apply Fin.ext
      change ((f 0).val+b*encode b n (fun i=>f i.succ)) % b = (f 0).val
      rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (f 0).isLt]
    | succ i =>
      change decode b hb n (((f 0).val+b*encode b n (fun i=>f i.succ))/b) i=f i.succ
      rw [Nat.add_mul_div_left _ _ hb,Nat.div_eq_of_lt (f 0).isLt,zero_add,ih]

theorem encode_injective (b:ℕ)(hb:0 < b)(n:ℕ):Function.Injective (encode b n) := by
  intro f g h
  have h' := congrArg (decode b hb n) h
  rw [decode_encode,decode_encode] at h'
  exact h'

theorem encode_bound (b:ℕ)(_hb:0 < b)(n:ℕ)(f:Fin n→Fin b):encode b n f < b^n := by
  induction n with
  | zero => simp [encode]
  | succ n ih =>
    have h := ih (fun i=>f i.succ)
    have hmul:=Nat.mul_le_mul_left b (Nat.succ_le_iff.mpr h)
    rw [Nat.mul_succ] at hmul
    have hf: (f 0).val < b:=(f 0).isLt
    rw [encode,pow_succ,mul_comm (b^n) b]
    omega

def profileCodeSet (chain:Bool):Finset ℕ :=
  (range (5^5)).image (fun m=>encode 3 7 (labelProfile chain (decode 5 (by decide) 5 m)))

theorem code_set_eq (chain:Bool) :
    profileCodeSet chain = (profileSet chain).image (encode 3 7) := by
  classical
  ext m
  constructor
  · intro hm
    obtain ⟨n,hn,rfl⟩:=mem_image.mp hm
    exact mem_image.mpr ⟨labelProfile chain (decode 5 (by decide) 5 n),mem_image.mpr ⟨_,mem_univ _,rfl⟩,rfl⟩
  · intro hm
    obtain ⟨f,hf,rfl⟩:=mem_image.mp hm
    obtain ⟨a,_,rfl⟩:=mem_image.mp hf
    refine mem_image.mpr ⟨encode 5 5 a,mem_range.mpr (encode_bound 5 (by decide) 5 a),?_⟩
    rw [decode_encode]

theorem code_card_eq (chain:Bool):(profileCodeSet chain).card=(profileSet chain).card := by
  rw [code_set_eq,card_image_of_injective _ (encode_injective 3 (by decide) 7)]

end LWWFree
