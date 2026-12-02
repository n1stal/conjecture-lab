module
public import PairWitness
public import Mathlib.Data.ZMod.Basic

@[expose] public section
namespace Wagner

def tripleFlip (t:SignTriple):SignTriple := (t.1,t.2.2,t.2.1)

def endpoints (L:List SignTriple):List CyclePair :=
  L.flatMap fun t=>[(t.1,t.2.1),(t.1,t.2.2)]

def keyValue (c:Finset (Fin 12)→Finset (Fin 12)→ℤ)(p:CyclePair):ℤ :=
  c (maskSet p.1) (maskSet p.2)

def correction (c:Finset (Fin 12)→Finset (Fin 12)→ℤ)(p:CyclePair):ZMod 8 :=
  if keyValue c p=1 then 0 else 4

theorem corr_cancel (c:Finset (Fin 12)→Finset (Fin 12)→ℤ)(p:CyclePair) :
    correction c p+correction c p=0 := by
  unfold correction
  split
  · rfl
  · decide

theorem sign_mod8 (x y:ℤ)(hx:x=1∨x= -1)(hy:y=1∨y= -1) :
    (2:ZMod 8)*(x:ZMod 8)*(y:ZMod 8)=
      2-(if x=1 then 0 else 4)-(if y=1 then 0 else 4) := by
  rcases hx with rfl|rfl <;> rcases hy with rfl|rfl <;> decide

theorem flip_eval (c:Finset (Fin 12)→Finset (Fin 12)→ℤ)(t:SignTriple) :
    tripleEval c (tripleFlip t)=tripleEval c t := by
  unfold tripleEval tripleFlip
  exact mul_comm _ _

theorem correction_double_sum (c:Finset (Fin 12)→Finset (Fin 12)→ℤ)(L:List CyclePair) :
    (((L.flatMap fun x=>[x,x]).map (correction c)).sum)=0 := by
  induction L with
  | nil => rfl
  | cons p ps ih =>
    simp [List.flatMap_cons,ih,corr_cancel]

theorem triple_sum_cast (c:Finset (Fin 12)→Finset (Fin 12)→ℤ)(L:List SignTriple) :
    (((L.map (tripleEval c)).sum:ℤ):ZMod 8)=
      (L.map fun t=>(tripleEval c t:ZMod 8)).sum := by
  induction L with
  | nil => rfl
  | cons t ts ih =>
    simp [Int.cast_add,ih]

theorem half_sign_sum (c:Finset (Fin 12)→Finset (Fin 12)→ℤ)
    (hc:∀ S C,c S C=1∨c S C= -1)(L:List SignTriple) :
    2*(L.map (fun t=>(tripleEval c t:ZMod 8))).sum =
    2*(L.length:ZMod 8)-((endpoints L).map (correction c)).sum := by
  induction L with
  | nil => rfl
  | cons t ts ih =>
    have h := sign_mod8 (keyValue c (t.1,t.2.1)) (keyValue c (t.1,t.2.2))
      (hc _ _) (hc _ _)
    simp only [List.map_cons,List.sum_cons,mul_add,ih,List.length_cons,Nat.cast_add,Nat.cast_one,
      endpoints,List.flatMap_cons,List.map_append,List.sum_append] at *
    change (2:ZMod 8)*(Int.cast (tripleEval c t))+_ = _
    have he : (2:ZMod 8)*(tripleEval c t:ZMod 8)=2-correction c (t.1,t.2.1)-correction c (t.1,t.2.2) := by
      simpa only [tripleEval,Int.cast_mul,←mul_assoc,correction,keyValue] using h
    rw [he]
    simp only [List.map_nil,List.sum_nil,mul_one,add_zero]
    abel

theorem parity_aggregate (c:Finset (Fin 12)→Finset (Fin 12)→ℤ)
    (hc:∀ S C,c S C=1∨c S C= -1)(L H:List SignTriple)(P:List CyclePair)
    (hpair:L.Perm (H++H.map tripleFlip))
    (hends:(endpoints H).Perm (P.flatMap fun x=>[x,x])) :
    (((L.map (tripleEval c)).sum:ℤ):ZMod 8)=2*(H.length:ZMod 8) := by
  rw [triple_sum_cast]
  rw [(hpair.map (fun t=>(tripleEval c t:ZMod 8))).sum_eq,List.map_append,List.sum_append,List.map_map]
  have hflip : (fun t=>(tripleEval c (tripleFlip t):ZMod 8))=fun t=>(tripleEval c t:ZMod 8) := by
    funext t; rw [flip_eval]
  rw [show ((fun t=>(tripleEval c t:ZMod 8)) ∘ tripleFlip) =
      (fun t=>(tripleEval c (tripleFlip t):ZMod 8)) by rfl,hflip,←two_mul,
      half_sign_sum c hc, (hends.map (correction c)).sum_eq,correction_double_sum,sub_zero]

#print axioms parity_aggregate
end Wagner
