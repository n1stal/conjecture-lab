module
public import FMPOrdered
@[expose] public section
namespace FMPExterior
variable {R:Type*} [Ring R]

theorem prod_member_zero_left (xs:List R) (h:Anti xs) {x:R} (hx:x∈xs) : x*xs.prod=0 := by
  induction xs with
  | nil => simp at hx
  | cons y ys ih =>
    rcases List.mem_cons.mp hx with rfl|hx
    · rw [List.prod_cons,←mul_assoc,h.1 x (by simp),zero_mul]
    · have ha:=h.2 x (by simp [hx]) y (by simp)
      rw [List.prod_cons,←mul_assoc,ha,neg_mul,mul_assoc,ih (anti_tail h) hx,mul_zero,neg_zero]

theorem prod_move_right (xs:List R) (x:R) (h:∀ y∈xs,y*x=-(x*y)) :
    xs.prod*x=(-1:R)^xs.length*(x*xs.prod) := by
  induction xs with
  | nil => simp
  | cons y ys ih =>
    have he:=h y (by simp)
    have ht:=ih (fun z hz=>h z (by simp [hz]))
    rw [List.prod_cons,mul_assoc,ht,List.length_cons,pow_succ]
    have hc : Commute y ((-1:R)^ys.length) := (Commute.neg_right (Commute.one_right y)).pow_right _
    rw [←mul_assoc,hc.eq,mul_assoc,←mul_assoc y,he]
    noncomm_ring

theorem prod_member_zero_right (xs:List R) (h:Anti xs) {x:R} (hx:x∈xs) : xs.prod*x=0 := by
  rw [prod_move_right xs x (fun y hy=>h.2 y hy x hx),prod_member_zero_left xs h hx,mul_zero]

theorem orderedCoeff_full (xs:List R) : orderedCoeff xs xs.length=xs.prod := by
  induction xs with
  | nil => rw [List.length_nil,orderedCoeff_zero,List.prod_nil]
  | cons x xs ih =>
    rw [List.length_cons,orderedCoeff_cons_succ,orderedCoeff_over_length _ _ (by omega),ih,zero_add,List.prod_cons]

theorem insert_minor_coeff [Inhabited R] (xs:List R) (h:Anti xs) (j:Fin xs.length) :
    xs[j.val]!*orderedCoeff xs (xs.length-1)=(-1:R)^j.val*xs.prod := by
  induction xs with
  | nil => exact Fin.elim0 j
  | cons x xs ih =>
    have ht:=anti_tail h
    have hlen: j.val<xs.length+1:=j.isLt
    cases hj:j.val with
    | zero =>
      have hx : x*x=0 := h.1 x (by simp)
      simp only [List.length_cons,Nat.add_sub_cancel,pow_zero,one_mul,List.getElem!_cons_zero,List.prod_cons]
      cases hm:xs.length with
      | zero =>
        have he:xs=[]:=List.length_eq_zero_iff.mp hm
        subst xs; simp [orderedCoeff_zero]
      | succ m =>
        rw [orderedCoeff_cons_succ]
        have hf:=orderedCoeff_full xs
        rw [hm] at hf
        rw [hf,mul_add,←mul_assoc,hx,zero_mul,add_zero]
    | succ k =>
      have hk:k<xs.length:=by omega
      let jt:Fin xs.length:=⟨k,hk⟩
      have hmember:xs[k]!∈xs:=by rw [getElem!_pos xs k hk]; exact List.getElem_mem _
      have hx:=h.2 xs[k]! (List.mem_cons_of_mem x hmember) x (by simp)
      have hzero:=prod_member_zero_left xs ht hmember
      have hrec:=ih ht jt
      simp only [List.length_cons,Nat.add_sub_cancel,List.getElem!_cons_succ,List.prod_cons,pow_succ]
      cases hm:xs.length with
      | zero => omega
      | succ m =>
        have hf:=orderedCoeff_full xs
        rw [hm] at hf
        rw [orderedCoeff_cons_succ,hf,mul_add,hzero,zero_add,←mul_assoc,hx,neg_mul,mul_assoc]
        change xs[k]!*orderedCoeff xs (xs.length-1)=(-1:R)^k*xs.prod at hrec
        rw [hm] at hrec
        simp only [Nat.add_sub_cancel] at hrec
        rw [hrec]
        have hc : Commute x ((-1:R)^k) := (Commute.neg_right (Commute.one_right x)).pow_right _
        rw [←mul_assoc,hc.eq,mul_assoc]
        noncomm_ring

#print axioms insert_minor_coeff
#print axioms prod_move_right
end FMPExterior
