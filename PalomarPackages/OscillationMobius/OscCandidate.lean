module
public import OscZeta
@[expose] public section
namespace Oscillation
open scoped BigOperators

noncomputable def atomValue (b:Block) : ℤ := by
  -- noncomputability inherited from the genuine principal Möbius function
  exact mu (decode [b])

-- use a transparent noncomputable declaration for atom values

theorem match_word {u v:List Block} (hu:∀ a∈u,a.Valid) (hv:∀ b∈v,b.Valid) :
    matchInd (decode u) v=ind (u=v) :=
  ind_congr ⟨decode_injective hu hv,fun h=>congrArg decode h⟩

theorem family_length (b:Block) (r:ℕ) (l t:Bool) :
    (family b r l t).length = r+l.toNat+t.toNat := by
  have he : ∀ f:Bool,(endpoints f).length=f.toNat := by intro f; cases f <;> rfl
  simp [family,he]
  omega

theorem family_single_iff (h b:Block) (r:ℕ) (l t:Bool) :
    ([h]:List Block)=family b (r+1) l t ↔ b=h ∧ r=0 ∧ l=false ∧ t=false := by
  constructor
  · intro he
    have hh:=congrArg List.length he
    rw [family_length] at hh
    simp at hh
    have hr:r=0:=by omega
    have hln:l.toNat=0:=by omega
    have htn:t.toNat=0:=by omega
    have hl:l=false:=by cases l <;> simp at hln ⊢
    have ht:t=false:=by cases t <;> simp at htn ⊢
    subst r; subst l; subst t
    change [h]=[b] at he
    simpa [eq_comm] using he
  · rintro ⟨rfl,rfl,rfl,rfl⟩
    rfl

theorem candidate_empty (B:Finset Block) (R:ℕ) (hB:∀ b∈B,b.Valid) :
    candidate B R atomValue (decode []) = mu (decode []) := by
  have hs:∀ b∈[singleton],b.Valid:=by simp [singleton_valid]
  have hss:∀ b∈[singleton,singleton],b.Valid:=by simp [singleton_valid]
  have hn {b:Block} {r:ℕ} {l t:Bool} : ([]:List Block)≠family b (r+1) l t := by
    intro he
    have h:=congrArg List.length he
    rw [family_length] at h
    simp at h
    omega
  have hf (b:Block) (hb:b∈B) (r:ℕ) (l t:Bool) :
      matchInd (decode []) (family b (r+1) l t)=0 := by
    rw [match_word (by simp) (family_valid (hB b hb) _ _ _)]
    exact ind_false hn
  have hz : ∑ b∈B, ∑ r∈Finset.range R, atomValue b *
      (matchInd (decode []) (family b (r+1) false false) -
       matchInd (decode []) (family b (r+1) true false) -
       matchInd (decode []) (family b (r+1) false true) +
       matchInd (decode []) (family b (r+1) true true)) =0 := by
    apply Finset.sum_eq_zero
    intro b hb
    apply Finset.sum_eq_zero
    intro r _
    simp [hf b hb]
  rw [candidate,match_word (by simp) hs,match_word (by simp) hss,hz]
  have h1:ind (([]:List Block)=[singleton])=0:=ind_false (by simp)
  have h2:ind (([]:List Block)=[singleton,singleton])=0:=ind_false (by simp)
  rw [h1,h2]
  have hmu:=mu_sum ([]:Perm)
  simp [downset,downAux,base] at hmu
  simpa [decode] using hmu.symm

theorem single_mu (h:Block) (hh:h.Valid) (hsize:h.size=1) :
    mu (decode [h])=1 := by
  have he:h=singleton := by
    have hp:=hh.2.2 (by omega)
    cases h
    simp_all [singleton]
  subst h
  have hmu:=mu_sum ([0]:Perm)
  have hd : downset ([0]:Perm) = {[],[0]} := by decide
  rw [hd] at hmu
  have hem:=mu_sum ([]:Perm)
  simp [downset,downAux,base] at hem
  norm_num [base,hem] at hmu
  exact hmu

theorem candidate_single (B:Finset Block) (R:ℕ) (hB:∀ b∈B,b.Valid ∧ 2≤b.size)
    (hCover:∀ b, b.Valid → 2≤b.size → b.size≤R → b∈B)
    (h:Block) (hh:h.Valid) (hR:h.size≤R) :
    candidate B R atomValue (decode [h]) = mu (decode [h]) := by
  classical
  have hv:∀ b∈[h],b.Valid:=by simp [hh]
  have hs:∀ b∈[singleton],b.Valid:=by simp [singleton_valid]
  have hss:∀ b∈[singleton,singleton],b.Valid:=by simp [singleton_valid]
  have hmatch (b:Block) (hb:b∈B) (r:ℕ) (l t:Bool) :
      matchInd (decode [h]) (family b (r+1) l t)=ind (b=h ∧ r=0 ∧ l=false ∧ t=false) := by
    rw [match_word hv (family_valid (hB b hb).1 _ _ _)]
    exact ind_congr (family_single_iff h b r l t)
  have hinner (b:Block) (hb:b∈B) :
      (∑ r∈Finset.range R, atomValue b *
      (matchInd (decode [h]) (family b (r+1) false false) -
       matchInd (decode [h]) (family b (r+1) true false) -
       matchInd (decode [h]) (family b (r+1) false true) +
       matchInd (decode [h]) (family b (r+1) true true))) =
      if b=h then atomValue b else 0 := by
    have hRpos:0<R:=by have:=hh.1; omega
    rw [Finset.sum_eq_single (0:ℕ)]
    · simp only [hmatch b hb]
      by_cases he:b=h
      · simp [he,ind]
      · simp [he,ind]
    · intro r hr hne
      simp [hmatch b hb,ind,hne]
    · intro hn
      exact (hn (Finset.mem_range.mpr hRpos)).elim
  have hs2 : ind (([h]:List Block)=[singleton,singleton])=0:=ind_false (by simp)
  rw [candidate,match_word hv hs,match_word hv hss,hs2,sub_zero]
  rw [Finset.sum_congr rfl (fun b hb=>hinner b hb)]
  by_cases he:h.size=1
  · have hh1:h=singleton := by
      have hp:=hh.2.2 (by omega)
      cases h; simp_all [singleton]
    have hn:h∉B:=by intro hb; have :=(hB h hb).2; omega
    have hz : (∑ b∈B, if b=h then atomValue b else 0)=0 := by
      apply Finset.sum_eq_zero
      intro b hb
      have hn' : b≠h := fun hq=>hn (hq ▸ hb)
      exact ite_eq_right hn'
    rw [ind_true (by rw [hh1]),hz,add_zero,single_mu h hh he]
  · have hin:h∈B:=hCover h hh (by have:=hh.1; omega) hR
    have hneq : ([h]:List Block)≠[singleton] := by
      intro hh'
      have he':h=singleton:=by simpa using hh'
      exact he (by rw [he']; rfl)
    rw [ind_false hneq,zero_add,Finset.sum_eq_single h]
    · simp [atomValue]
    · intro b hb hne
      exact ite_eq_right hne
    · intro hn; exact (hn hin).elim

theorem candidate_actual_aux (B:Finset Block) (R:ℕ) (hB:∀ b∈B,b.Valid ∧ 2≤b.size)
    (hCover:∀ b,b.Valid→2≤b.size→b.size≤R→b∈B) (n:ℕ) :
    ∀ W, sizeSum W≤n → sizeSum W≤R → (∀ b∈W,b.Valid) →
      candidate B R atomValue (decode W)=mu (decode W) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro W hn hR hW
    cases W with
    | nil => exact candidate_empty B R (fun b hb=>(hB b hb).1)
    | cons h W =>
      cases W with
      | nil =>
        exact candidate_single B R hB hCover h (hW h (by simp)) (by simpa [sizeSum] using hR)
      | cons h' W =>
        let Z:=h::h'::W
        change sizeSum Z≤n at hn
        change sizeSum Z≤R at hR
        have hZ:∀ b∈Z,b.Valid:=hW
        have hsum:=decomposable_zeta B R atomValue Z (fun b hb=>(hB b hb).1) hZ (by simp [Z]) hR
        have hmu:=mu_sum (decode Z)
        have hbase:base (decode Z)=0:=by
          have h1:0<h.size :=(hZ h (by simp [Z])).1
          have h2:0<h'.size :=(hZ h' (by simp [Z])).1
          unfold base
          rw [decode_length]
          change (if h.size+(h'.size+sizeSum W)=1 then 1 else 0)=0
          exact ite_eq_right (by omega)
        rw [hbase] at hmu
        have ht : ∑ q∈(downset (decode Z)).erase (decode Z),candidate B R atomValue q =
            ∑ q∈(downset (decode Z)).erase (decode Z),mu q := by
          apply Finset.sum_congr rfl
          intro q hq
          obtain ⟨w,hw,hwe⟩:=occurs_decode_word hZ (mem_downset.mp (Finset.mem_erase.mp hq).2)
          have hs:=mem_downset_erase_length hq
          rw [←hwe,decode_length,decode_length] at hs
          have hwl:=wordOccurs_valid hZ hw
          rw [←hwe]
          exact ih (sizeSum w) (by omega) w le_rfl (by omega) hwl
        have hmem:decode Z∈downset (decode Z):=mem_downset.mpr .refl
        rw [←Finset.sum_erase_add _ _ hmem,ht] at hsum
        rw [←Finset.sum_erase_add _ _ hmem] at hmu
        change candidate B R atomValue (decode Z)=mu (decode Z)
        omega

theorem candidate_actual (B:Finset Block) (R:ℕ) (hB:∀ b∈B,b.Valid ∧ 2≤b.size)
    (hCover:∀ b,b.Valid→2≤b.size→b.size≤R→b∈B) (W:List Block)
    (hR:sizeSum W≤R) (hW:∀ b∈W,b.Valid) :
    candidate B R atomValue (decode W)=mu (decode W) :=
  candidate_actual_aux B R hB hCover (sizeSum W) W le_rfl hR hW

#print axioms candidate_actual
end Oscillation
