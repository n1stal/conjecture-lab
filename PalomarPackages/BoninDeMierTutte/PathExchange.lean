module
public import BoninModel
@[expose] public section
namespace BoninTutte
open Finset

theorem height_step {n:ℕ} (A:Finset (Fin n)) (i:Fin n) :
    height A (i.val+1)=height A i.val+(if i∈A then 1 else 0) := by
  unfold height
  by_cases h:i∈A
  · have he:A.filter (fun x=>x.val < i.val+1)=insert i (A.filter fun x=>x.val < i.val):=by
      ext x
      simp only [mem_filter,mem_insert]
      constructor
      · rintro ⟨hx,hxi⟩
        by_cases he:x=i
        · exact Or.inl he
        · exact Or.inr ⟨hx,by have hn:x.val≠i.val:=fun hh=>he (Fin.ext hh);omega⟩
      · rintro (rfl|⟨hx,hl⟩)
        · exact ⟨h,by omega⟩
        · exact ⟨hx,by omega⟩
    rw [he,card_insert_of_notMem (by simp),ite_eq_left h]
  · have he:A.filter (fun x=>x.val < i.val+1)=A.filter (fun x=>x.val < i.val):=by
      ext x; simp only [mem_filter]
      constructor
      · rintro ⟨hx,hxi⟩
        exact ⟨hx,by have hn:x.val≠i.val:=fun hh=>h ((Fin.ext hh) ▸ hx);omega⟩
      · exact fun ⟨hx,hh⟩=>⟨hx,by omega⟩
    rw [he,ite_eq_right h,add_zero]

theorem height_zero {n:ℕ} (A:Finset (Fin n)) : height A 0=0 := by simp [height]
theorem height_end {n:ℕ} (A:Finset (Fin n)) : height A n=A.card := by simp [height]

theorem height_swap {n:ℕ} (A:Finset (Fin n)) (e f:Fin n) (he:e∈A)(hf:f∉A)(k:ℕ) :
    (height (insert f (A.erase e)) k:ℤ)=height A k-(if e.val<k then 1 else 0)+(if f.val<k then 1 else 0) := by
  have hf':f∉A.erase e:=fun h=>hf (mem_of_mem_erase h)
  have heq:(A.erase e).filter (fun x=>x.val < k)=(A.filter (fun x=>x.val < k)).erase e:=by
    ext x; simp only [mem_filter,mem_erase];tauto
  have hE:e∈A.filter (fun x=>x.val < k) ↔ e.val<k:=by simp [he]
  by_cases hfk:f.val<k
  · have heq':(insert f (A.erase e)).filter (fun x=>x.val < k)=insert f ((A.erase e).filter fun x=>x.val < k):=by
      ext x; simp only [mem_filter,mem_insert]; constructor
      · rintro ⟨rfl|hx,hxk⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨hx,hxk⟩
      · rintro (rfl|⟨hx,hxk⟩)
        · exact ⟨Or.inl rfl,hfk⟩
        · exact ⟨Or.inr hx,hxk⟩
    unfold height
    rw [heq',card_insert_of_notMem (fun h=>hf' (mem_filter.mp h).1),heq,ite_eq_left hfk]
    by_cases hek:e.val<k
    · rw [ite_eq_left hek,card_erase_of_mem (hE.mpr hek)]
      have hh:=card_pos.mpr ⟨e,hE.mpr hek⟩
      omega
    · rw [ite_eq_right hek,erase_eq_of_notMem (fun h=>hek (hE.mp h))]
      omega
  · have heq':(insert f (A.erase e)).filter (fun x=>x.val < k)=(A.erase e).filter (fun x=>x.val < k):=by
      ext x; simp only [mem_filter,mem_insert]; constructor
      · rintro ⟨rfl|hx,hxk⟩
        · exact False.elim (hfk hxk)
        · exact ⟨hx,hxk⟩
      · exact fun ⟨hx,hxk⟩=>⟨Or.inr hx,hxk⟩
    unfold height
    rw [heq',heq,ite_eq_right hfk]
    by_cases hek:e.val<k
    · rw [ite_eq_left hek,card_erase_of_mem (hE.mpr hek)]
      have hh:=card_pos.mpr ⟨e,hE.mpr hek⟩
      omega
    · rw [ite_eq_right hek,erase_eq_of_notMem (fun h=>hek (hE.mp h))]
      omega

theorem path_exchange {n:ℕ} (P Q A B:Finset (Fin n))
    (hA:pathBase P Q A)(hB:pathBase P Q B)(e:Fin n)(he:e∈A)(heB:e∉B) :
    ∃ f∈B,f∉A ∧ pathBase P Q (insert f (A.erase e)) := by
  unfold pathBase at hA hB
  let d:ℕ→ℤ:=fun k=>(height A k:ℤ)-height B k
  have hzero:d 0=0:=by simp [d,height_zero]
  have hend:d n=0:=by simp [d,height_end,hA.1,hB.1]
  have dstep:∀ i:Fin n,d (i.val+1)=d i.val+(if i∈A then 1 else 0)-(if i∈B then 1 else 0):=by
    intro i; unfold d; rw [height_step A i,height_step B i]; push_cast; omega
  have hde:d (e.val+1)=d e.val+1:=by simpa [he,heB] using dstep e
  by_cases hpos:0≤d e.val
  · let C:ℕ→Prop:=fun j=>e.val<j ∧ d j≤0
    have hex:∃j,C j:=⟨n,e.isLt,by omega⟩
    let j:=Nat.find hex
    have hj:C j:=Nat.find_spec hex
    have hjn:j≤n:=Nat.find_min' hex ⟨e.isLt,by omega⟩
    have hjgt:e.val+1<j:=by
      have h1:=hj.1;have h2:=hj.2
      by_contra hbad
      have heq:j=e.val+1:=by omega
      rw [heq,hde] at h2;omega
    let f:Fin n:=⟨j-1,by omega⟩
    have hfj:f.val+1=j:=by dsimp [f];omega
    have hbefore:∀ k,e.val<k→k<j→0<d k:=by
      intro k h1 h2
      by_contra h
      have hm:=Nat.find_min' hex (show C k from ⟨h1,by omega⟩)
      omega
    have hdf:=dstep f
    rw [hfj] at hdf
    have hdfpos:0<d f.val:=hbefore _ (by dsimp [f];omega) (by omega)
    have hfb:f∈B:=by by_contra h;rw [ite_eq_right h] at hdf;split at hdf <;> (unfold C at hj;omega)
    have hfa:f∉A:=by intro h;rw [ite_eq_left h,ite_eq_left hfb] at hdf;unfold C at hj;omega
    refine ⟨f,hfb,hfa,?_⟩
    constructor
    · rw [card_insert_of_notMem (fun h=>hfa (mem_of_mem_erase h)),card_erase_of_mem he]; have hh:=card_pos.mpr ⟨e,he⟩;omega
    · intro k
      have h1:=hA.2 k;have h2:=hB.2 k
      have hs:=height_swap A e f he hfa k.val
      by_cases hek:e.val<k.val
      · by_cases hfk:f.val<k.val
        · rw [ite_eq_left hek,ite_eq_left hfk] at hs;omega
        · rw [ite_eq_left hek,ite_eq_right hfk] at hs
          have hp:=hbefore k.val hek (by omega)
          unfold d at hp;omega
      · have hfk:¬f.val<k.val:=by dsimp [f];omega
        rw [ite_eq_right hek,ite_eq_right hfk] at hs;omega
  · let C:ℕ→Prop:=fun j=>j≤e.val ∧ 0≤d (e.val-j)
    have hex:∃j,C j:=⟨e.val,le_rfl,by simp [hzero]⟩
    let j:=Nat.find hex
    have hj:C j:=Nat.find_spec hex
    have hjpos:0<j:=by
      have h2:=hj.2
      by_contra h
      have heq:j=0:=by omega
      rw [heq,Nat.sub_zero] at h2
      omega
    let f:Fin n:=⟨e.val-j,by have:=e.isLt;omega⟩
    have hfpre:0≤d f.val:=hj.2
    have hneg:∀ k,f.val<k→k≤e.val→d k<0:=by
      intro k hfk hke
      by_contra h
      have hC:C (e.val-k):=by
        refine ⟨by omega,?_⟩
        have heq:e.val-(e.val-k)=k:=by omega
        rw [heq];omega
      have hm:=Nat.find_min' hex hC
      change j≤e.val-k at hm
      have heq:f.val=e.val-j:=rfl
      unfold C at hj;omega
    have hdf:=dstep f
    have hdfneg:=hneg (f.val+1) (by omega) (by dsimp [f];have hh:=hj.1;omega)
    have hfb:f∈B:=by by_contra h;rw [ite_eq_right h] at hdf;split at hdf <;> omega
    have hfa:f∉A:=by intro h;rw [ite_eq_left h,ite_eq_left hfb] at hdf;omega
    refine ⟨f,hfb,hfa,?_⟩
    constructor
    · rw [card_insert_of_notMem (fun h=>hfa (mem_of_mem_erase h)),card_erase_of_mem he];have hh:=card_pos.mpr ⟨e,he⟩;omega
    · intro k
      have h1:=hA.2 k;have h2:=hB.2 k
      have hs:=height_swap A e f he hfa k.val
      have hfe:f.val<e.val:=by dsimp [f];have:=hj.1;omega
      by_cases hfk:f.val<k.val
      · by_cases hek:e.val<k.val
        · rw [ite_eq_left hek,ite_eq_left hfk] at hs;omega
        · rw [ite_eq_right hek,ite_eq_left hfk] at hs
          have hn:=hneg k.val hfk (by omega)
          unfold d at hn;omega
      · have hek:¬e.val<k.val:=by omega
        rw [ite_eq_right hek,ite_eq_right hfk] at hs;omega
#print axioms path_exchange
end BoninTutte
