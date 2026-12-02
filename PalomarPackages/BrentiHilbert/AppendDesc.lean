module
public import UniversalCount

@[expose] public section
open Finset
namespace BrentiHilbert

def lastRow (μ:YoungDiagram) (T:Standard μ) : ℕ :=
  if h:0<μ.card then rowAt μ T ⟨μ.card-1,by omega⟩ else 0

def embedRank (μ:YoungDiagram) (c:Corner μ) (i:Fin (drop μ c).card) : Fin μ.card :=
  ⟨i.val,by have hi:=i.isLt;have hc:=drop_card μ c;omega⟩

theorem symm_extend_old (μ:YoungDiagram) (c:Corner μ) (T:Standard (drop μ c))
    (i:Fin (drop μ c).card) :
    (extendStandard μ c T).val.symm (embedRank μ c i)=liftCell μ c (T.val.symm i) := by
  apply (extendStandard μ c T).val.injective
  rw [Equiv.apply_symm_apply]
  apply Fin.ext
  rw [extendStandard_apply_other μ c T _ (liftCell_ne μ c _),restrict_lift,Equiv.apply_symm_apply]
  rfl

theorem symm_extend_last (μ:YoungDiagram) (c:Corner μ) (T:Standard (drop μ c)) :
    (extendStandard μ c T).val.symm ⟨μ.card-1,by have:=corners_positive μ c;omega⟩=c.val := by
  apply (extendStandard μ c T).val.injective
  rw [Equiv.apply_symm_apply]
  apply Fin.ext
  rw [extendStandard_apply_corner]

theorem lastRow_extend (μ:YoungDiagram) (c:Corner μ) (T:Standard (drop μ c)) :
    lastRow μ (extendStandard μ c T)=c.val.val.1 := by
  unfold lastRow
  rw [dite_eq_left (corners_positive μ c),rowAt,symm_extend_last]

def embedDesc (μ:YoungDiagram) (c:Corner μ) : Fin ((drop μ c).card-1) ↪ Fin (μ.card-1) where
  toFun i:=⟨i.val,by have := i.isLt;have hh:=drop_card μ c;omega⟩
  inj' := fun a b h=>Fin.ext (congrArg (fun i:Fin (μ.card-1)=>i.val) h)

theorem desc_embed_iff (μ:YoungDiagram) (c:Corner μ) (T:Standard (drop μ c))
    (i:Fin ((drop μ c).card-1)) :
    Descends μ (extendStandard μ c T) (embedDesc μ c i) ↔ Descends (drop μ c) T i := by
  unfold Descends rowAt
  have hp:prevIdx μ (embedDesc μ c i)=embedRank μ c (prevIdx (drop μ c) i):=rfl
  have hn:nextIdx μ (embedDesc μ c i)=embedRank μ c (nextIdx (drop μ c) i):=rfl
  rw [hp,hn,symm_extend_old,symm_extend_old]
  rfl

theorem desc_extend (μ:YoungDiagram) (c:Corner μ) (T:Standard (drop μ c)) :
    desc μ (extendStandard μ c T) =
      desc (drop μ c) T + (if 0<(drop μ c).card ∧ lastRow (drop μ c) T<c.val.val.1 then 1 else 0) := by
  have hsize:=drop_card μ c
  by_cases hpos:0<(drop μ c).card
  · let k:Fin (μ.card-1):=⟨μ.card-2,by omega⟩
    have hprev:prevIdx μ k=embedRank μ c ⟨(drop μ c).card-1,by omega⟩:=by
      apply Fin.ext
      change μ.card-2=(drop μ c).card-1
      omega
    have hnext:nextIdx μ k=⟨μ.card-1,by have:=corners_positive μ c;omega⟩:=by
      apply Fin.ext
      change μ.card-2+1=μ.card-1
      omega
    have hk:Descends μ (extendStandard μ c T) k ↔ lastRow (drop μ c) T<c.val.val.1:=by
      unfold Descends rowAt lastRow
      rw [dite_eq_left hpos,hprev,hnext,symm_extend_old,symm_extend_last]
      rfl
    let S := (descentSet (drop μ c) T).map (embedDesc μ c)
    have hkn:k∉S:=by
      intro hm
      obtain ⟨a,hm,he⟩:=mem_map.mp hm
      have hev:=congrArg Fin.val he
      change a.val=μ.card-2 at hev
      have ha:=a.isLt
      omega
    have heq : descentSet μ (extendStandard μ c T)=
        if Descends μ (extendStandard μ c T) k then insert k S else S := by
      ext j
      by_cases hd:Descends μ (extendStandard μ c T) k
      · rw [ite_eq_left hd]
        simp only [descentSet,mem_filter,mem_univ,true_and,mem_insert]
        constructor
        · intro hj
          by_cases h:j=k
          · exact Or.inl h
          · right
            have hv:j.val<μ.card-2:=by
              have :=j.isLt
              have hvn:j.val≠μ.card-2:=fun he=>h (Fin.ext he)
              omega
            let a:Fin ((drop μ c).card-1):=⟨j.val,by omega⟩
            have ha:embedDesc μ c a=j:=rfl
            exact mem_map.mpr ⟨a,mem_filter.mpr ⟨mem_univ _,(desc_embed_iff μ c T a).mp (ha ▸ hj)⟩,ha⟩
        · rintro (rfl|hj)
          · exact hd
          · obtain ⟨a,ha,rfl⟩:=mem_map.mp hj
            exact (desc_embed_iff μ c T a).mpr (mem_filter.mp ha).2
      · rw [ite_eq_right hd]
        simp only [descentSet,mem_filter,mem_univ,true_and]
        constructor
        · intro hj
          have h:j≠k:=fun he=>hd (he ▸ hj)
          have hv:j.val<μ.card-2:=by
            have :=j.isLt
            have hvn:j.val≠μ.card-2:=fun he=>h (Fin.ext he)
            omega
          let a:Fin ((drop μ c).card-1):=⟨j.val,by omega⟩
          have ha:embedDesc μ c a=j:=rfl
          exact mem_map.mpr ⟨a,mem_filter.mpr ⟨mem_univ _,(desc_embed_iff μ c T a).mp (ha ▸ hj)⟩,ha⟩
        · intro hj
          obtain ⟨a,ha,rfl⟩:=mem_map.mp hj
          exact (desc_embed_iff μ c T a).mpr (mem_filter.mp ha).2
    unfold desc
    rw [heq]
    by_cases hh:Descends μ (extendStandard μ c T) k
    · rw [ite_eq_left hh,card_insert_of_notMem hkn,ite_eq_left ⟨hpos,hk.mp hh⟩]
      simp [S]
    · rw [ite_eq_right hh,ite_eq_right (fun h=>hh (hk.mpr h.2))]
      simp [S]
  · have hm:μ.card=1:=by have:=corners_positive μ c;omega
    have h1:=desc_bound_total μ (extendStandard μ c T)
    have h2:=desc_bound_total (drop μ c) T
    rw [ite_eq_right (fun h=>hpos h.1)]
    omega

#print axioms desc_extend
end BrentiHilbert
