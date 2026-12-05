module
public import SSGraphRelabel
public import SSGraphWalk

@[expose] public section
namespace SSGraphIntersections
open Finset
open scoped Classical

lemma grid_index_le_n {k n:ℕ} (hk:0<k) (f:Fin k×Fin k↪Vtx n) : k≤n := by
  have h:=Fintype.card_le_of_injective f f.injective
  have h':k*k≤n := by simpa using h
  exact (Nat.le_mul_of_pos_right k hk).trans h'

/-- Actual shared path, traversed in its increasing native coordinate. -/
theorem path_lcp_up {n k:ℕ} {G H:Graph n} {f:Fin k×Fin k↪Vtx n}
    (h:Embedded (G∩H) f (PathRel k)) (hk:3≤k)
    (hG:∀v,deg G v≤2) (hH:∀v,deg H v≤2)
    (p i:Fin k) (hi:i.val+1<k) :
    lcp (pathWord G (f (p,i)) (f (p,⟨i.val+1,hi⟩)))
        (pathWord H (f (p,i)) (f (p,⟨i.val+1,hi⟩)))=k-(i.val+2) := by
  let L:=k-(i.val+2)
  let q (j:ℕ):Fin k:=⟨(i.val+j)%k,Nat.mod_lt _ (by omega)⟩
  let P (j:ℕ):Vtx n:=f (p,q j)
  have hiL : i.val+L+2=k := by dsimp [L];omega
  have hq (j:ℕ) (hj:j≤L+1) : (q j).val=i.val+j := by
    dsimp [q]
    exact Nat.mod_eq_of_lt (by omega)
  have hstep : ∀j<L,nextPath G (P j) (P (j+1))=some (P (j+2)) ∧
                 nextPath H (P j) (P (j+1))=some (P (j+2)) := by
    intro j hj
    have hq0:=hq j (by omega)
    have hq1:=hq (j+1) (by omega)
    have hq2:=hq (j+2) (by omega)
    have hleft : PathRel k (p,q (j+1)) (p,q j) :=
      ⟨rfl,Or.inr (by change (q j).val+1=(q (j+1)).val;omega)⟩
    have hright : PathRel k (p,q (j+1)) (p,q (j+2)) :=
      ⟨rfl,Or.inl (by change (q (j+1)).val+1=(q (j+2)).val;omega)⟩
    have hl:=adj_inter.mp ((embedded_adj h _ _).mpr hleft)
    have hr:=adj_inter.mp ((embedded_adj h _ _).mpr hright)
    have hne : P j≠P (j+2) := by
      intro he
      have h' := congrArg (fun a:Fin k×Fin k=>a.2.val) (f.injective he)
      change (q j).val=(q (j+2)).val at h'
      omega
    exact ⟨nextPath_of_two (hG _) hl.1 hr.1 hne,
      nextPath_of_two (hH _) hl.2 hr.2 hne⟩
  have hend : ∀w,¬(nextPath G (P L) (P (L+1))=some w ∧
                   nextPath H (P L) (P (L+1))=some w) := by
    intro w hw
    have hg:=(nextPath_some.mp hw.1).1
    have hh:=(nextPath_some.mp hw.2).1
    have ha:=adj_inter.mpr ⟨hg.1,hh.1⟩
    obtain ⟨a,b,ha',hb',hrel⟩:=(h _ _).mp ha
    have he : a=(p,q (L+1)) := f.injective ha'
    subst a
    have hq0:=hq L (by omega)
    have hq1:=hq (L+1) (by omega)
    have hrel' : b.1=p ∧ b.2.val=(q L).val := by
      rcases hrel with ⟨hrow,hh1|hh2⟩
      · have hlt:=b.2.isLt
        change (q (L+1)).val+1=b.2.val at hh1
        omega
      · change b.2.val+1=(q (L+1)).val at hh2
        exact ⟨hrow.symm,by omega⟩
    have heq : b=(p,q L) := Prod.ext hrel'.1 (Fin.ext hrel'.2)
    exact hg.2 (by rw [←hb',heq])
  have hFuel : L≤n := by have :=grid_index_le_n (by omega) f;dsimp [L];omega
  have hchain:=lcp_walk_chain (nextPath G) (nextPath H) P L n hFuel hstep hend
  have hq0 : q 0=i := Fin.ext (by simpa using hq 0 (by omega))
  have hq1 : q 1=⟨i.val+1,hi⟩ := Fin.ext (by simpa using hq 1 (by omega))
  simpa [pathWord,P,hq0,hq1,L] using hchain

/-- Complete path-union intersections give the required quadratic of
the two native prefix lengths, with anchor orientation immaterial. -/
theorem path_anchor_card {n k:ℕ} {G H:Graph n} {f:Fin k×Fin k↪Vtx n}
    (hvalid:Valid (G∩H)) (h:Embedded (G∩H) f (PathRel k)) (hk:3≤k)
    (hG:∀v,deg G v≤2) (hH:∀v,deg H v≤2)
    {u v:Vtx n} (huv:adj (G∩H) u v) :
    (G∩H).card =
      (1+lcp (pathWord G u v) (pathWord H u v)+lcp (pathWord G v u) (pathWord H v u))*
      (2+lcp (pathWord G u v) (pathWord H u v)+lcp (pathWord G v u) (pathWord H v u)) := by
  obtain ⟨a,b,ha,hb,hab⟩:=(h _ _).mp huv
  have hcard:=path_edge_card hvalid h hk
  have hup (p i:Fin k) (hi:i.val+1<k) :
      lcp (pathWord G (f (p,i)) (f (p,⟨i.val+1,hi⟩)))
          (pathWord H (f (p,i)) (f (p,⟨i.val+1,hi⟩)))=k-(i.val+2) :=
    path_lcp_up h hk hG hH p i hi
  have hdown (p i:Fin k) (hi:i.val+1<k) :
      lcp (pathWord G (f (p,⟨i.val+1,hi⟩)) (f (p,i)))
          (pathWord H (f (p,⟨i.val+1,hi⟩)) (f (p,i)))=i.val := by
    let j:Fin k:=(⟨i.val+1,hi⟩:Fin k).rev
    have hj : j.val+1<k := by dsimp [j];omega
    let f' := (flipSecond k).toEmbedding.trans f
    have h' : Embedded (G∩H) f' (PathRel k) :=
      embedded_relabel h (flipSecond k) pathRel_flip
    have he:=path_lcp_up h' hk hG hH p j hj
    have h0 : f' (p,j)=f (p,⟨i.val+1,hi⟩) := by
      change f (p,j.rev)=_
      simp [j]
    have h1 : f' (p,⟨j.val+1,hj⟩)=f (p,i) := by
      change f (p,(⟨j.val+1,hj⟩:Fin k).rev)=_
      apply congrArg f
      apply Prod.ext
      · rfl
      · apply Fin.ext
        dsimp [j]
        omega
    rw [h0,h1] at he
    have hval : k-(j.val+2)=i.val := by dsimp [j];omega
    rwa [hval] at he
  rcases hab with ⟨hrow,hs|hs⟩
  · have hi : a.2.val+1<k := by have :=b.2.isLt;omega
    have he : b=(a.1,⟨a.2.val+1,hi⟩) := Prod.ext hrow.symm (Fin.ext hs.symm)
    subst b
    rw [←ha,←hb,hup _ _ hi,hdown _ _ hi,hcard]
    have hsum : 1+(k-(a.2.val+2))+a.2.val=k-1 := by omega
    have hsum' : 2+(k-(a.2.val+2))+a.2.val=k := by omega
    rw [hsum,hsum',Nat.mul_comm]
  · have hi : b.2.val+1<k := by have :=a.2.isLt;omega
    have he : a=(b.1,⟨b.2.val+1,hi⟩) := Prod.ext hrow (Fin.ext hs.symm)
    subst a
    rw [←ha,←hb,hdown _ _ hi,hup _ _ hi,hcard]
    have hsum : 1+b.2.val+(k-(b.2.val+2))=k-1 := by omega
    have hsum' : 2+b.2.val+(k-(b.2.val+2))=k := by omega
    rw [hsum,hsum',Nat.mul_comm]

end SSGraphIntersections
