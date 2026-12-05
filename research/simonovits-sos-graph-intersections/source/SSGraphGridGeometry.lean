module
public import SSGraphGridLocal
public import SSGraphDiamond
public import SSGraphPathGeometry

@[expose] public section
namespace SSGraphIntersections
open Finset
open scoped Classical

/-- Native positive ray word has precisely the distance to its face as
common-prefix length, including its specified first edge. -/
theorem grid_lcp_up {n k:ℕ} {G H:Graph n} {f:Fin k×Fin k↪Vtx n}
    (h:Embedded (G∩H) f (GridRel k)) (hk:2≤k)
    (hG:∀v,deg G v≤4) (hH:∀v,deg H v≤4)
    (i j:Fin k) (hi:2≤i.val) (hi':i.val+2<k)
    (hj:2≤j.val) (hj':j.val+2<k) :
    lcp (gridWord G (f (i,j)) (f (gnext i j (by omega))))
        (gridWord H (f (i,j)) (f (gnext i j (by omega))))=k-(j.val+1) := by
  let L:=k-(j.val+2)
  let q (l:ℕ):Fin k:=⟨(j.val+l)%k,Nat.mod_lt _ (by omega)⟩
  let P (l:ℕ):Vtx n:=f (i,q l)
  have hjL : j.val+L+2=k := by dsimp [L];omega
  have hq (l:ℕ) (hl:l≤L+1) : (q l).val=j.val+l := by
    dsimp [q]
    exact Nat.mod_eq_of_lt (by omega)
  have hstep : ∀l<L,nextGrid G (P l) (P (l+1))=some (P (l+2)) ∧
                 nextGrid H (P l) (P (l+1))=some (P (l+2)) := by
    intro l hl
    have hq0:=hq l (by omega)
    have hq1:=hq (l+1) (by omega)
    have hq2:=hq (l+2) (by omega)
    have hcur : (q (l+1)).val+1<k := by omega
    have hp : (i,q l)=gprev i (q (l+1)) := by
      apply Prod.ext
      · rfl
      · apply Fin.ext
        change (q l).val=(q (l+1)).val-1
        omega
    have hn : (i,q (l+2))=gnext i (q (l+1)) hcur := by
      apply Prod.ext
      · rfl
      · apply Fin.ext
        change (q (l+2)).val=(q (l+1)).val+1
        omega
    dsimp [P]
    rw [hp,hn]
    exact ⟨grid_next_up h inter_subset_left hG i (q (l+1)) hi hi' (by omega) hcur,
      grid_next_up h inter_subset_right hH i (q (l+1)) hi hi' (by omega) hcur⟩
  have hend : ∀w,¬(nextGrid G (P L) (P (L+1))=some w ∧
                   nextGrid H (P L) (P (L+1))=some w) := by
    intro w
    have hq0:=hq L (by omega)
    have hq1:=hq (L+1) (by omega)
    have hp : (i,q L)=gprev i (q (L+1)) := by
      apply Prod.ext
      · rfl
      · apply Fin.ext
        change (q L).val=(q (L+1)).val-1
        omega
    dsimp [P]
    rw [hp]
    exact grid_boundary_no_common_next h i (q (L+1)) (by omega) (by omega) w
  have hFuel : L≤n := by have :=grid_index_le_n (by omega) f;dsimp [L];omega
  have hchain:=lcp_walk_chain (nextGrid G) (nextGrid H) P L n hFuel hstep hend
  have hq0 : q 0=j := Fin.ext (by simpa using hq 0 (by omega))
  have hq1 : q 1=succIndex j (by omega) := Fin.ext (by simpa [succIndex] using hq 1 (by omega))
  have htail :
      lcp (walk (nextGrid G) n (f (i,j)) (f (gnext i j (by omega))))
          (walk (nextGrid H) n (f (i,j)) (f (gnext i j (by omega))))=L := by
    simpa [P,hq0,hq1,gnext] using hchain
  simp [gridWord,lcp,htail,L] <;> omega

/-- Reflected negative direction uses exactly the same saturated-ray
argument, so its prefix length is the opposite boundary distance. -/
theorem grid_lcp_down {n k:ℕ} {G H:Graph n} {f:Fin k×Fin k↪Vtx n}
    (h:Embedded (G∩H) f (GridRel k)) (hk:2≤k)
    (hG:∀v,deg G v≤4) (hH:∀v,deg H v≤4)
    (i j:Fin k) (hi:2≤i.val) (hi':i.val+2<k)
    (hj:2≤j.val) (hj':j.val+2<k) :
    lcp (gridWord G (f (i,j)) (f (gprev i j)))
        (gridWord H (f (i,j)) (f (gprev i j)))=j.val := by
  let j':Fin k:=j.rev
  have hj₀ : 2≤j'.val := by dsimp [j'];omega
  have hj₁ : j'.val+2<k := by dsimp [j'];omega
  let f' := (flipSecond k).toEmbedding.trans f
  have h' : Embedded (G∩H) f' (GridRel k) :=
    embedded_relabel h (flipSecond k) gridRel_flip
  have he:=grid_lcp_up h' hk hG hH i j' hi hi' hj₀ hj₁
  have h0 : f' (i,j')=f (i,j) := by
    change f (i,j'.rev)=_
    simp [j']
  have h1 : f' (gnext i j' (by omega))=f (gprev i j) := by
    change f (i,(succIndex j' (by omega)).rev)=f (i,predIndex j)
    apply congrArg f
    apply Prod.ext
    · rfl
    · apply Fin.ext
      dsimp [j',succIndex,predIndex]
      omega
  rw [h0,h1] at he
  have hval : k-(j'.val+1)=j.val := by dsimp [j'];omega
  rwa [hval] at he

lemma grid_second_prefix_sum {n k:ℕ} {G H:Graph n} {f:Fin k×Fin k↪Vtx n}
    (h:Embedded (G∩H) f (GridRel k)) (hk:2≤k)
    (hG:∀v,deg G v≤4) (hH:∀v,deg H v≤4)
    (i j:Fin k) (hi:2≤i.val) (hi':i.val+2<k)
    (hj:2≤j.val) (hj':j.val+2<k)
    (a b:Fin k×Fin k)
    (ha:a.1=i) (hb:b.1=i)
    (hopp:(a.2.val+1=j.val ∧ j.val+1=b.2.val) ∨
          (b.2.val+1=j.val ∧ j.val+1=a.2.val)) :
    lcp (gridWord G (f (i,j)) (f a)) (gridWord H (f (i,j)) (f a))+
    lcp (gridWord G (f (i,j)) (f b)) (gridWord H (f (i,j)) (f b))=k-1 := by
  have hup:=grid_lcp_up h hk hG hH i j hi hi' hj hj'
  have hdown:=grid_lcp_down h hk hG hH i j hi hi' hj hj'
  have hnext : j.val+1<k := by omega
  rcases hopp with ⟨hal,hbl⟩|⟨hbl,hal⟩
  · have heA : a=gprev i j := Prod.ext ha (Fin.ext (by dsimp [gprev,predIndex];omega))
    have heB : b=gnext i j hnext := Prod.ext hb (Fin.ext (by dsimp [gnext,succIndex];omega))
    rw [heA,heB,hdown,hup]
    omega
  · have heB : b=gprev i j := Prod.ext hb (Fin.ext (by dsimp [gprev,predIndex];omega))
    have heA : a=gnext i j hnext := Prod.ext ha (Fin.ext (by dsimp [gnext,succIndex];omega))
    rw [heA,heB,hup,hdown]
    omega

/-- Whole common grid, in an actual shared diamond class. The total
edge count is the exact quadratic of the two ray prefix lengths. -/
theorem grid_anchor_card {n k:ℕ} {G H:Graph n} {f:Fin k×Fin k↪Vtx n}
    (hvalid:Valid (G∩H)) (h:Embedded (G∩H) f (GridRel k)) (hk:2≤k)
    (hG:∀v,deg G v≤4) (hH:∀v,deg H v≤4)
    (d:Fin 13↪Vtx n) (hd:IsDiamond (G∩H) d) :
    (G∩H).card=2*
      (lcp (gridWord G (d 0) (d 1)) (gridWord H (d 0) (d 1))+
       lcp (gridWord G (d 0) (d 2)) (gridWord H (d 0) (d 2)))*
      ((lcp (gridWord G (d 0) (d 1)) (gridWord H (d 0) (d 1))+
       lcp (gridWord G (d 0) (d 2)) (gridWord H (d 0) (d 2)))+1) := by
  obtain ⟨p,a,b,hp,ha,hb,hi,hi',hj,hj',hopp⟩:=diamond_center_opposites h hd
  have hsum :
      lcp (gridWord G (f p) (f a)) (gridWord H (f p) (f a))+
      lcp (gridWord G (f p) (f b)) (gridWord H (f p) (f b))=k-1 := by
    rcases hopp with ⟨ha0,hb0,hopp⟩|⟨ha0,hb0,hopp⟩
    · exact grid_second_prefix_sum h hk hG hH p.1 p.2 hi hi' hj hj' a b ha0 hb0 hopp
    · let f' := (swapAxes k).toEmbedding.trans f
      have h' : Embedded (G∩H) f' (GridRel k) :=
        embedded_relabel h (swapAxes k) gridRel_swap
      have he:=grid_second_prefix_sum h' hk hG hH p.2 p.1 hj hj' hi hi'
        (swapAxes k a) (swapAxes k b) ha0 hb0 hopp
      simpa [f',swapAxes] using he
  rw [hp,ha,hb] at hsum
  rw [hsum,grid_edge_card hvalid h hk]
  have hk1 : k-1+1=k := by omega
  rw [hk1]
  ring

end SSGraphIntersections
