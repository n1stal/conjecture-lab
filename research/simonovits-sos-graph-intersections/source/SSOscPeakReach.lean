module
public import SSOscPeakGeometry

@[expose] public section
namespace SSGraphIntersections
open Finset
open scoped Classical

lemma peak_ball_extend {n : ℕ} {G : Graph n} {a x y : Vtx n} {r:ℕ}
    (hx:x∈oball G a r) (hy:adj G x y) : y∈oball G a (r+1) :=
  mem_union_right _ (mem_biUnion.mpr ⟨x,hx,mem_neighbors.mpr hy⟩)

lemma peak_ball_mono_r {n : ℕ} (G:Graph n) (a : Vtx n) {r s:ℕ}
    (h:r≤s) : oball G a r⊆oball G a s := by
  induction s with
  | zero =>
    have hr:r=0:=by omega
    subst r
    exact Subset.rfl
  | succ s ih =>
    by_cases hr:r≤s
    · exact (ih hr).trans (by
        change oball G a s ⊆ oball G a s∪_
        exact subset_union_left)
    · have he:r=s+1:=by omega
      subst r
      exact Subset.rfl

/-- Consecutive edges on an integer interval connect all its vertices within
the interval's length. The statement uses the actual graph ball. -/
lemma peak_chain_reach {n : ℕ} {G : Graph n} (lo hi : ℕ)
    (hc:∀ a z:Vtx n,lo≤a.val→z.val≤hi→a.val+1=z.val→adj G a z)
    {x y:Vtx n} (hx₀:lo≤x.val) (hx₁:x.val≤hi)
    (hy₀:lo≤y.val) (hy₁:y.val≤hi) : y∈oball G x (hi-lo) := by
  by_cases hxy:x.val≤y.val
  · have ha (d:ℕ) : ∀ v:Vtx n,v.val=x.val+d→v.val≤hi→v∈oball G x d := by
      induction d with
      | zero =>
        intro v he _
        have hv:v=x:=Fin.ext (by omega)
        subst v
        simp [oball]
      | succ d ih =>
        intro v he hv
        let a:Vtx n:=⟨v.val-1,by have:=v.isLt;omega⟩
        have hav:a.val+1=v.val:=by change v.val-1+1=v.val;omega
        have hax:a.val=x.val+d:=by omega
        exact peak_ball_extend (ih a hax (by omega)) (hc a v (by omega) hv hav)
    have hh:=ha (y.val-x.val) y (by omega) hy₁
    exact peak_ball_mono_r G x (by omega : y.val-x.val≤hi-lo) hh
  · have ha (d:ℕ) : ∀ v:Vtx n,v.val+d=x.val→lo≤v.val→v∈oball G x d := by
      induction d with
      | zero =>
        intro v he _
        have hv:v=x:=Fin.ext (by omega)
        subst v
        simp [oball]
      | succ d ih =>
        intro v he hv
        let a:Vtx n:=⟨v.val+1,by have:=x.isLt;omega⟩
        have hav:v.val+1=a.val:=rfl
        have hax:a.val+d=x.val:=by omega
        exact peak_ball_extend (ih a hax (by omega)) (adj_symm (hc v a hv (by omega) hav))
    have hh:=ha (x.val-y.val) y (by omega) hy₀
    exact peak_ball_mono_r G x (by omega : x.val-y.val≤hi-lo) hh

lemma oscMarker_reach {b:ℕ} (hb:0<b) {x y:Vtx (24*b)}
    (hx:x.val<12*b) (hy:y.val<12*b) :
    y∈oball (oscMarker b hb) x (12*b-1) := by
  change y∈oball (oscMarker b hb) x ((12*b-1)-0)
  apply peak_chain_reach 0 (12*b-1) ?_ (by omega) (by omega) (by omega) (by omega)
  intro a z _ h hz
  exact adj_oscMarker.mpr ⟨by omega,by omega,Or.inl hz⟩

lemma oscPayload_reach {b:ℕ} (hb:0<b) (I:Finset (Fin 3)) (c:OscChoice b)
    {x y:Vtx (24*b)} (hx:12*b≤x.val) (hy:12*b≤y.val) :
    y∈oball (oscMarker b hb∪oscPath b∪oscChords I c) x (24*b-1-12*b) := by
  have hx' := x.isLt
  have hy' := y.isLt
  apply peak_chain_reach (12*b) (24*b-1) ?_ hx (by omega) hy (by omega)
  intro a z ha _ hh
  exact adj_mono (fun e he=>mem_union_left _ (mem_union_right _ he))
    (adj_oscPath.mpr ⟨ha,by omega,Or.inl hh⟩)

lemma peak_ball_mono_graph {n : ℕ} {G H : Graph n} (h:G⊆H) (a:Vtx n) (r:ℕ) :
    oball G a r⊆oball H a r := by
  induction r with
  | zero => exact Subset.rfl
  | succ r ih =>
    intro x hx
    rcases mem_union.mp hx with hx|hx
    · exact mem_union_left _ (ih hx)
    · obtain ⟨v,hv,hxv⟩:=mem_biUnion.mp hx
      exact mem_union_right _ (mem_biUnion.mpr ⟨v,ih hv,neighbors_mono h v hxv⟩)

lemma oscMarker_isMarker {b:ℕ} (hb:0<b) : OMarker (oscMarker b hb) := by
  refine ⟨oscMarker_valid hb,?_,?_,?_⟩
  · rw [←Finset.card_pos,oscMarker_card hb]
    omega
  · intro v hv
    exact oscMarker_regular hb ((oscMarker_supp hb v).mp hv)
  · intro x hx y hy
    exact ⟨12*b-1,oscMarker_reach hb ((oscMarker_supp hb x).mp hx)
      ((oscMarker_supp hb y).mp hy)⟩

lemma oscPartial_cover {b : ℕ} (hb : 0<b) (I:Finset (Fin 3)) (c:OscChoice b) :
    ∃ x y:Vtx (24*b),osupp (oscMarker b hb∪oscPath b∪oscChords I c)⊆
      oball (oscMarker b hb∪oscPath b∪oscChords I c) x (2*(12*b)) ∪
      oball (oscMarker b hb∪oscPath b∪oscChords I c) y (2*(12*b)) := by
  let x:Vtx (24*b):=⟨0,by omega⟩
  let y:Vtx (24*b):=⟨12*b,by omega⟩
  refine ⟨x,y,?_⟩
  intro v _
  by_cases hv:v.val<12*b
  · apply mem_union_left
    have h:=oscMarker_reach hb (x:=x) (by change 0<12*b;omega) hv
    have hh:=peak_ball_mono_graph
      (fun e he=>mem_union_left (oscChords I c) (mem_union_left (oscPath b) he))
      x (12*b-1) h
    exact peak_ball_mono_r _ x (by omega : 12*b-1≤2*(12*b)) hh
  · apply mem_union_right
    have h:=oscPayload_reach hb I c (x:=y) (by change 12*b≤12*b;omega) (by omega : 12*b≤v.val)
    exact peak_ball_mono_r _ y (by omega : 24*b-1-12*b≤2*(12*b)) h

end SSGraphIntersections
