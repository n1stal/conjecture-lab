module
public import Geometry2
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

@[expose] public section
namespace DouaiRankTwo
open Finset

/-- The coefficient in the actual smooth wall relation is exactly the
determinant of the neighboring rays. -/
theorem relation_coeff {u v w : Ray} {c : ℤ}
    (hd : det u v=1) (hr : addRay u w=scaleRay c v) :
    c=det u w := by
  have he := congrArg (det u) hr
  rw [det_add_right,det_self,zero_add,det_scale_right,hd,mul_one] at he
  exact he.symm

theorem actual_wall_relation {u v w : Ray} (h1 : det u v=1) (h2 : det v w=1) :
    addRay u w=scaleRay (det u w) v := by
  have h := basis_coordinates h1 w
  have hh : det w v= -1 := by rw [det_antisymm w v,h2]
  rw [hh] at h
  apply Prod.ext
  · have h' := congrArg Prod.fst h
    simp [addRay,scaleRay] at h' ⊢
    linarith
  · have h' := congrArg Prod.snd h
    simp [addRay,scaleRay] at h' ⊢
    linarith

abbrev ConeAdj (F : CompleteSmoothFan) (a b : PrimitiveRay) : Prop := (a,b)∈F.cones

theorem CompleteSmoothFan.sorted_cones (F : CompleteSmoothFan) :
    F.sorted.IsChain (ConeAdj F) := by
  have hkey := F.sorted_keys
  apply List.isChain_iff_getElem.mpr
  intro i hi
  apply F.adjacent_cone
  · exact (F.mem_sorted _).mp (List.getElem_mem (by omega))
  · exact (F.mem_sorted _).mp (List.getElem_mem hi)
  · have hh := List.pairwise_iff_getElem.mp hkey i (i+1) (by omega) hi (by omega)
    exact fun he=>by rw [he] at hh; linarith
  · intro z hz
    exact ordered_nonwrap_adj (hi:=hi) hkey z ((F.mem_sorted _).mpr hz)

private theorem lastD_index (v : PrimitiveRay) (l : List PrimitiveRay) :
    (v::l).getLastD v=(v::l)[(v::l).length-1]'(by simp) := by
  induction l generalizing v with
  | nil => rfl
  | cons w ws ih =>
    change (w::ws).getLastD w=(w::ws)[(w::ws).length-1]'(by simp)
    exact ih w

theorem CompleteSmoothFan.closing_cone (F : CompleteSmoothFan) {u : PrimitiveRay} {xs : List PrimitiveRay}
    (he : F.sorted=u::xs) : ConeAdj F ((u::xs).getLastD u) u := by
  have hlen := F.length_sorted
  have hmin : 2≤F.sorted.length := by rw [hlen];have := F.three;omega
  have hkey := F.sorted_keys
  have hclose : ConeAdj F (F.sorted[F.sorted.length-1]'(by omega)) (F.sorted[0]'(by omega)) := by
    apply F.adjacent_cone
    · exact (F.mem_sorted _).mp (List.getElem_mem (by omega))
    · exact (F.mem_sorted _).mp (List.getElem_mem (by omega))
    · have hh := List.pairwise_iff_getElem.mp hkey 0 (F.sorted.length-1) (by omega) (by omega) (by omega)
      exact fun he=>by rw [he] at hh; linarith
    · intro z hz
      exact ordered_close_adj hmin hkey z ((F.mem_sorted _).mpr hz)
  rw [lastD_index]
  simpa [he] using hclose

private theorem chain_append_close {R : PrimitiveRay→PrimitiveRay→Prop}
    (u v : PrimitiveRay) (xs : List PrimitiveRay)
    (h : (u::xs).IsChain R) (hl : R ((u::xs).getLastD u) v) :
    (u::xs++[v]).IsChain R := by
  induction xs generalizing u with
  | nil => exact List.isChain_cons_cons.mpr ⟨hl,by simp⟩
  | cons w ws ih =>
    have hh := List.isChain_cons_cons.mp h
    have he : (u::w::ws).getLastD u=(w::ws).getLastD w := rfl
    rw [he] at hl
    exact List.isChain_cons_cons.mpr ⟨hh.1,ih w hh.2 hl⟩

private theorem sum_curvature {R : PrimitiveRay→PrimitiveRay→Prop} (cf : PrimitiveRay→ℤ)
    (hcf : ∀ a b c,R a b → R b c → cf b=det a.val c.val)
    (u v : PrimitiveRay) (xs : List PrimitiveRay)
    (h : (u::xs++[v]).IsChain R) :
    curvature u.val (xs.map Subtype.val) v.val=(xs.map cf).sum := by
  induction xs generalizing u with
  | nil => rfl
  | cons w ws ih =>
    have hh := List.isChain_cons_cons.mp h
    have hn : R w (ws.headD v) := by
      cases ws with
      | nil => exact (List.isChain_cons_cons.mp hh.2).1
      | cons a as => exact (List.isChain_cons_cons.mp hh.2).1
    have hmap : (ws.map Subtype.val).headD v.val=(ws.headD v).val := by cases ws <;> rfl
    simp only [List.map_cons,curvature,List.sum_cons]
    rw [hmap,← hcf u w _ hh.1 hn,ih w hh.2]

private theorem cycle_sum {R : PrimitiveRay→PrimitiveRay→Prop} (cf : PrimitiveRay→ℤ)
    (hcf : ∀ a b c,R a b → R b c → cf b=det a.val c.val)
    (u : PrimitiveRay) (xs : List PrimitiveRay) (hne : xs≠[])
    (h : (u::xs).IsChain R) (hl : R ((u::xs).getLastD u) u) :
    cycleCurvature (u.val::xs.map Subtype.val)=((u::xs).map cf).sum := by
  have hh := chain_append_close u u xs h hl
  have hc := sum_curvature cf hcf u u xs hh
  have hfirst : R u (xs.headD u) := by
    cases xs with
    | nil => exact (hne rfl).elim
    | cons w ws => exact (List.isChain_cons_cons.mp h).1
  have hlast : ((u::xs).getLastD u)=(xs.getLastD u) := by cases xs <;> rfl
  rw [hlast] at hl
  have hco := hcf _ u _ hl hfirst
  have hhead : (xs.map Subtype.val).headD u.val=(xs.headD u).val := by cases xs <;> rfl
  have htail : (xs.map Subtype.val).getLastD u.val=(xs.getLastD u).val := by
    have helper (ys : List PrimitiveRay) :
      (ys.map Subtype.val).getLastD u.val=(ys.getLastD u).val := by
      induction ys with
      | nil => rfl
      | cons w ws ih =>
        cases ws <;> simp_all
    exact helper xs
  simp only [cycleCurvature,hhead,htail,hc,← hco,List.map_cons,List.sum_cons]

private theorem list_sum_toFinset {A : Type*} [DecidableEq A] (f : A→ℤ) (l : List A)
    (h : l.Nodup) : (l.map f).sum=∑ a∈l.toFinset,f a := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have hh := List.nodup_cons.mp h
    simp [List.toFinset_cons,Finset.sum_insert,hh.1,ih hh.2]

/-- The rank-two identity literally for prescribed integral coefficients
in the smooth fan wall relations, summed over the finite set of primitive
rays. This matches the quotient-star coefficient sum needed in the
weighted Ehrhart ridge calculation. -/
theorem complete_fan_wall_sum (F : GeometricFan2) (cf : PrimitiveRay→ℤ)
    (hcf : ∀ u v w : PrimitiveRay,(u,v)∈F.cones → (v,w)∈F.cones →
      addRay u.val w.val=scaleRay (cf v) v.val) :
    (∑ v∈F.rays,cf v)=3*(F.rays.card:ℤ)-12 := by
  classical
  let G := F.toAngular
  obtain ⟨u,xs,he,hlen,_,hk⟩ := G.to_sorted_cycle
  have hchain := G.sorted_cones
  have hclose := G.closing_cone he
  rw [he] at hchain
  have hne : xs≠[] := by
    intro hzero
    rw [hzero] at hlen
    have hthree := G.three
    simp at hlen
    omega
  have hcc : ∀ a b c,ConeAdj G a b→ConeAdj G b c→cf b=det a.val c.val := by
    intro a b c h1 h2
    exact relation_coeff (G.cone_smooth _ h1) (hcf a b c h1 h2)
  have hsum := cycle_sum cf hcc u xs hne hchain hclose
  have hnd : (u::xs).Nodup :=
    List.nodup_iff_pairwise_ne.mpr (hk.imp (fun h he=>by rw [he] at h;linarith))
  have hfin : (u::xs).toFinset=F.rays := by
    ext v
    rw [List.mem_toFinset,← he]
    exact G.mem_sorted v
  have hval := geometric_rank_two_identity F
  change cycleCurvature (G.sorted.map Subtype.val)=_ at hval
  rw [he,List.map_cons,hsum,list_sum_toFinset cf _ hnd,hfin] at hval
  exact hval

#print axioms actual_wall_relation
#print axioms complete_fan_wall_sum
end DouaiRankTwo


