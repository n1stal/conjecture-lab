module
public import FanChain

@[expose] public section
namespace DouaiRankTwo

/-- Sum of internal cyclic-relation coefficients for a segment; adjacent
determinants are one, hence c=det(previous,next). -/
def curvature (u : Ray) (xs : List Ray) (v : Ray) : ℤ :=
  match xs with
  | [] => 0
  | w::ws => det u (ws.headD v) + curvature w ws v

theorem curvature_split (u v a : Ray) (l r : List Ray) :
    curvature u (l++a::r) v =
      curvature u l a + det (l.getLastD u) (r.headD v) + curvature a r v := by
  induction l generalizing u with
  | nil => simp [curvature,List.getLastD]
  | cons w ws ih =>
    cases ws with
    | nil =>
      simp [curvature]
      ring
    | cons w' ws =>
      change det u w' + curvature w ((w'::ws)++a::r) v =
        (det u w' + curvature w (w'::ws) a) + det ((w::w'::ws).getLastD u) (r.headD v) + curvature a r v
      rw [ih w]
      have hh : (w::w'::ws).getLastD u=(w'::ws).getLastD w := by rfl
      rw [hh]
      ring

theorem curvature_map (f : Ray → Ray) (hd : ∀ a b, det (f a) (f b)=det a b)
    (u v : Ray) (xs : List Ray) :
    curvature (f u) (xs.map f) (f v) = curvature u xs v := by
  induction xs generalizing u with
  | nil => rfl
  | cons w ws ih =>
    simp only [List.map_cons,curvature]
    have h : (ws.map f).headD (f v) = f (ws.headD v) := by cases ws <;> rfl
    rw [h,hd,ih]

theorem Chain.join {u v a : Ray} {l r : List Ray}
    (hl : Chain u l a) (hr : Chain a r v) : Chain u (l++a::r) v := by
  induction hl with
  | nil u a hu ha hd => exact Chain.cons _ _ _ _ hu hd hr
  | cons u w a ws hu hd ht ih => exact Chain.cons _ _ _ _ hu hd (ih hr)

theorem left_det (u v : Ray) : det (left u) (left v)=det u v := by
  unfold det left; ring

theorem right_det (u v : Ray) : det (right u) (right v)=det u v := by
  unfold det right; ring

theorem left_nn {a : Ray} (h : Nonnegative a) : Nonnegative (left a) :=
  ⟨add_nonneg h.1 h.2,h.2⟩

theorem right_nn {a : Ray} (h : Nonnegative a) : Nonnegative (right a) :=
  ⟨h.1,add_nonneg h.1 h.2⟩

theorem MediantTree.valid (t : MediantTree) : Chain east t.rays north := by
  induction t with
  | leaf => exact Chain.nil _ _ (by norm_num [Nonnegative,east]) (by norm_num [Nonnegative,north]) (by decide)
  | branch l r il ir =>
    have hl : Chain east (l.rays.map left) middle := il.map left
      (left_nn il.first_nonneg) (left_nn il.last_nonneg)
      (fun a ha => left_nn (il.members_nonneg a ha)) left_det
    have hr : Chain middle (r.rays.map right) north := ir.map right
      (right_nn ir.first_nonneg) (right_nn ir.last_nonneg)
      (fun a ha => right_nn (ir.members_nonneg a ha)) right_det
    exact hl.join hr

theorem Chain.first_det {u v : Ray} {xs : List Ray} (h : Chain u xs v) :
    det u (xs.headD v)=1 := by
  cases h <;> assumption

theorem Chain.last_det {u v : Ray} {xs : List Ray} (h : Chain u xs v) :
    det (xs.getLastD u) v=1 := by
  induction h with
  | nil u v hu hv hd => exact hd
  | cons u w v ws hu hd ht ih =>
    have hlast : (w::ws).getLastD u=ws.getLastD w := by cases ws <;> rfl
    rw [hlast]
    exact ih

theorem Chain.first_y {xs : List Ray} (h : Chain east xs north) :
    (xs.headD north).2=1 := by
  simpa [det,east] using h.first_det

theorem Chain.last_x {xs : List Ray} (h : Chain east xs north) :
    (xs.getLastD east).1=1 := by
  simpa [det,north] using h.last_det

/-- Endpoint shifts in coefficients when this chain subdivides a
determinant-one cone: how much c increases at its initial and final ray. -/
def firstShift (xs : List Ray) : ℤ := (xs.headD north).1
def lastShift (xs : List Ray) : ℤ := (xs.getLastD east).2

private theorem head_mapD (f : Ray→Ray) (v : Ray) (xs : List Ray) :
    (xs.map f).headD (f v)=f (xs.headD v) := by cases xs <;> rfl

private theorem last_mapD (f : Ray→Ray) (v : Ray) (xs : List Ray) :
    (xs.map f).getLastD (f v)=f (xs.getLastD v) := by
  induction xs with
  | nil => rfl
  | cons w ws ih =>
    cases ws <;> simp_all

private theorem head_join (u v : Ray) (l r : List Ray) :
    (l++u::r).headD v=l.headD u := by cases l <;> rfl

private theorem last_join (u v : Ray) (l r : List Ray) :
    (l++u::r).getLastD v=r.getLastD u := by
  induction l with
  | nil => cases r <;> rfl
  | cons w ws ih => simp only [List.cons_append]; cases ws <;> cases r <;> simp_all

theorem MediantTree.curvature_identity (t : MediantTree) :
    firstShift t.rays + lastShift t.rays + curvature east t.rays north =
      3*(t.rays.length : ℤ) := by
  induction t with
  | leaf => norm_num [MediantTree.rays,firstShift,lastShift,curvature,east,north]
  | branch l r il ir =>
    simp only [MediantTree.rays,List.length_append,List.length_map,List.length_cons,Nat.cast_add,Nat.cast_one]
    rw [curvature_split]
    have hcl : curvature east (l.rays.map left) middle = curvature east l.rays north :=
      curvature_map left left_det east north _
    have hcr : curvature middle (r.rays.map right) north = curvature east r.rays north :=
      curvature_map right right_det east north _
    have hlx := l.valid.last_x
    have hly := l.valid.first_y
    have hrx := r.valid.last_x
    have hry := r.valid.first_y
    have hfs : firstShift (l.rays.map left ++ middle::r.rays.map right) = firstShift l.rays+1 := by
      unfold firstShift
      rw [head_join]
      change ((l.rays.map left).headD (left north)).1=_
      rw [head_mapD]
      change (l.rays.headD north).1+(l.rays.headD north).2=(l.rays.headD north).1+1
      rw [hly]
    have hls : lastShift (l.rays.map left ++ middle::r.rays.map right) = lastShift r.rays+1 := by
      unfold lastShift
      rw [last_join]
      change ((r.rays.map right).getLastD (right east)).2=_
      rw [last_mapD]
      change (r.rays.getLastD east).1+(r.rays.getLastD east).2=(r.rays.getLastD east).2+1
      rw [hrx,add_comm]
    have hd : det ((l.rays.map left).getLastD east) ((r.rays.map right).headD north)
        = lastShift l.rays+firstShift r.rays+1 := by
      change det ((l.rays.map left).getLastD (left east)) ((r.rays.map right).headD (right north)) = _
      rw [last_mapD,head_mapD]
      simp only [det,left,right,hlx,hry,firstShift,lastShift]
      ring
    rw [hfs,hls,hcl,hcr,hd]
    linarith

/-- Inserting an arbitrary smooth refinement into a smooth cone increases
the total complete-fan relation sum by three per inserted ray, including
the corrections to its two original endpoint coefficients. -/
theorem Chain.curvature_identity {xs : List Ray} (h : Chain east xs north) :
    firstShift xs + lastShift xs + curvature east xs north = 3*(xs.length : ℤ) := by
  obtain ⟨t,ht⟩ := h.generated xs
  rw [← ht]
  exact t.curvature_identity

#print axioms Chain.curvature_identity
end DouaiRankTwo


