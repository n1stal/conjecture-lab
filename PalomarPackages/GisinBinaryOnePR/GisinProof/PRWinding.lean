module
public import GisinProof.PRWire
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Intervals
@[expose] public section

open scoped BigOperators
namespace AllPartialPR
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unnecessarySimpa false
set_option maxHeartbeats 3000000

def edgeStep (a b : ℤ) : ℤ := if (b-a) % 8 = 1 then 1 else -1

theorem step_bound (a b : ℤ) :
    -1 ≤ edgeStep a b ∧ edgeStep a b ≤ 1 := by
  unfold edgeStep
  split <;> omega

theorem step_mod {a b : ℤ} (h : Adj8 a b) :
    (b-a-edgeStep a b) % 8 = 0 := by
  unfold Adj8 at h
  unfold edgeStep
  split <;> omega

theorem step_reverse {a b : ℤ} (h : Adj8 a b) :
    edgeStep b a = -edgeStep a b := by
  unfold Adj8 at h
  unfold edgeStep
  split <;> split <;> omega

theorem step_congr {a b a' b' : ℤ}
    (ha : (a'-a) % 8 = 0) (hb : (b'-b) % 8 = 0) :
    edgeStep a' b' = edgeStep a b := by
  have hm : (b'-a') % 8 = (b-a) % 8 := by omega
  simp only [edgeStep, hm]

theorem replace_inner {a u v b : ℤ}
    (hau : Adj8 a u) (hub : Adj8 u b)
    (hav : Adj8 a v) (hvb : Adj8 v b) :
    edgeStep a u + edgeStep u b = edgeStep a v + edgeStep v b := by
  have h1 := step_mod hau
  have h2 := step_mod hub
  have h3 := step_mod hav
  have h4 := step_mod hvb
  have b1 := step_bound a u
  have b2 := step_bound u b
  have b3 := step_bound a v
  have b4 := step_bound v b
  omega

def displacement (p : ℕ → ℤ) (n : ℕ) : ℤ :=
  ∑ i ∈ Finset.range n, edgeStep (p i) (p (i+1))

theorem disp_congr {p q : ℕ → ℤ} {n : ℕ}
    (h : ∀ i ≤ n, p i = q i) :
    displacement p n = displacement q n := by
  unfold displacement
  apply Finset.sum_congr rfl
  intro i hi
  have hi' := Finset.mem_range.mp hi
  rw [h i (by omega), h (i+1) (by omega)]

theorem disp_mod (p : ℕ → ℤ) (n : ℕ)
    (h : ∀ i < n, Adj8 (p i) (p (i+1))) :
    (p n - p 0 - displacement p n) % 8 = 0 := by
  induction n with
  | zero => simp [displacement]
  | succ n ih =>
    have h' := ih (fun i hi => h i (by omega))
    have hs := step_mod (h n (by omega))
    rw [displacement, Finset.sum_range_succ]
    change (p (n+1) - p 0 - (displacement p n + edgeStep (p n) (p (n+1)))) % 8 = 0
    omega

theorem adj_reverse {a b:ℤ} (h:Adj8 a b) : Adj8 b a := by
  unfold Adj8 at *
  omega

/-- Two paths with common endpoints and both cross edges at each level
    have equal displacement: relative two-step lifts telescope. -/
theorem paths_cross_equal {p q:ℕ→ℤ} {n:ℕ}
    (hp:∀ i<n,Adj8 (p i) (p (i+1)))
    (hq:∀ i<n,Adj8 (q i) (q (i+1)))
    (h1:∀ i<n,Adj8 (p i) (q (i+1)))
    (h2:∀ i<n,Adj8 (q i) (p (i+1)))
    (h0:p 0=q 0) (hn:p n=q n) :
    displacement p n=displacement q n := by
  let d (i:ℕ):ℤ:=if i<n then
    edgeStep (p i) (p (i+1))+edgeStep (p (i+1)) (q i) else 0
  have dd0 : d 0=0 := by
    by_cases hz:0<n
    · dsimp [d]
      rw [ite_eq_left hz,←h0]
      change edgeStep (p 0) (p 1)+edgeStep (p 1) (p 0)=0
      rw [step_reverse (show Adj8 (p 0) (p 1) from hp 0 hz)]
      exact add_neg_cancel _
    · simp [d,hz]
  have ddn : d n=0 := by simp [d]
  have da (i:ℕ)(hi:i<n) :
      d i = edgeStep (p i) (q (i+1))-edgeStep (q i) (q (i+1)) := by
    have hh:=replace_inner (hp i hi) (adj_reverse (h2 i hi))
      (h1 i hi) (adj_reverse (hq i hi))
    dsimp [d]
    rw [ite_eq_left hi,hh,step_reverse (hq i hi)]
    omega
  have db (i:ℕ)(hi:i<n) :
      d (i+1) = -edgeStep (p i) (p (i+1))+edgeStep (p i) (q (i+1)) := by
    by_cases hj:i+1<n
    · dsimp [d]
      rw [ite_eq_left hj]
      have hh:=replace_inner (hp (i+1) hj) (adj_reverse (h2 (i+1) hj))
        (adj_reverse (hp i hi)) (h1 i hi)
      rw [hh,step_reverse (hp i hi)]
    · have he:i+1=n:=by omega
      rw [he,ddn,←hn]
      omega
  have heq (i:ℕ)(hi:i<n) :
      edgeStep (p i) (p (i+1))-edgeStep (q i) (q (i+1))=d i-d (i+1):=by
    rw [da i hi,db i hi]
    omega
  have hh : displacement p n-displacement q n=0:=by
    unfold displacement
    rw [←Finset.sum_sub_distrib]
    calc
      _ = ∑ i∈Finset.range n, (d i-d (i+1)):=by
        apply Finset.sum_congr rfl
        intro i hi
        exact heq i (Finset.mem_range.mp hi)
      _ = _ := by
        rw [Finset.sum_range_sub',ddn,dd0]
        rfl
  omega

theorem disp_anti_mirror {p q : ℕ → ℤ} {n : ℕ}
    (hp : ∀ i < n, Adj8 (p i) (p (i+1)))
    (hm : ∀ i ≤ n, (q i - p (n-i) - 4) % 8 = 0) :
    displacement q n = -displacement p n := by
  unfold displacement
  calc
    _ = ∑ i ∈ Finset.range n, -edgeStep (p (n-1-i)) (p (n-1-i+1)) := by
      apply Finset.sum_congr rfl
      intro i hi
      have hin := Finset.mem_range.mp hi
      have e0 : n-i=n-1-i+1 := by omega
      have e1 : n-(i+1)=n-1-i := by omega
      have h0 := hm i (by omega)
      have h1 := hm (i+1) (by omega)
      rw [e0] at h0
      rw [e1] at h1
      have hs := step_congr
        (a := p (n-1-i+1)+4) (b := p (n-1-i)+4)
        (a' := q i) (b' := q (i+1))
        (by omega) (by omega)
      rw [hs]
      have ht (a b:ℤ):edgeStep (a+4) (b+4)=edgeStep a b:=by
        have e : (b+4)-(a+4)=b-a:=by omega
        simp only [edgeStep,e]
      rw [ht, step_reverse (hp (n-1-i) (by omega))]
    _ = _ := by
      rw [Finset.sum_neg_distrib]
      congr 1
      exact Finset.sum_range_reflect (fun i => edgeStep (p i) (p (i+1))) n

/-- A column path, with common poles at positions 0 and R+2. -/
def columnPath (R:ℕ) (g:ℕ→ℕ→ℤ) (south north:ℤ) (j i:ℕ):ℤ :=
  if i=0 then south else if i≤R+1 then g (i-1) j else north

theorem column_cross {R:ℕ}{g:ℕ→ℕ→ℤ}{south north:ℤ}{j k:ℕ}
    (hv:∀ r<R,Adj8 (g r j) (g (r+1) k))
    (hs:Adj8 south (g 0 k))
    (hn:Adj8 (g R j) north):
    ∀ i<R+2,Adj8 (columnPath R g south north j i)
      (columnPath R g south north k (i+1)) := by
  intro i hi
  by_cases h0:i=0
  · subst i
    simpa [columnPath] using hs
  by_cases hN:i=R+1
  · subst i
    simpa [columnPath,show R+1-1=R by omega,show ¬R+1+1≤R+1 by omega] using hn
  have hir:i-1<R:=by omega
  have hii:i-1+1=i:=by omega
  have hii2:i+1-1=i:=by omega
  simpa [columnPath,h0,show i≤R+1 by omega,
    show i+1≠0 by omega,show i+1≤R+1 by omega,hii,hii2] using hv (i-1) hir

theorem no_grid_winding (R C : ℕ) (g : ℕ → ℕ → ℤ) (south north : ℤ)
    (hv : ∀ r < R, ∀ j ≤ C, Adj8 (g r j) (g (r+1) j))
    (hd : ∀ r < R, ∀ j < C,
      Adj8 (g r j) (g (r+1) (j+1)) ∧ Adj8 (g r (j+1)) (g (r+1) j))
    (hs : ∀ j ≤ C, Adj8 south (g 0 j))
    (hn : ∀ j ≤ C, Adj8 (g R j) north)
    (ha : ∀ r ≤ R, (g r C - g (R-r) 0 - 4) % 8 = 0)
    (hp : (north-south-4) % 8 = 0) : False := by
  let p (j:ℕ):=columnPath R g south north j
  have pa : ∀ j≤C,∀ i<R+2,Adj8 (p j i) (p j (i+1)) := by
    intro j hj
    exact column_cross (fun r hr=>hv r hr j hj) (hs j hj) (hn j hj)
  have he : ∀ j<C,displacement (p j) (R+2)=displacement (p (j+1)) (R+2) := by
    intro j hj
    apply paths_cross_equal (pa j (by omega)) (pa (j+1) (by omega))
    · exact column_cross (fun r hr=>(hd r hr j hj).1)
        (hs (j+1) (by omega)) (hn j (by omega))
    · exact column_cross (fun r hr=>(hd r hr j hj).2)
        (hs j (by omega)) (hn (j+1) (by omega))
    · simp [p,columnPath]
    · simp [p,columnPath,show ¬R+2≤R+1 by omega]
  have hall : ∀ j≤C,displacement (p 0) (R+2)=displacement (p j) (R+2) := by
    intro j
    induction j with
    | zero => intro; rfl
    | succ j ih =>
      intro hj
      exact (ih (by omega)).trans (he j (by omega))
  have hmirror : ∀ i≤R+2,(p C i-p 0 (R+2-i)-4)%8=0 := by
    intro i hi
    by_cases h0:i=0
    · subst i
      simp [p,columnPath,show ¬R+2≤R+1 by omega]
      omega
    by_cases hN:i=R+2
    · subst i
      simpa [p,columnPath,show ¬R+2≤R+1 by omega] using hp
    have h1:i≤R+1:=by omega
    have hm0:R+2-i≠0:=by omega
    have hm1:R+2-i≤R+1:=by omega
    have hidx:R+2-i-1=R-(i-1):=by omega
    simpa [p,columnPath,h0,h1,hm0,hm1,hidx] using ha (i-1) (by omega)
  have hm:=disp_anti_mirror (pa 0 (by omega)) hmirror
  have heq:=hall C le_rfl
  have hD:displacement (p 0) (R+2)=0:=by omega
  have hf:=disp_mod (p 0) (R+2) (pa 0 (by omega))
  have p0:p 0 0=south:=by simp [p,columnPath]
  have pN:p 0 (R+2)=north:=by simp [p,columnPath,show ¬R+2≤R+1 by omega]
  rw [p0,pN,hD] at hf
  omega

#print axioms no_grid_winding
end AllPartialPR
