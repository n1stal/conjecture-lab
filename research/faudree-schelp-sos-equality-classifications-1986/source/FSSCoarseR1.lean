module
public import FSSCoarseGeometry
public import FSSEdgeClass
@[expose] public section
namespace FSS1986
open Finset
open scoped Classical

def r1Tail (k:ℕ) : Fin (k+1):=⟨k,by omega⟩

theorem r1_tail_subsingleton {k m:ℕ} {hk:0<k} :
    Subsingleton (CoarseV k m 1 hk (r1Tail k)) := by
  constructor
  intro u v
  have hv : ∀w:CoarseV k m 1 hk (r1Tail k),w.1.val=m*k := by
    intro w
    have he:=congrArg Fin.val w.property
    change (coarseIndex k m 1 hk w.1).val=k at he
    by_cases hh:w.1.val<m*k
    · rw [coarse_initial hh] at he
      have :=Nat.mod_lt w.1.val hk
      omega
    · rw [coarse_tail (by omega : m*k≤w.1.val)] at he
      omega
  apply Subtype.ext
  apply Fin.ext
  exact (hv u).trans (hv v).symm

theorem r1_tail_input_const {k m:ℕ} (hk:0<k) (hm:0<m)
    (x y:Input (CoarseV k m 1 hk) (coarseHead k m 1 hk hm)) :
    x (r1Tail k)=y (r1Tail k) := by
  funext v
  letI := r1_tail_subsingleton (m:=m) (hk:=hk)
  exact (v.property (Subsingleton.elim v.1 (coarseHead k m 1 hk hm (r1Tail k)))).elim

private theorem r1_nontail_lt {k:ℕ} {h:Fin (k+1)} (hh:h≠r1Tail k) : h.val<k := by
  by_contra! hbad
  apply hh
  apply Fin.ext
  change h.val=k
  omega

/-- Unique original k-run avoiding a non-tail residue in the r=1 grouping. -/
theorem r1_unique_avoiding_start {k m:ℕ} (hk:0<k) (hm:0<m)
    {h:Fin (k+1)} (hh:h≠r1Tail k) {s:Fin (m*k+1)}
    (havoid:∀v∈run s k,coarseIndex k m 1 hk v≠h) :
    s.val=lastBase k m+h.val+1 := by
  classical
  have hlt:=r1_nontail_lt hh
  have hB:=lastBase_add (k:=k) hm
  have hnot : h∉(run s k).image (coarseIndex k m 1 hk) := by
    intro hm'
    obtain ⟨v,hv,he⟩:=mem_image.mp hm'
    exact havoid v hv he
  have hlast:lastBase k m≤s.val := by
    by_contra! hearly
    rw [coarse_early_run_image (hk:=hk) hm hearly] at hnot
    exact hnot (mem_zero_run.mpr hlt)
  rw [coarse_last_run_image (hk:=hk) hm hlast,
    almost_all_run (rfl : k+1=k+1)] at hnot
  have he : h=cyc (coarseIndex k m 1 hk s) k := by simpa using hnot
  have hnext : cyc h 1=coarseIndex k m 1 hk s := by
    rw [he,cyc_add,cyc_full]
  have hval:=congrArg Fin.val hnext
  change (h.val+1)%(k+1)=(coarseIndex k m 1 hk s).val at hval
  rw [Nat.mod_eq_of_lt (by omega : h.val+1<k+1),
    coarse_last (hk:=hk) hm hlast] at hval
  omega

/-- Exact fixed coordinate forced by an agreeing fine run that avoids one
non-tail residue group. This is the literal hypothesis for the r1 factor lemma. -/
theorem r1_fine_marker {k m:ℕ} (hk:0<k) (hm:0<m)
    {A:Finset (Fin (m*k+1)→Bool)} (hA:CubeAgree k A) :
    ∀ h:Fin (k+1),h≠r1Tail k → ∀i:Fin (k+1),i≠h →
      ∃v:CoarseV k m 1 hk i,∀u∈coarseFamily hk A,∀w∈coarseFamily hk A,
        (∀z:CoarseV k m 1 hk h,u h z≠w h z)→u i v=w i v := by
  classical
  intro h hh i hi
  have hlt:=r1_nontail_lt hh
  have hB:=lastBase_add (k:=k) hm
  let s:Fin (m*k+1):=⟨lastBase k m+h.val+1,by omega⟩
  have hlast:lastBase k m≤s.val := by dsimp [s]; omega
  have hcolor : coarseIndex k m 1 hk s=cyc h 1 := by
    apply Fin.ext
    rw [coarse_last (hk:=hk) hm hlast]
    change lastBase k m+h.val+1-lastBase k m=(h.val+1)%(k+1)
    rw [Nat.mod_eq_of_lt (by omega : h.val+1<k+1)]
    omega
  have himage : (run s k).image (coarseIndex k m 1 hk)=univ.erase h := by
    rw [coarse_last_run_image (hk:=hk) hm hlast,hcolor,
      almost_all_run_omit (rfl : k+1=k+1)]
  have hiImg : i∈(run s k).image (coarseIndex k m 1 hk) := by rw [himage]; simp [hi]
  obtain ⟨v,hv,he⟩:=mem_image.mp hiImg
  refine ⟨⟨v,he⟩,?_⟩
  intro u hu w hw hbad
  obtain ⟨x,hx,rfl⟩:=mem_map.mp hu
  obtain ⟨y,hy,rfl⟩:=mem_map.mp hw
  obtain ⟨t,ht⟩:=hA x hx y hy
  have ha : ∀z∈run t k,coarseIndex k m 1 hk z≠h := by
    intro z hz hz'
    exact hbad ⟨z,hz'⟩ (ht z hz)
  have hts := r1_unique_avoiding_start hk hm hh ha
  have heq : t=s := Fin.ext hts
  exact ht v (by simpa [heq] using hv)

end FSS1986
