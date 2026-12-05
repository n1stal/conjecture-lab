module
public import SSOscBase

@[expose] public section
namespace SSGraphIntersections
open Finset
open scoped Classical

/-- Three explicit consecutive collections of edges: a cycle on the first
12b vertices, its antipodal matching, and a path on the last 12b vertices. -/
def oscMarkerChain {b : ℕ} (i : Fin (12*b-1)) : Edge (24*b) :=
  (⟨i.val,by have:=i.isLt; omega⟩,⟨i.val+1,by have:=i.isLt; omega⟩)

def oscMarkerWrap (b : ℕ) (hb : 0<b) : Edge (24*b) :=
  (⟨0,by omega⟩,⟨12*b-1,by omega⟩)

def oscMarkerOpp {b : ℕ} (i : Fin (6*b)) : Edge (24*b) :=
  (⟨i.val,by have:=i.isLt;omega⟩,⟨i.val+6*b,by have:=i.isLt;omega⟩)

def oscMarker (b : ℕ) (hb : 0<b) : Graph (24*b) :=
  (univ.image (oscMarkerChain (b:=b))) ∪ {oscMarkerWrap b hb} ∪
    (univ.image (oscMarkerOpp (b:=b)))

def oscPathChain {b : ℕ} (i : Fin (12*b-1)) : Edge (24*b) :=
  (⟨12*b+i.val,by have:=i.isLt;omega⟩,⟨12*b+i.val+1,by have:=i.isLt;omega⟩)

def oscPath (b : ℕ) : Graph (24*b) :=
  univ.image (oscPathChain (b:=b))

/-- Six separated intervals of b vertices in the payload, none touching
either endpoint. Each of the three chord slots chooses one endpoint in
each of its two opposite intervals. -/
def oscChord {b : ℕ} (s : Fin 3) (p : Fin b × Fin b) : Edge (24*b) :=
  (⟨12*b+1+2*s.val*b+p.1.val,by
      have h:=s.isLt
      have hp:=p.1.isLt
      have hh : s.val*b≤2*b := Nat.mul_le_mul_right _ (show s.val≤2 by omega)
      simp only [Nat.mul_assoc]
      omega⟩,
   ⟨12*b+1+2*(s.val+3)*b+p.2.val,by
      have h:=s.isLt
      have hp:=p.2.isLt
      have hh : (s.val+3)*b≤5*b := Nat.mul_le_mul_right _ (show s.val+3≤5 by omega)
      simp only [Nat.mul_assoc]
      omega⟩)

abbrev OscChoice (b : ℕ) := Fin 3 → Fin b × Fin b

def oscChords {b : ℕ} (I : Finset (Fin 3)) (c : OscChoice b) : Graph (24*b) :=
  I.image (fun s=>oscChord s (c s))

def oscRow {b : ℕ} (hb : 0<b) (c : OscChoice b) : Graph (24*b) :=
  oscMarker b hb ∪ oscPath b ∪ oscChords univ c

lemma mem_oscMarker {b : ℕ} {hb : 0<b} {e : Edge (24*b)} :
    e∈oscMarker b hb ↔ e.1.val<e.2.val ∧ e.2.val<12*b ∧
      (e.1.val+1=e.2.val ∨ (e.1.val=0 ∧ e.2.val+1=12*b) ∨
        e.1.val+6*b=e.2.val) := by
  constructor
  · intro he
    rcases mem_union.mp he with he|he
    · rcases mem_union.mp he with he|he
      · obtain ⟨i,_,rfl⟩:=mem_image.mp he
        have hi:=i.isLt
        simp only [oscMarkerChain]
        exact ⟨by omega,by omega,Or.inl trivial⟩
      · have hh:=mem_singleton.mp he
        rw [hh]
        simp only [oscMarkerWrap]
        exact ⟨by omega,by omega,Or.inr (Or.inl ⟨trivial,by omega⟩)⟩
    · obtain ⟨i,_,rfl⟩:=mem_image.mp he
      have hi:=i.isLt
      simp only [oscMarkerOpp]
      exact ⟨by omega,by omega,Or.inr (Or.inr trivial)⟩
  · rintro ⟨hel,heu,h⟩
    rcases h with h|⟨h₀,h₁⟩|h
    · let i : Fin (12*b-1):=⟨e.1.val,by omega⟩
      exact mem_union_left _ (mem_union_left _ (mem_image.mpr
        ⟨i,mem_univ _,Prod.ext rfl (Fin.ext h)⟩))
    · exact mem_union_left _ (mem_union_right _ (mem_singleton.mpr
        (Prod.ext (Fin.ext h₀) (Fin.ext (by change e.2.val=12*b-1;omega)))))
    · let i : Fin (6*b):=⟨e.1.val,by omega⟩
      exact mem_union_right _ (mem_image.mpr
        ⟨i,mem_univ _,Prod.ext rfl (Fin.ext h)⟩)

lemma mem_oscPath {b : ℕ} {e : Edge (24*b)} :
    e∈oscPath b ↔ 12*b≤e.1.val ∧ e.1.val+1=e.2.val := by
  constructor
  · intro he
    obtain ⟨i,_,rfl⟩:=mem_image.mp he
    simp only [oscPathChain]
    exact ⟨by omega,trivial⟩
  · rintro ⟨h₀,h₁⟩
    have he:=e.2.isLt
    let i : Fin (12*b-1):=⟨e.1.val-12*b,by omega⟩
    exact mem_image.mpr ⟨i,mem_univ _,Prod.ext
      (Fin.ext (by simp only [oscPathChain,i];omega))
      (Fin.ext (by simp only [oscPathChain,i];omega))⟩

lemma oscMarker_valid {b : ℕ} (hb : 0<b) : Valid (oscMarker b hb) :=
  fun _ he=>(mem_oscMarker.mp he).1

lemma oscPath_valid (b : ℕ) : Valid (oscPath b) := by
  intro e he
  have h:=(mem_oscPath.mp he).2
  change e.1.val<e.2.val
  omega

lemma oscChord_bounds {b:ℕ} (s:Fin 3) (p:Fin b×Fin b) :
    12*b<(oscChord s p).1.val ∧ (oscChord s p).2.val+1≤24*b ∧
    (oscChord s p).1.val+1<(oscChord s p).2.val := by
  have hs:=s.isLt
  have hp:=p.1.isLt
  have hq:=p.2.isLt
  have hcap : s.val*b≤2*b := Nat.mul_le_mul_right _ (show s.val≤2 by omega)
  have hcap₂ : (s.val+3)*b≤5*b := Nat.mul_le_mul_right b (show s.val+3≤5 by omega)
  have hcap₃ : 3*b≤(s.val+3)*b := Nat.mul_le_mul_right b (show 3≤s.val+3 by omega)
  have hpos:0<b:=by omega
  simp only [oscChord,Nat.mul_assoc]
  omega

/-- Any equality of left endpoints, or equality of right endpoints, forces
the same slot. Left and right endpoint regions are disjoint. -/
lemma oscChord_left_bounds {b : ℕ} (s : Fin 3) (p : Fin b×Fin b) :
    12*b+1+2*(s.val*b)≤(oscChord s p).1.val ∧
      (oscChord s p).1.val<12*b+1+2*(s.val*b)+b := by
  have hp:=p.1.isLt
  simp only [oscChord,Nat.mul_assoc]
  omega

lemma oscChord_right_bounds {b : ℕ} (s : Fin 3) (p : Fin b×Fin b) :
    12*b+1+2*((s.val+3)*b)≤(oscChord s p).2.val ∧
      (oscChord s p).2.val<12*b+1+2*((s.val+3)*b)+b := by
  have hp:=p.2.isLt
  simp only [oscChord,Nat.mul_assoc]
  omega

lemma oscChord_left_slot {b : ℕ} {s t : Fin 3} {p q : Fin b×Fin b}
    (h : (oscChord s p).1=(oscChord t q).1) : s=t := by
  have hs := oscChord_left_bounds s p
  have ht := oscChord_left_bounds t q
  have he:=congrArg Fin.val h
  apply Fin.ext
  by_contra hne
  rcases lt_or_gt_of_ne hne with hl|hr
  · have hmul:=Nat.mul_le_mul_right b (show s.val+1≤t.val from hl)
    rw [Nat.add_mul] at hmul
    omega
  · have hmul:=Nat.mul_le_mul_right b (show t.val+1≤s.val from hr)
    rw [Nat.add_mul] at hmul
    omega

lemma oscChord_right_slot {b : ℕ} {s t : Fin 3} {p q : Fin b×Fin b}
    (h:(oscChord s p).2=(oscChord t q).2) : s=t := by
  have hs:=oscChord_right_bounds s p
  have ht:=oscChord_right_bounds t q
  have he:=congrArg Fin.val h
  apply Fin.ext
  by_contra hne
  rcases lt_or_gt_of_ne hne with hl|hr
  · have hmul:=Nat.mul_le_mul_right b (show s.val+3+1≤t.val+3 by omega)
    rw [Nat.add_mul] at hmul
    omega
  · have hmul:=Nat.mul_le_mul_right b (show t.val+3+1≤s.val+3 by omega)
    rw [Nat.add_mul] at hmul
    omega

lemma oscChord_cross_ne {b : ℕ} (s t : Fin 3) (p q : Fin b×Fin b) :
    (oscChord s p).1≠(oscChord t q).2 := by
  intro h
  have he:=congrArg Fin.val h
  have ha:=oscChord_left_bounds s p
  have hb:=oscChord_right_bounds t q
  have hm:=Nat.mul_le_mul_right b (show s.val+1≤t.val+3 by
    have hs:=s.isLt
    omega)
  rw [Nat.add_mul] at hm
  omega

lemma oscChord_inj {b : ℕ} {s t : Fin 3} {p q : Fin b×Fin b}
    (h : oscChord s p=oscChord t q) : s=t ∧ p=q := by
  have h₀:=congrArg Prod.fst h
  have h₁:=congrArg Prod.snd h
  have hs:=oscChord_left_slot h₀
  subst t
  refine ⟨rfl,Prod.ext (Fin.ext ?_) (Fin.ext ?_)⟩
  · have he:=congrArg Fin.val h₀
    simp only [oscChord] at he
    omega
  · have he:=congrArg Fin.val h₁
    simp only [oscChord] at he
    omega

lemma oscChords_card {b : ℕ} (I : Finset (Fin 3)) (c : OscChoice b) :
    (oscChords I c).card=I.card :=
  card_image_of_injective _ (fun _ _ h=>(oscChord_inj h).1)

lemma oscChords_valid {b : ℕ} (I : Finset (Fin 3)) (c : OscChoice b) :
    Valid (oscChords I c) := by
  intro e he
  obtain ⟨s,_,rfl⟩:=mem_image.mp he
  have hh:=(oscChord_bounds s (c s)).2.2
  change (oscChord s (c s)).1.val<(oscChord s (c s)).2.val
  omega

lemma oscPath_marker_disjoint {b : ℕ} (hb : 0<b) :
    Disjoint (oscMarker b hb) (oscPath b) := by
  apply Finset.disjoint_left.mpr
  intro e hm hp
  have h₀:=mem_oscMarker.mp hm
  have h₁:=mem_oscPath.mp hp
  omega

lemma oscChords_base_disjoint {b : ℕ} (hb : 0<b) (I : Finset (Fin 3)) (c : OscChoice b) :
    Disjoint (oscMarker b hb∪oscPath b) (oscChords I c) := by
  apply Finset.disjoint_left.mpr
  intro e he hc
  obtain ⟨s,_,rfl⟩:=mem_image.mp hc
  have hd:=oscChord_bounds s (c s)
  rcases mem_union.mp he with hm|hp
  · have hh:=mem_oscMarker.mp hm
    omega
  · have hh:=mem_oscPath.mp hp
    omega

lemma oscMarker_card {b : ℕ} (hb : 0<b) : (oscMarker b hb).card=18*b := by
  classical
  have hchain : (univ.image (oscMarkerChain (b:=b))).card=12*b-1 := by
    rw [Finset.card_image_of_injective]
    · simp
    · intro i j h
      apply Fin.ext
      exact congrArg (fun e : Edge (24*b)=>e.1.val) h
  have hopp : (univ.image (oscMarkerOpp (b:=b))).card=6*b := by
    rw [Finset.card_image_of_injective]
    · simp
    · intro i j h
      apply Fin.ext
      exact congrArg (fun e : Edge (24*b)=>e.1.val) h
  have hd₀ : Disjoint (univ.image (oscMarkerChain (b:=b))) {oscMarkerWrap b hb} := by
    apply Finset.disjoint_left.mpr
    intro e he hw
    obtain ⟨i,_,rfl⟩:=mem_image.mp he
    have h:=mem_singleton.mp hw
    have h₀:=congrArg (fun e : Edge (24*b)=>e.1.val) h
    have h₁:=congrArg (fun e : Edge (24*b)=>e.2.val) h
    simp only [oscMarkerChain,oscMarkerWrap] at h₀ h₁
    omega
  have hd₁ : Disjoint ((univ.image (oscMarkerChain (b:=b)))∪{oscMarkerWrap b hb})
      (univ.image (oscMarkerOpp (b:=b))) := by
    apply Finset.disjoint_left.mpr
    intro e he ho
    obtain ⟨i,_,rfl⟩:=mem_image.mp ho
    rcases mem_union.mp he with he|he
    · obtain ⟨j,_,h⟩:=mem_image.mp he
      have h₀:=congrArg (fun e : Edge (24*b)=>e.1.val) h
      have h₁:=congrArg (fun e : Edge (24*b)=>e.2.val) h
      simp only [oscMarkerChain,oscMarkerOpp] at h₀ h₁
      omega
    · have h:=mem_singleton.mp he
      have h₀:=congrArg (fun e : Edge (24*b)=>e.1.val) h
      have h₁:=congrArg (fun e : Edge (24*b)=>e.2.val) h
      simp only [oscMarkerOpp,oscMarkerWrap] at h₀ h₁
      omega
  unfold oscMarker
  rw [Finset.card_union_of_disjoint hd₁,Finset.card_union_of_disjoint hd₀,hchain,hopp,card_singleton]
  omega

lemma oscPath_card (b : ℕ) : (oscPath b).card=12*b-1 := by
  unfold oscPath
  rw [Finset.card_image_of_injective]
  · simp
  · intro i j h
    apply Fin.ext
    have he:=congrArg (fun e : Edge (24*b)=>e.1.val) h
    simp only [oscPathChain] at he
    omega

end SSGraphIntersections
