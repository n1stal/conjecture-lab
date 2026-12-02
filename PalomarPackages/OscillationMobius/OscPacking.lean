module
public import OscWordAppend
@[expose] public section
namespace Oscillation

/-- Ordered, separated runs in a path, with the required phase on all runs of length ≥3. -/
def PackedAt (p start n:ℕ) : List Block→Prop
  | [] => True
  | b::bs => ∃ i, start≤i ∧ i+b.size≤n ∧
      (b.size≤2 ∨ b.phase=(p+i)%2) ∧ PackedAt p (i+b.size+1) n bs

theorem packed_mono {p a b n m:ℕ} {w:List Block}
    (ha:a≤b) (hn:n≤m) (h:PackedAt p b n w) : PackedAt p a m w := by
  induction w generalizing a b with
  | nil => trivial
  | cons c w ih =>
    obtain ⟨i,hi,hs,hp,ht⟩:=h
    exact ⟨i,by omega,by omega,hp,ih le_rfl ht⟩

theorem packed_shift (p s a n:ℕ) (w:List Block) :
    PackedAt ((p+s)%2) a n w ↔ PackedAt p (s+a) (s+n) w := by
  induction w generalizing a with
  | nil => rfl
  | cons b bs ih =>
    constructor
    · rintro ⟨i,hi,hs,hp,ht⟩
      refine ⟨s+i,by omega,by omega,?_,?_⟩
      · rcases hp with h|h
        · exact Or.inl h
        · exact Or.inr (by omega)
      · have h := (ih (i+b.size+1)).mp ht
        have he : s+(i+b.size+1)=s+i+b.size+1 := by omega
        rwa [he] at h
    · rintro ⟨i,hi,hs,hp,ht⟩
      refine ⟨i-s,by omega,by omega,?_,?_⟩
      · rcases hp with h|h
        · exact Or.inl h
        · exact Or.inr (by omega)
      · apply (ih (i-s+b.size+1)).mpr
        have he : s+(i-s+b.size+1)=i+b.size+1 := by omega
        rwa [he]

theorem packed_append {p a j n:ℕ} {u v:List Block}
    (ha:a≤j+1) (hj:j<n) (hu:PackedAt p a j u) (hv:PackedAt p (j+1) n v) :
    PackedAt p a n (u++v) := by
  induction u generalizing a with
  | nil => exact packed_mono ha le_rfl hv
  | cons c u ih =>
    obtain ⟨i,hi,hs,hp,ht⟩:=hu
    exact ⟨i,hi,by omega,hp,ih (by omega) ht⟩

theorem canonical_packed {n p:ℕ} (hp:p<2) : PackedAt p 0 n (canonical n p) := by
  unfold canonical
  split
  · trivial
  · refine ⟨0,by omega,by simp,?_,trivial⟩
    change n≤2 ∨ (if n≤2 then 0 else p)=(p+0)%2
    by_cases h:n≤2
    · exact Or.inl h
    · exact Or.inr (by rw [ite_eq_right h]; omega)


theorem canonical_small {n p q:ℕ} (hn:n≤2) : canonical n p=canonical n q := by
  simp [canonical,hn]

theorem canonical_split_phase {n p j:ℕ} (hj:j<n) :
    splitBlock ⟨n,if n≤2 then 0 else p⟩ j =
      canonical j p ++ canonical (n-j-1) ((p+j+1)%2) := by
  unfold splitBlock
  by_cases hn:n≤2
  · simp only [ite_eq_left hn]
    rw [canonical_small (p:=0) (q:=p) (by omega : j≤2)]
    rw [canonical_small (p:=((0+j+1)%2)) (q:=((p+j+1)%2)) (by omega : n-j-1≤2)]
  · simp [hn]

theorem canonical_child_iff {n p:ℕ} {w:List Block} :
    w∈wordChildren (canonical n p) ↔
      ∃ j<n,w=canonical j p ++ canonical (n-j-1) ((p+j+1)%2) := by
  by_cases hn:n=0
  · subst n; simp [canonical,wordChildren]
  · simp only [canonical,ite_eq_right hn,wordChildren,List.map_nil,List.append_nil,List.mem_map,List.mem_range]
    constructor
    · rintro ⟨j,hj,he⟩
      exact ⟨j,hj,he.symm.trans (canonical_split_phase hj)⟩
    · rintro ⟨j,hj,he⟩
      exact ⟨j,hj,(canonical_split_phase hj).trans he.symm⟩

theorem wordOccurs_packed_aux (n:ℕ) :
    ∀ p w, p<2 → WordOccurs w (canonical n p) → PackedAt p 0 n w := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro p w hp h
    cases h with
    | refl => exact canonical_packed hp
    | step hr hw =>
      obtain ⟨j,hj,he⟩ := canonical_child_iff.mp hr
      obtain ⟨u,v,huv,hu,hv⟩ := wordOccurs_split hw _ _ he
      have h1:=ih j hj p u hp hu
      have h2:=ih (n-j-1) (by omega) ((p+j+1)%2) v (by omega) hv
      have hshift := (packed_shift p (j+1) 0 (n-j-1) v).mp (by simpa [Nat.add_assoc] using h2)
      have he2:j+1+(n-j-1)=n := by omega
      rw [he2] at hshift
      rw [huv]
      exact packed_append (by omega) hj h1 (by simpa using hshift)

theorem wordOccurs_packed {n p:ℕ} {w:List Block} (hp:p<2) (h:WordOccurs w (canonical n p)) :
    PackedAt p 0 n w := wordOccurs_packed_aux n p w hp h

theorem packed_nil_of_start {p start n:ℕ} {w:List Block} (hv:∀ b∈w,b.Valid)
    (h:PackedAt p start n w) (hn:n≤start) : w=[] := by
  cases w with
  | nil => rfl
  | cons b bs =>
    have hb := (hv b (by simp)).1
    obtain ⟨i,hi,hs,_,_⟩:=h
    omega

theorem canonical_of_block {b:Block} (hb:b.Valid) {p:ℕ} (_hp:p<2)
    (h:b.size≤2 ∨ b.phase=p) : canonical b.size p=[b] := by
  have hne : b.size≠0 := by have := hb.1; omega
  unfold canonical
  rw [ite_eq_right hne]
  by_cases hsmall:b.size≤2
  · rw [ite_eq_left hsmall]
    have hh := hb.2.2 hsmall
    cases b; simp_all
  · rw [ite_eq_right hsmall]
    have hh := h.resolve_left hsmall
    cases b; simp_all

theorem packed_wordOccurs_aux (n:ℕ) :
    ∀ p w, p<2 → (∀ b∈w,b.Valid) → PackedAt p 0 n w →
      WordOccurs w (canonical n p) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro p w hp hv h
    cases w with
    | nil => exact empty_occurs _ (canonical_valid hp)
    | cons b w =>
      have hb:=hv b (by simp)
      have hw:∀ c∈w,c.Valid:=fun c hc=>hv c (by simp [hc])
      obtain ⟨i,hi,hs,hphase,ht⟩:=h
      by_cases hi0:i=0
      · subst i
        have hphase' : b.size≤2 ∨ b.phase=p := by
          rcases hphase with h|h
          · exact Or.inl h
          · exact Or.inr (by omega)
        have hcanon:=canonical_of_block hb hp hphase'
        by_cases he:b.size=n
        · have hw0 : w=[] := packed_nil_of_start hw ht (by omega)
          subst w
          rw [←he,hcanon]
          exact .refl
        · have hlt:b.size<n:=by omega
          have hstep:=(canonical_child_iff (p:=p) (n:=n)).mpr ⟨b.size,hlt,rfl⟩
          apply WordOccurs.step hstep
          rw [hcanon]
          have hshift := (packed_shift p (b.size+1) 0 (n-b.size-1) w).mpr (by
            have he':b.size+1+(n-b.size-1)=n := by omega
            rw [he']
            simpa [Nat.add_assoc] using ht)
          have hrec := ih (n-b.size-1) (by omega) ((p+b.size+1)%2) w (by omega) hw (by simpa [Nat.add_assoc] using hshift)
          exact wordOccurs_append (a:=[b]) (a':=[b]) .refl hrec
      · have hlt:0<n := by have:=hb.1; omega
        have hstep:=(canonical_child_iff (p:=p) (n:=n)).mpr ⟨0,hlt,rfl⟩
        apply WordOccurs.step hstep
        simp only [canonical,Nat.sub_zero,Nat.add_zero]
        have hh : PackedAt p 1 n (b::w) := ⟨i,by omega,hs,hphase,ht⟩
        have hshift := (packed_shift p 1 0 (n-1) (b::w)).mpr (by
          have he:1+(n-1)=n:=by omega
          rw [he]
          simpa using hh)
        exact ih (n-1) (by omega) ((p+1)%2) (b::w) (by omega) hv hshift

theorem exact_packing {n p:ℕ} {w:List Block} (hp:p<2) (hv:∀ b∈w,b.Valid) :
    WordOccurs w (canonical n p) ↔ PackedAt p 0 n w :=
  ⟨wordOccurs_packed hp,packed_wordOccurs_aux n p w hp hv⟩

#print axioms exact_packing
#print axioms packed_shift
#print axioms packed_append
#print axioms canonical_packed
end Oscillation
