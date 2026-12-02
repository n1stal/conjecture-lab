module
public import OscCandidate
@[expose] public section
namespace Oscillation
open scoped BigOperators

def flipBlock (b:Block) : Block := ⟨b.size,if b.size≤2 then 0 else (b.phase+1)%2⟩
def flipWord (w:List Block) : List Block := w.map flipBlock

theorem flip_valid {b:Block} (hb:b.Valid) : (flipBlock b).Valid := by
  refine ⟨hb.1,?_,?_⟩
  · change (if b.size≤2 then 0 else (b.phase+1)%2)<2
    split_ifs <;> omega
  · intro h
    change (if b.size≤2 then 0 else (b.phase+1)%2)=0
    exact ite_eq_left h

theorem flip_inv {b:Block} (hb:b.Valid) : flipBlock (flipBlock b)=b := by
  have hs: (flipBlock b).size=b.size := rfl
  have hphase : (flipBlock (flipBlock b)).phase=b.phase := by
    change (if b.size≤2 then 0 else ((if b.size≤2 then 0 else (b.phase+1)%2)+1)%2)=b.phase
    by_cases h:b.size≤2
    · simp [h,hb.2.2 h]
    · simp [h]; have:=hb.2.1; omega
  cases b
  simp_all [flipBlock]

theorem flipWord_valid {w:List Block} (hw:∀ b∈w,b.Valid) :
    ∀ b∈flipWord w,b.Valid := by
  intro b hb
  obtain ⟨c,hc,rfl⟩:=List.mem_map.mp hb
  exact flip_valid (hw c hc)

theorem flipWord_inv {w:List Block} (hw:∀ b∈w,b.Valid) : flipWord (flipWord w)=w := by
  unfold flipWord
  rw [List.map_map]
  calc
    _ = w.map id := List.map_congr_left (fun b hb=>flip_inv (hw b hb))
    _=w := List.map_id _

theorem flipWord_size (w:List Block) : sizeSum (flipWord w)=sizeSum w := by
  induction w with
  | nil => rfl
  | cons b w ih =>
    change b.size+sizeSum (flipWord w)=b.size+sizeSum w
    rw [ih]

theorem flip_canonical (n p:ℕ) : flipWord (canonical n p)=canonical n ((p+1)%2) := by
  by_cases h:n=0
  · simp [canonical,h,flipWord]
  · by_cases hs:n≤2 <;> simp [canonical,h,hs,flipWord,flipBlock]

theorem flip_split {b:Block} (_hb:b.Valid) {j:ℕ} (hj:j<b.size) :
    flipWord (splitBlock b j)=splitBlock (flipBlock b) j := by
  unfold flipWord splitBlock
  rw [List.map_append]
  change flipWord (canonical j b.phase) ++ flipWord (canonical (b.size-j-1) ((b.phase+j+1)%2)) = _
  rw [flip_canonical,flip_canonical]
  change canonical j ((b.phase+1)%2) ++ canonical (b.size-j-1) (((b.phase+j+1)%2+1)%2) =
    canonical j (if b.size≤2 then 0 else (b.phase+1)%2) ++
      canonical (b.size-j-1) (((if b.size≤2 then 0 else (b.phase+1)%2)+j+1)%2)
  by_cases h:b.size≤2
  · rw [ite_eq_left h]
    rw [canonical_small (p:=((b.phase+1)%2)) (q:=0) (by omega : j≤2)]
    rw [canonical_small (p:=(((b.phase+j+1)%2+1)%2)) (q:=((0+j+1)%2)) (by omega : b.size-j-1≤2)]
  · rw [ite_eq_right h]
    have he : ((b.phase+j+1)%2+1)%2=(((b.phase+1)%2)+j+1)%2 := by omega
    rw [he]

theorem flipChild {w v:List Block} (hw:∀ b∈w,b.Valid) (h:v∈wordChildren w) :
    flipWord v∈wordChildren (flipWord w) := by
  induction w generalizing v with
  | nil => simp [wordChildren] at h
  | cons b w ih =>
    simp only [wordChildren,List.mem_append,List.mem_map,List.mem_range] at h
    rcases h with ⟨j,hj,rfl⟩|⟨v,hv,rfl⟩
    · simp only [flipWord,List.map_cons,List.map_append,wordChildren,List.mem_append,List.mem_map,List.mem_range]
      refine Or.inl ⟨j,hj,?_⟩
      change splitBlock (flipBlock b) j ++ flipWord w = flipWord (splitBlock b j) ++ flipWord w
      rw [flip_split (hw b (by simp)) hj]
    · simp only [flipWord,List.map_cons,wordChildren,List.mem_append,List.mem_map,List.mem_range]
      exact Or.inr ⟨flipWord v,ih (fun c hc=>hw c (by simp [hc])) hv,rfl⟩

theorem flipOccurs {w v:List Block} (hw:∀ b∈w,b.Valid) (h:WordOccurs v w) :
    WordOccurs (flipWord v) (flipWord w) := by
  induction h with
  | refl => exact .refl
  | step hr _ ih =>
    exact .step (flipChild hw hr) (ih (wordChild_valid hw hr))

theorem flipOccurs_iff {w v:List Block} (hw:∀ b∈w,b.Valid) (hv:∀ b∈v,b.Valid) :
    WordOccurs (flipWord v) (flipWord w) ↔ WordOccurs v w := by
  constructor
  · intro h
    have hh:=flipOccurs (flipWord_valid hw) h
    rwa [flipWord_inv hv,flipWord_inv hw] at hh
  · exact flipOccurs hw

def wordDownAux : ℕ→List Block→Finset (List Block)
  | 0,w => {w}
  | n+1,w => insert w ((wordChildren w).toFinset.biUnion (wordDownAux n))

def wordDown (w:List Block) : Finset (List Block) := wordDownAux (sizeSum w) w

theorem wordDownAux_spec {n:ℕ} {w v:List Block} (hn:sizeSum w≤n) :
    v∈wordDownAux n w ↔ WordOccurs v w := by
  induction n generalizing w with
  | zero =>
    simp only [wordDownAux,Finset.mem_singleton]
    constructor
    · rintro rfl; exact .refl
    · intro h
      exact (wordOccurs_size h).2 (by have :=(wordOccurs_size h).1; omega)
  | succ n ih =>
    simp only [wordDownAux,Finset.mem_insert,Finset.mem_biUnion,List.mem_toFinset]
    constructor
    · rintro (rfl|⟨r,hr,hq⟩)
      · exact .refl
      · exact .step hr ((ih (w:=r) (by have:=wordChild_size hr; omega)).mp hq)
    · intro h
      cases h with
      | refl => exact Or.inl rfl
      | step hr hq => exact Or.inr ⟨_,hr,(ih (by have:=wordChild_size hr; omega)).mpr hq⟩

theorem wordDown_spec {w v:List Block} : v∈wordDown w ↔ WordOccurs v w := wordDownAux_spec le_rfl

theorem word_mu_sum (w:List Block) (hw:∀ b∈w,b.Valid) :
    ∑ v∈wordDown w,mu (decode v)=base (decode w) := by
  have he : (wordDown w).image decode=downset (decode w) := by
    ext q
    simp only [Finset.mem_image,wordDown_spec,mem_downset]
    constructor
    · rintro ⟨v,hv,rfl⟩; exact wordOccurs_decode hw hv
    · intro h
      obtain ⟨v,hv,he⟩:=occurs_decode_word hw h
      exact ⟨v,hv,he⟩
  have hsum := mu_sum (decode w)
  rw [←he,Finset.sum_image] at hsum
  · exact hsum
  · intro a ha b hb hab
    exact decode_injective (wordOccurs_valid hw (wordDown_spec.mp ha))
      (wordOccurs_valid hw (wordDown_spec.mp hb)) hab

theorem wordDown_flip (w:List Block) (hw:∀ b∈w,b.Valid) :
    (wordDown w).image flipWord=wordDown (flipWord w) := by
  ext q
  simp only [Finset.mem_image,wordDown_spec]
  constructor
  · rintro ⟨v,hv,rfl⟩
    exact flipOccurs hw hv
  · intro h
    have hq:=wordOccurs_valid (flipWord_valid hw) h
    refine ⟨flipWord q,?_,flipWord_inv hq⟩
    have hh:=flipOccurs (flipWord_valid hw) h
    rwa [flipWord_inv hw] at hh

theorem mu_flip_aux (n:ℕ) :
    ∀ w, sizeSum w≤n→(∀ b∈w,b.Valid) → mu (decode (flipWord w))=mu (decode w) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro w hn hw
    have hsum := word_mu_sum w hw
    have hflip := word_mu_sum (flipWord w) (flipWord_valid hw)
    rw [←wordDown_flip w hw,Finset.sum_image] at hflip
    swap
    · intro a ha b hb hab
      have hA:=wordOccurs_valid hw (wordDown_spec.mp ha)
      have hB:=wordOccurs_valid hw (wordDown_spec.mp hb)
      have he:=congrArg flipWord hab
      rwa [flipWord_inv hA,flipWord_inv hB] at he
    have hbase:base (decode (flipWord w))=base (decode w):=by
      simp [base,decode_length,flipWord_size]
    rw [hbase] at hflip
    have hmem:w∈wordDown w:=wordDown_spec.mpr .refl
    have hsm : ∑ v∈(wordDown w).erase w,mu (decode (flipWord v)) =
        ∑ v∈(wordDown w).erase w,mu (decode v) := by
      apply Finset.sum_congr rfl
      intro v hv
      have ho:=wordDown_spec.mp (Finset.mem_erase.mp hv).2
      have hsize:=wordOccurs_size ho
      have hlt:sizeSum v<sizeSum w:=by
        by_contra hn'
        exact (Finset.mem_erase.mp hv).1 (hsize.2 (by omega))
      exact ih (sizeSum v) (by omega) v le_rfl (wordOccurs_valid hw ho)
    rw [←Finset.sum_erase_add _ _ hmem,hsm] at hflip
    rw [←Finset.sum_erase_add _ _ hmem] at hsum
    omega

theorem mu_flip (w:List Block) (hw:∀ b∈w,b.Valid) :
    mu (decode (flipWord w))=mu (decode w) := mu_flip_aux (sizeSum w) w le_rfl hw

theorem mu_phase (n:ℕ) : mu (piece n 1)=mu (piece n 0) := by
  have h := mu_flip (canonical n 0) (canonical_valid (by decide : 0<2))
  rw [flip_canonical,canonical_decode (by decide : (0+1)%2<2),
    canonical_decode (by decide : 0<2)] at h
  exact h

#print axioms mu_phase
end Oscillation
