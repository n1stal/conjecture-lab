module
public import OscWordDecode
@[expose] public section
namespace Oscillation

def splitBlock (b:Block) (j:ℕ) : List Block :=
  canonical j b.phase ++ canonical (b.size-j-1) ((b.phase+j+1)%2)

def wordChildren : List Block → List (List Block)
  | [] => []
  | b::bs => ((List.range b.size).map (fun j=>splitBlock b j++bs)) ++
      (wordChildren bs).map (b::·)

theorem sizeSum_append (a b:List Block) : sizeSum (a++b)=sizeSum a+sizeSum b := by
  induction a with
  | nil => simp [sizeSum]
  | cons x a ih => simp [sizeSum,ih]; omega

theorem split_size {b:Block} {j:ℕ} (hj:j<b.size) : sizeSum (splitBlock b j)=b.size-1 := by
  simp [splitBlock,sizeSum_append,canonical_size]; omega

theorem split_valid {b:Block} (hb:b.Valid) (j:ℕ) :
    ∀ c∈splitBlock b j,c.Valid := by
  intro c hc
  simp only [splitBlock,List.mem_append] at hc
  rcases hc with h|h
  · exact canonical_valid hb.2.1 _ h
  · exact canonical_valid (by omega : (b.phase+j+1)%2<2) _ h

theorem split_decode {b:Block} (hb:b.Valid) {j:ℕ} (hj:j<b.size) :
    decode (splitBlock b j)= delete (piece b.size b.phase) (key b.size b.phase j) := by
  rw [splitBlock,decode_append,canonical_size,canonical_decode hb.2.1,canonical_decode (by omega : (b.phase+j+1)%2<2)]
  exact (piece_delete hb.2.1 hj).symm

theorem wordChild_valid {bs cs:List Block} (hb:∀ b∈bs,b.Valid) (h:cs∈wordChildren bs) :
    ∀ c∈cs,c.Valid := by
  induction bs generalizing cs with
  | nil => simp [wordChildren] at h
  | cons b bs ih =>
    simp only [wordChildren,List.mem_append,List.mem_map,List.mem_range] at h
    rcases h with ⟨j,hj,rfl⟩|⟨ds,hds,rfl⟩
    · intro c hc
      rcases List.mem_append.mp hc with hh|hh
      · exact split_valid (hb b (by simp)) j c hh
      · exact hb c (by simp [hh])
    · intro c hc
      rcases List.mem_cons.mp hc with rfl|hd
      · exact hb c (by simp)
      · exact ih (fun b' hb'=>hb b' (by simp [hb'])) hds c hd

theorem wordChild_size {bs cs:List Block} (h:cs∈wordChildren bs) :
    sizeSum cs+1=sizeSum bs := by
  induction bs generalizing cs with
  | nil => simp [wordChildren] at h
  | cons b bs ih =>
    simp only [wordChildren,List.mem_append,List.mem_map,List.mem_range] at h
    rcases h with ⟨j,hj,rfl⟩|⟨ds,hds,rfl⟩
    · rw [sizeSum_append,split_size hj]
      simp only [sizeSum]; omega
    · have hh:=ih hds
      simp only [sizeSum]; omega

theorem wordChild_decode {bs cs:List Block} (hb:∀ b∈bs,b.Valid) (h:cs∈wordChildren bs) :
    decode cs∈children (decode bs) := by
  induction bs generalizing cs with
  | nil => simp [wordChildren] at h
  | cons b bs ih =>
    have hv:=hb b (by simp)
    have hp : ∀ x∈piece b.size b.phase,x<(piece b.size b.phase).length :=
      fun x hx=>by rw [piece_length]; exact piece_mem_lt hx
    simp only [wordChildren,List.mem_append,List.mem_map,List.mem_range] at h
    rcases h with ⟨j,hj,rfl⟩|⟨ds,hds,rfl⟩
    · apply List.mem_map.mpr
      refine ⟨key b.size b.phase j,?_,?_⟩
      · simp [decode,piece_length,decode_length]; have := key_lt (p:=b.phase) hj; omega
      · rw [decode_append,split_decode hv hj,split_size hj,decode]
        have hdel:=delete_sum_left (q:=decode bs) hp (by rw [piece_length]; exact key_lt (p:=b.phase) hj)
        rw [piece_length] at hdel
        exact hdel
    · have hh := ih (fun c hc=>hb c (by simp [hc])) hds
      obtain ⟨i,hi,he⟩ := List.mem_map.mp hh
      have hi' := List.mem_range.mp hi
      apply List.mem_map.mpr
      refine ⟨b.size+i,?_,?_⟩
      · simp [decode,piece_length]; omega
      · simp only [decode,←he]
        have hdel:=delete_sum_right (q:=decode bs) hp
          (i:=b.size+i) (by rw [piece_length]; omega) (by rw [piece_length]; omega)
        rw [piece_length] at hdel
        have heq : b.size+i-b.size=i := by omega
        rw [heq] at hdel
        exact hdel

theorem decodeChild_word {bs:List Block} {q:Perm} (hb:∀ b∈bs,b.Valid) (h:q∈children (decode bs)) :
    ∃ cs∈wordChildren bs,decode cs=q := by
  induction bs generalizing q with
  | nil => simp [children,decode] at h
  | cons b bs ih =>
    have hv:=hb b (by simp)
    have hp : ∀ x∈piece b.size b.phase,x<(piece b.size b.phase).length :=
      fun x hx=>by rw [piece_length]; exact piece_mem_lt hx
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp h
    have hi' := List.mem_range.mp hi
    simp only [decode,List.length_append,List.length_map,piece_length] at hi'
    by_cases hlt:i<b.size
    · let j:=key b.size b.phase i
      have hj : j<b.size:=key_lt hlt
      refine ⟨splitBlock b j++bs,?_,?_⟩
      · simp only [wordChildren,List.mem_append,List.mem_map,List.mem_range]
        exact Or.inl ⟨j,hj,rfl⟩
      · rw [decode_append,split_decode hv hj,split_size hj]
        have he : key b.size b.phase j=i := key_inv hv.2.1 hlt
        rw [he,decode]
        have hh:=delete_sum_left (q:=decode bs) hp (by rw [piece_length]; exact hlt)
        rw [piece_length] at hh
        exact hh.symm
    · have hidx:i-b.size<(decode bs).length := by omega
      have hm : delete (decode bs) (i-b.size)∈children (decode bs) :=
        List.mem_map.mpr ⟨_,List.mem_range.mpr hidx,rfl⟩
      obtain ⟨cs,hcs,he⟩:=ih (fun c hc=>hb c (by simp [hc])) hm
      refine ⟨b::cs,?_,?_⟩
      · simp only [wordChildren,List.mem_append,List.mem_map,List.mem_range]
        exact Or.inr ⟨cs,hcs,rfl⟩
      · simp only [decode,he]
        have hh:=delete_sum_right (q:=decode bs) hp (i:=i)
          (by rw [piece_length]; omega) (by rw [piece_length]; omega)
        rw [piece_length] at hh
        exact hh.symm

inductive WordOccurs (q:List Block) : List Block→Prop
  | refl : WordOccurs q q
  | step {p r:List Block} : r∈wordChildren p → WordOccurs q r → WordOccurs q p

theorem wordOccurs_valid {p q:List Block} (hp:∀ b∈p,b.Valid) (h:WordOccurs q p) :
    ∀ b∈q,b.Valid := by
  induction h with
  | refl => exact hp
  | step hr _ ih => exact ih (wordChild_valid hp hr)

theorem wordOccurs_decode {p q:List Block} (hp:∀ b∈p,b.Valid) (h:WordOccurs q p) :
    Occurs (decode q) (decode p) := by
  induction h with
  | refl => exact .refl
  | step hr _ ih =>
    exact .step (wordChild_decode hp hr) (ih (wordChild_valid hp hr))


theorem occurs_decode_word_aux (n:ℕ) (p:List Block) (q:Perm)
    (hsize:sizeSum p≤n) (hp:∀ b∈p,b.Valid) (h:Occurs q (decode p)) :
    ∃ w,WordOccurs w p ∧ decode w=q := by
  induction n generalizing p q with
  | zero =>
    cases h with
    | refl => exact ⟨p,.refl,rfl⟩
    | step hr _ =>
      obtain ⟨cs,hcs,_⟩ := decodeChild_word hp hr
      have hs:=wordChild_size hcs
      omega
  | succ n ih =>
    cases h with
    | refl => exact ⟨p,.refl,rfl⟩
    | step hr hq =>
      obtain ⟨cs,hcs,he⟩:=decodeChild_word hp hr
      have hs:=wordChild_size hcs
      rw [←he] at hq
      obtain ⟨w,hw,hwe⟩ := ih cs q (by omega) (wordChild_valid hp hcs) hq
      exact ⟨w,.step hcs hw,hwe⟩

theorem occurs_decode_word {p:List Block} {q:Perm} (hp:∀ b∈p,b.Valid) (h:Occurs q (decode p)) :
    ∃ w,WordOccurs w p ∧ decode w=q :=
  occurs_decode_word_aux (sizeSum p) p q le_rfl hp h

theorem exact_word_order {p q:List Block} (hp:∀ b∈p,b.Valid) (hq:∀ b∈q,b.Valid) :
    Occurs (decode q) (decode p) ↔ WordOccurs q p := by
  constructor
  · intro ho
    obtain ⟨w,hw,he⟩:=occurs_decode_word hp ho
    have hwq := decode_injective (wordOccurs_valid hp hw) hq he
    simpa [hwq] using hw
  · exact wordOccurs_decode hp

#print axioms exact_word_order
#print axioms wordChild_decode
#print axioms decodeChild_word
#print axioms wordOccurs_decode
end Oscillation
