module
public import OscFamily
@[expose] public section
namespace Oscillation

theorem endpoints_valid (l:Bool) : ∀ b∈endpoints l,b.Valid := by
  intro b hb
  cases l
  · simp [endpoints] at hb
  · simp [endpoints] at hb
    subst b
    exact singleton_valid

theorem family_valid {b:Block} (hb:b.Valid) (r:ℕ) (l t:Bool) : ∀ c∈family b r l t,c.Valid := by
  intro c hc
  simp only [family,List.mem_append] at hc
  rcases hc with (h|h)|h
  · exact endpoints_valid l c h
  · exact (List.eq_of_mem_replicate h) ▸ hb
  · exact endpoints_valid t c h

theorem singleton_occurs {w:List Block} (hw:∀ b∈w,b.Valid) (hne:w≠[]) :
    WordOccurs [singleton] w := by
  cases w with
  | nil => contradiction
  | cons b bs =>
    have hb:=hw b (by simp)
    have hcanon : canonical b.size b.phase=[b] := canonical_of_block hb hb.2.1 (Or.inr rfl)
    have hone : WordOccurs [singleton] [b] := by
      rw [←hcanon]
      apply (exact_packing hb.2.1 (fun c hc=>by simp at hc; subst c; exact singleton_valid)).mpr
      exact ⟨0,by omega,by change 1≤b.size; have:=hb.1; omega,Or.inl (by decide),trivial⟩
    simpa using wordOccurs_append hone (empty_occurs bs (fun c hc=>hw c (by simp [hc])))

theorem endpoints_occurs {w:List Block} (hw:∀ b∈w,b.Valid) (hne:w≠[]) (l:Bool) :
    WordOccurs (endpoints l) w := by
  cases l
  · exact empty_occurs w hw
  · exact singleton_occurs hw hne

theorem family_no_left (b:Block) (r:ℕ) (l t:Bool) :
    WordOccurs (family b r false t) (family b r l t) := by
  unfold family
  have h := wordOccurs_append_left (empty_occurs (endpoints l) (endpoints_valid l))
    (List.replicate r b ++ endpoints t)
  simpa [endpoints,List.append_assoc] using h

theorem family_no_right (b:Block) (r:ℕ) (l t:Bool) :
    WordOccurs (family b r l false) (family b r l t) := by
  unfold family
  have h := wordOccurs_append_right (empty_occurs (endpoints t) (endpoints_valid t))
    (endpoints l ++ List.replicate r b)
  simpa [endpoints] using h

theorem take_replicate_split {b:Block} {r:ℕ} {u v:List Block} (he:u++v=List.replicate r b) :
    ∃ i j, r=i+j ∧ u=List.replicate i b ∧ v=List.replicate j b := by
  have hl := congrArg List.length he
  simp at hl
  refine ⟨u.length,v.length,hl.symm,?_,?_⟩
  · have ht := congrArg (List.take u.length) he
    rw [List.take_left] at ht
    simpa [List.take_replicate, min_eq_left (by omega : u.length≤r)] using ht
  · have hd := congrArg (List.drop u.length) he
    rw [List.drop_left] at hd
    have hx:r-u.length=v.length := by omega
    simpa [List.drop_replicate,hx] using hd

theorem strip_head {u v z:List Block} {l:Bool}
    (hu:u≠[]) (he:u++v=endpoints l++z) :
    ∃ u',u=endpoints l++u' ∧ u'++v=z := by
  cases l
  · exact ⟨u,rfl,he⟩
  · cases u with
    | nil => contradiction
    | cons a u =>
      change a::(u++v)=singleton::z at he
      injection he with ha htail
      subst a
      exact ⟨u,rfl,htail⟩

theorem strip_tail {u v z:List Block} {t:Bool}
    (hv:v≠[]) (he:u++v=z++endpoints t) :
    ∃ v',v=v'++endpoints t ∧ u++v'=z := by
  have hrev := congrArg List.reverse he
  simp only [List.reverse_append] at hrev
  have hends : (endpoints t).reverse=endpoints t := by cases t <;> decide
  rw [hends] at hrev
  have hne : v.reverse≠[] := by simpa using hv
  obtain ⟨z',hz',hz⟩ := strip_head hne hrev
  refine ⟨z'.reverse,?_,?_⟩
  · have hh := congrArg List.reverse hz'
    simpa [List.reverse_append,hends] using hh
  · have hh := congrArg List.reverse hz
    simpa [List.reverse_append] using hh

theorem split_family_nonempty {b:Block} {r:ℕ} {l t:Bool} {u v:List Block}
    (hu:u≠[]) (hv:v≠[]) (he:u++v=family b r l t) :
    ∃ i j, r=i+j ∧ u=family b i l false ∧ v=family b j false t := by
  unfold family at he
  rw [List.append_assoc] at he
  obtain ⟨u',hu',hmid⟩:=strip_head hu he
  obtain ⟨v',hv',hreps⟩:=strip_tail hv hmid
  obtain ⟨i,j,hr,hi,hj⟩:=take_replicate_split hreps
  refine ⟨i,j,hr,?_,?_⟩
  · rw [hu',hi]
    simp [family,endpoints]
  · rw [hv',hj]
    simp [family,endpoints]

theorem family_split {A B:List Block} (hA:∀ a∈A,a.Valid) (hB:∀ b∈B,b.Valid)
    (hAn:A≠[]) (hBn:B≠[]) (b:Block) (r:ℕ) (l t:Bool) :
    WordOccurs (family b r l t) (A++B) ↔
      ∃ i j, r=i+j ∧ WordOccurs (family b i l false) A ∧ WordOccurs (family b j false t) B := by
  constructor
  · intro h
    obtain ⟨u,v,huv,hu,hv⟩:=wordOccurs_split h A B rfl
    by_cases h0:u=[]
    · subst u
      simp at huv
      refine ⟨0,r,by omega,?_,?_⟩
      · simpa [family,endpoints] using endpoints_occurs hA hAn l
      · exact wordOccurs_trans (family_no_left b r l t) (huv ▸ hv)
    by_cases h1:v=[]
    · subst v
      simp at huv
      refine ⟨r,0,by omega,?_,?_⟩
      · exact wordOccurs_trans (family_no_right b r l t) (huv ▸ hu)
      · simpa [family,endpoints] using endpoints_occurs hB hBn t
    obtain ⟨i,j,hr,hei,hej⟩:=split_family_nonempty h0 h1 huv.symm
    exact ⟨i,j,hr,hei ▸ hu,hej ▸ hv⟩
  · rintro ⟨i,j,rfl,hi,hj⟩
    have hh:=wordOccurs_append hi hj
    have he : family b i l false ++ family b j false t = family b (i+j) l t := by
      unfold family
      have he0 : endpoints false=[] := rfl
      rw [he0]
      simp only [List.append_nil,List.nil_append,List.replicate_add,List.append_assoc]
    rw [he] at hh
    exact hh

#print axioms family_split
end Oscillation
