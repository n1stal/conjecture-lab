module
public import CPPGapCodec
@[expose] public section
namespace CPP
open Finset
universe u
section
variable {V:Type u} [Fintype V]

def minCount {t:ℕ} (f:V→Fin t) : ℕ :=
  (univ.filter (fun j:Fin t=>∀ v,j≤f v)).card

lemma minCount_monotone (t:ℕ) : Monotone (minCount (V:=V) (t:=t)) := by
  intro f g h
  apply card_le_card
  intro j hj
  simp only [mem_filter,mem_univ,true_and] at hj ⊢
  exact fun v=>(hj v).trans (h v)

lemma minCount_min {t:ℕ} (f:V→Fin t) (v:V) (hv:∀ w,f v≤f w) :
    minCount f=(f v).val+1 := by
  unfold minCount
  have hset:(univ.filter (fun j:Fin t=>∀ w,j≤f w))=Iic (f v):=by
    ext j
    simp only [mem_filter,mem_univ,true_and,mem_Iic]
    exact ⟨fun h=>h v,fun h w=>h.trans (hv w)⟩
  rw [hset,Fin.card_Iic]

end
section
variable {V:Type u} [Fintype V] [PartialOrder V]

noncomputable def pairs (lab:V→ℕ) (p t:ℕ) :
    Finset ((_e:Fin (p+1)≃V) × (Fin (p+2)→Fin t)) :=
  (ext (V:=V) (p+1)).sigma (fun e=>gaps p t (des lab e))

noncomputable def fromPair (lab:V→ℕ) {p t:ℕ}
    (a: (_e:Fin (p+1)≃V) × (Fin (p+2)→Fin t))
    (ha:a∈pairs lab p t) : V→Fin t :=
  fun v=>decode lab a.1 a.2 (mem_sigma.mp ha).2 (a.1.symm v)

lemma fromPair_mono (lab:V→ℕ) {p t:ℕ}
    (a: (_e:Fin (p+1)≃V) × (Fin (p+2)→Fin t)) (ha:a∈pairs lab p t) :
    fromPair lab a ha∈maps t := by
  have h := mem_sigma.mp ha
  exact mem_maps.mpr (map_from_seq_mono h.1 (decode_valid lab a.1 a.2 h.2).1)

lemma fromPair_sorted (lab:V→ℕ) (hi:Function.Injective lab) {p t:ℕ}
    (a: (_e:Fin (p+1)≃V) × (Fin (p+2)→Fin t)) (ha:a∈pairs lab p t) :
    StrictMono (fun i=>key lab (fromPair lab a ha) (a.1 i)) := by
  apply (sorted_iff_seqValid lab hi _ _).mpr
  simpa [fromPair] using decode_valid lab a.1 a.2 (mem_sigma.mp ha).2

lemma fromPair_inj (lab:V→ℕ) (hi:Function.Injective lab) {p t:ℕ}
    (a b: (_e:Fin (p+1)≃V) × (Fin (p+2)→Fin t))
    (ha:a∈pairs lab p t) (hb:b∈pairs lab p t)
    (h:fromPair lab a ha=fromPair lab b hb) : a=b := by
  have ha' := fromPair_sorted lab hi a ha
  have hb' := fromPair_sorted lab hi b hb
  rw [←h] at hb'
  have he:a.1=b.1:=sort_unique (key lab (fromPair lab a ha)) _ _ ha' hb'
  obtain ⟨e,g⟩:=a
  obtain ⟨e',g'⟩:=b
  change e=e' at he
  subst e'
  have hseq : decode lab e g (mem_sigma.mp ha).2 =
      decode lab e g' (mem_sigma.mp hb).2 := by
    funext i
    have hh:=congrFun h (e i)
    simpa [fromPair] using hh
  have hg:=congrArg (encode lab e) hseq
  rw [encode_decode,encode_decode] at hg
  subst g'
  rfl

lemma fromPair_surj (lab:V→ℕ) (hi:Function.Injective lab) (hm:Monotone lab)
    {p t:ℕ} (hn:Fintype.card V=p+1) (f:V→Fin t) (hf:f∈maps t) :
    ∃ a,∃ ha:a∈pairs lab p t,fromPair lab a ha=f := by
  let e:=sorted lab hi f (p+1) hn
  let u : Fin (p+1)→Fin t:=fun i=>f (e i)
  have he:e∈ext (p+1):=sorted_mem_ext lab hi hm hf _ _
  have hu:seqValid lab e u:=(sorted_iff_seqValid lab hi _ _).mp (sorted_strictMono lab hi f _ _)
  let g:=encode lab e u
  have hg:g∈gaps p t (des lab e):=encode_gaps lab e u hu
  have ha : (⟨e,g⟩ : (_e:Fin (p+1)≃V) × (Fin (p+2)→Fin t))∈pairs lab p t:=
    mem_sigma.mpr ⟨he,hg⟩
  refine ⟨⟨e,g⟩,ha,?_⟩
  funext v
  change decode lab e g hg (e.symm v)=f v
  rw [show decode lab e g hg=u from decode_encode lab e u hu]
  simp [u]

lemma minCount_fromPair (lab:V→ℕ) {p t:ℕ}
    (a: (_e:Fin (p+1)≃V) × (Fin (p+2)→Fin t)) (ha:a∈pairs lab p t) :
    minCount (fromPair lab a ha)=(a.2 0).val+1 := by
  have h := mem_sigma.mp ha
  rw [minCount_min _ (a.1 0)]
  · simp only [fromPair,Equiv.symm_apply_apply,decode]
    change valNat lab a.1 a.2 0+1=_
    rw [valNat_zero]
  · intro w
    have hm:Monotone (decode lab a.1 a.2 h.2):=(decode_valid lab a.1 a.2 h.2).1
    simp only [fromPair,Equiv.symm_apply_apply]
    exact hm (Fin.zero_le _)

theorem sums_via_gaps (lab:V→ℕ) (hi:Function.Injective lab) (hm:Monotone lab)
    {p t:ℕ} (hn:Fintype.card V=p+1) :
    omega (V:=V) t=∑ e∈ext (V:=V) (p+1),gapWeight p t (des lab e) ∧
    (∑ f∈maps (V:=V) t,minCount f)=∑ e∈ext (V:=V) (p+1),gapMinSum p t (des lab e) := by
  classical
  constructor
  · have h := card_bij (s:=pairs lab p t) (t:=maps (V:=V) t) (fromPair lab)
      (fromPair_mono lab) (fun a ha b hb h=>fromPair_inj lab hi a b ha hb h) (fromPair_surj lab hi hm hn)
    unfold pairs at h
    rw [card_sigma] at h
    exact h.symm
  · have h := sum_bij (s:=pairs lab p t) (t:=maps (V:=V) t)
        (f:=fun a=> (a.2 0).val+1) (g:=minCount) (fromPair lab)
        (fromPair_mono lab) (fun a ha b hb h=>fromPair_inj lab hi a b ha hb h) (fromPair_surj lab hi hm hn)
        (fun a ha=>(minCount_fromPair lab a ha).symm)
    unfold pairs at h
    rw [sum_sigma] at h
    exact h.symm

theorem min_average_lower {p t:ℕ} (hn:Fintype.card V=p+1) :
    (2*t+p+2)*omega (V:=V) t ≤ 2*(p+2)*(∑ f∈maps (V:=V) t,minCount f) := by
  obtain ⟨lab,hi,hm⟩:=natural_label (V:=V) (p+1) hn
  rcases sums_via_gaps lab hi hm hn (t:=t) with ⟨h1,h2⟩
  rw [h1,h2]
  exact gap_aggregate _ (des lab) p t (descent_mean lab hm p)

#print axioms min_average_lower
end
end CPP
