module
public import SSNearDisjoint
@[expose] public section

namespace SimonovitsSos
open Finset Erdos272Prior
open scoped Classical

/-- Disjoint finite sets all meeting W give an injection into W. -/
lemma disjoint_hit_card_le {α β : Type} [DecidableEq α] [DecidableEq β]
    (B : Finset α) (Z : α→Finset β) (W : Finset β)
    (hdis : ∀ a∈B,∀ b∈B,a≠b→Disjoint (Z a) (Z b))
    (hhit : ∀ a∈B,(Z a∩W).Nonempty) : B.card≤W.card := by
  by_cases hW : W.Nonempty
  · let f : α→β := fun a=>if ha:a∈B then (hhit a ha).choose else hW.choose
    have hf : ∀ a∈B,f a∈Z a∩W := by
      intro a ha
      unfold f
      rw [dif_pos ha]
      exact (hhit a ha).choose_spec
    apply Finset.card_le_card_of_injOn f
    · intro a ha
      exact (Finset.mem_inter.mp (hf a ha)).2
    · intro a ha b hb hab
      by_contra hne
      have h1: f a∈Z a := (Finset.mem_inter.mp (hf a ha)).1
      have h2: f a∈Z b := by rw [hab];exact (Finset.mem_inter.mp (hf b hb)).1
      exact Finset.disjoint_left.mp (hdis a ha b hb hne) h1 h2
  · have hB : B=∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro a ha
      obtain ⟨x,hx⟩:=hhit a ha
      exact hW ⟨x,(Finset.mem_inter.mp hx).2⟩
    simp [hB]

namespace NearModel

def keys {G : Finset (Finset ℕ)} (M : NearModel G) (h : ℕ) : Finset Key :=
  G.image (M.key h)

def bucket {G : Finset (Finset ℕ)} (M : NearModel G) (h : ℕ) (q : Key) :=
  G.filter (fun S=>M.key h S=q)

def heavy {G : Finset (Finset ℕ)} (M : NearModel G) (h : ℕ) : Finset Key :=
  (M.keys h).filter (fun q=>4*h<(M.bucket h q).card)

def light {G : Finset (Finset ℕ)} (M : NearModel G) (h : ℕ) : Finset Key :=
  (M.keys h).filter (fun q=>(M.bucket h q).card≤4*h)

def dirKeys (K : Finset Key) (d : ℕ) := K.filter (fun q=>q.1=d)

def directions (K : Finset Key) := K.image Prod.fst

def InBand (G : Finset (Finset ℕ)) (h : ℕ) : Prop := ∀ S∈G,h≤S.card ∧ S.card<2*h

lemma mem_bucket {G : Finset (Finset ℕ)} {M : NearModel G} {h : ℕ} {q : Key}
    {S : Finset ℕ} : S∈M.bucket h q ↔ S∈G ∧ M.key h S=q := by simp [bucket]

lemma mk_key_stats {n h : ℕ} {G : Finset (Finset ℕ)} (M : NearModel G)
    (hG : Admissible n G) (hh : 64≤h) (hband : InBand G h)
    {q : Key} (hq : q∈M.keys h) : 0<q.1 ∧ q.2.1<q.1 ∧ q.1*h≤2*n ∧
      q.1*(q.2.2*(h/8))≤n := by
  obtain ⟨S,hS,rfl⟩:=Finset.mem_image.mp hq
  have hpos:=M.pos S hS
  have hnear:=M.near S hS
  have hb:=bin_bounds (b:=M.b S) (w:=h/8) (by omega)
  have hPcard : 0<(M.P S).card := by omega
  have hx : M.r S+M.d S*M.b S∈M.P S := by
    have h := native_start_mem (d:=M.d S) (r:=M.r S) (b:=M.b S) hPcard
    rwa [←M.rep S hS] at h
  have hn:= (Finset.mem_Icc.mp (row_sub hG hS ((M.longest S hS).1 hx))).2
  refine ⟨hpos,M.res S hS,M.step_bound hG hS hh (hband S hS).1,?_⟩
  unfold key
  dsimp only
  exact (Nat.mul_le_mul_left (M.d S) hb.1).trans (by omega)

lemma bucket_disjoint {n h : ℕ} {G : Finset (Finset ℕ)} (M : NearModel G)
    (hG : Admissible n G) (hh : 64≤h) (hband : InBand G h) (q : Key) :
    ∀ S∈M.bucket h q,∀ T∈M.bucket h q,S≠T→Disjoint (M.tips S) (M.tips T) := by
  intro S hS T hT hST
  obtain ⟨hs,hks⟩:=mem_bucket.mp hS
  obtain ⟨ht,hkt⟩:=mem_bucket.mp hT
  exact M.same_key_tips_disjoint hG hs ht hST hh (hband S hs).1 (hband T ht).1
    (hband S hs).2 (hks.trans hkt.symm)

lemma bucket_card_le {n h : ℕ} {G : Finset (Finset ℕ)} (M : NearModel G)
    (hG : Admissible n G) (hh : 64≤h) (hband : InBand G h) (q : Key) :
    (M.bucket h q).card≤n := by
  have h := disjoint_hit_card_le (M.bucket h q) M.tips (Icc 1 n)
    (M.bucket_disjoint hG hh hband q) (by
      intro S hS
      have hs: S∈G := (mem_bucket.mp hS).1
      obtain ⟨x,hx⟩:=M.tips_nonempty hG hs
      exact ⟨x,Finset.mem_inter.mpr ⟨hx,row_sub hG hs (Finset.mem_sdiff.mp hx).1⟩⟩)
  simpa using h

lemma bucket_exists_miss {n h : ℕ} {G : Finset (Finset ℕ)} (M : NearModel G)
    (hG : Admissible n G) (hh : 64≤h) (hband : InBand G h) {q : Key} (W : Finset ℕ)
    (hlt : W.card<(M.bucket h q).card) :
    ∃ S∈M.bucket h q,Disjoint (M.tips S) W := by
  by_contra hn
  push_neg at hn
  have hhit : ∀ S∈M.bucket h q,(M.tips S∩W).Nonempty := by
    intro S hS
    by_contra hne
    apply hn S hS
    rw [Finset.disjoint_left]
    intro x hx hy
    exact hne ⟨x,Finset.mem_inter.mpr ⟨hx,hy⟩⟩
  exact (not_le_of_gt hlt) (disjoint_hit_card_le _ _ _ (M.bucket_disjoint hG hh hband q) hhit)

lemma heavy_windows_two {n h : ℕ} {G : Finset (Finset ℕ)} (M : NearModel G)
    (hG : Admissible n G) (hh : 64≤h) (hband : InBand G h)
    {q p : Key} (hq : q∈M.heavy h) (hp : p∈M.heavy h) :
    2≤(window h q∩window h p).card := by
  obtain ⟨hqK,hqB⟩:=Finset.mem_filter.mp hq
  obtain ⟨hpK,hpB⟩:=Finset.mem_filter.mp hp
  have hqstats:=M.mk_key_stats hG hh hband hqK
  have hpstats:=M.mk_key_stats hG hh hband hpK
  by_cases he : q=p
  · rw [he,Finset.inter_self]
    unfold window
    rw [native_card hpstats.1]
    omega
  · have hWp : (window h p).card=3*h := native_card hpstats.1
    obtain ⟨S,hSB,hSmiss⟩:=M.bucket_exists_miss hG hh hband (q:=q) (window h p) (by omega)
    obtain ⟨hS,hSk⟩:=mem_bucket.mp hSB
    have hlt : S.card<(M.bucket h p).card := by have h:=hband S hS;omega
    obtain ⟨T,hTB,hTmiss⟩:=M.bucket_exists_miss hG hh hband (q:=p) S hlt
    obtain ⟨hT,hTk⟩:=mem_bucket.mp hTB
    have hST : S≠T := by intro h;apply he;rw [←hSk,←hTk,h]
    have hSwin := M.P_subset_window hS hh (hband S hS).2
    have hTwin := M.P_subset_window hT hh (hband T hT).2
    rw [hSk] at hSwin
    rw [hTk] at hTwin
    have hsub : S∩T⊆window h q∩window h p := by
      intro x hx
      obtain ⟨hxS,hxT⟩:=Finset.mem_inter.mp hx
      have hxTP : x∈M.P T := by
        by_contra hn
        exact Finset.disjoint_left.mp hTmiss (Finset.mem_sdiff.mpr ⟨hxT,hn⟩) hxS
      have hxWp:=hTwin hxTP
      have hxSP : x∈M.P S := by
        by_contra hn
        exact Finset.disjoint_left.mp hSmiss (Finset.mem_sdiff.mpr ⟨hxS,hn⟩) hxWp
      exact Finset.mem_inter.mpr ⟨hSwin hxSP,hxWp⟩
    exact (hG.2.2 S hS T hT hST).trans (Finset.card_le_card hsub)

lemma keys_dir_weight_bound {n h d : ℕ} {G : Finset (Finset ℕ)} (M : NearModel G)
    (hG : Admissible n G) (hh : 64≤h) (hmod : 8∣h) (hband : InBand G h)
    (hd : 0<d) (hdh : d*h≤2*n) :
    h*(dirKeys (M.keys h) d).card≤10*n := by
  let w:=h/8
  have hw : 0<w := by dsimp [w];omega
  have hw8 : 8*w=h := by
    have h:=Nat.div_mul_cancel hmod
    dsimp [w]
    omega
  have hcard : (dirKeys (M.keys h) d).card≤d*(n/(d*w)+1) := by
    have h := Finset.card_le_card_of_injOn (fun q : Key=>q.2)
      (s:=dirKeys (M.keys h) d) (t:=(range d).product (range (n/(d*w)+1)))
      (by
        intro q hq
        obtain ⟨hqK,hqd⟩:=Finset.mem_filter.mp hq
        have hs:=M.mk_key_stats hG hh hband hqK
        rw [hqd] at hs
        apply Finset.mem_product.mpr
        refine ⟨Finset.mem_range.mpr hs.2.1,Finset.mem_range.mpr ?_⟩
        have hmul : q.2.2*(d*w)≤n := by simpa [w,Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] using hs.2.2.2
        have hdiv: q.2.2≤n/(d*w) := (Nat.le_div_iff_mul_le (Nat.mul_pos hd hw)).mpr hmul
        change q.2.2<n/(d*w)+1
        omega)
      (by
        intro q hq p hp he
        have hqd : q.1=d := (Finset.mem_filter.mp hq).2
        have hpd : p.1=d := (Finset.mem_filter.mp hp).2
        exact Prod.ext (hqd.trans hpd.symm) he)
    simpa using h
  have hdiv := Nat.div_mul_le_self n (d*w)
  have hm:=Nat.mul_le_mul_left w hcard
  have haux : w*(d*(n/(d*w)+1))≤n+d*w := by
    calc
      w*(d*(n/(d*w)+1)) = (n/(d*w))*(d*w)+d*w := by ring
      _ ≤ n+d*w := Nat.add_le_add_right hdiv _
  have hsmall : w*(dirKeys (M.keys h) d).card≤n+d*w := hm.trans haux
  have hx:=Nat.mul_le_mul_left 8 hsmall
  calc
    h*(dirKeys (M.keys h) d).card = 8*(w*(dirKeys (M.keys h) d).card) := by rw [←hw8,Nat.mul_assoc]
    _ ≤ 8*(n+d*w) := hx
    _ = 8*n+d*h := by rw [←hw8];ring
    _ ≤ 10*n := by omega

lemma keys_dir_hits_bound {h d : ℕ} {G : Finset (Finset ℕ)} (M : NearModel G)
    (hh : 64≤h) (hmod : 8∣h) (hband : InBand G h) (R : Finset ℕ)
    (hhits : ∀ S∈G,(M.P S∩R).Nonempty) :
    (dirKeys (M.keys h) d).card≤18*R.card := by
  let w:=h/8
  have hw:0<w := by dsimp [w];omega
  have hw8:8*w=h := by have hx:=Nat.div_mul_cancel hmod;dsimp [w];omega
  let J : Finset Key := (R.product (range 18)).image (fun (x,i)=> (d,x%d,(x/d/w)-i))
  have hsub : dirKeys (M.keys h) d⊆J := by
    intro q hq
    obtain ⟨hqK,hqd⟩:=Finset.mem_filter.mp hq
    obtain ⟨S,hS,hSk⟩:=Finset.mem_image.mp hqK
    have hdS : M.d S=d := by rw [←hqd,←hSk];rfl
    obtain ⟨x,hx⟩:=hhits S hS
    obtain ⟨hxP,hxR⟩:=Finset.mem_inter.mp hx
    have hxN:=native_index (M.pos S hS) (M.res S hS) (M.rep S hS ▸ hxP)
    rw [hdS] at hxN
    have hPcard:=Finset.card_le_card (M.longest S hS).1
    have hhi: (M.P S).card<2*h := lt_of_le_of_lt hPcard (hband S hS).2
    have hbb:=bin_bounds (b:=M.b S) (w:=w) hw
    have hxx:=bin_bounds (b:=x/d) (w:=w) hw
    have hlow : M.b S/w≤x/d/w := by
      by_contra hn
      have hmul:=Nat.mul_le_mul_right w (show x/d/w+1≤M.b S/w by omega)
      rw [Nat.add_mul,one_mul] at hmul
      omega
    have hupp : x/d/w<M.b S/w+18 := by
      by_contra hn
      have hmul:=Nat.mul_le_mul_right w (show M.b S/w+18≤x/d/w by omega)
      rw [Nat.add_mul] at hmul
      have hspan : 2*h=16*w := by rw [←hw8];ring
      omega
    apply Finset.mem_image.mpr
    refine ⟨(x,x/d/w-M.b S/w),Finset.mem_product.mpr ⟨hxR,Finset.mem_range.mpr (by omega)⟩,?_⟩
    dsimp only
    have he : x/d/w-(x/d/w-M.b S/w)=M.b S/w := Nat.sub_sub_self hlow
    rw [he,←hSk]
    unfold key
    dsimp [w]
    rw [hdS,hxN.1]
  have hc:=Finset.card_le_card hsub
  exact hc.trans ((Finset.card_image_le).trans (by simp [J,Nat.mul_comm]))

end NearModel
end SimonovitsSos
