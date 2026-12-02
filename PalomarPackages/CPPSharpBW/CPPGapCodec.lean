module
public import CPPSort
public import CPPGapArithmetic
@[expose] public section
namespace CPP
open Finset
universe u

def atNat {n:ℕ} (f:Fin n→ℕ) (i:ℕ) : ℕ := if h:i<n then f ⟨i,h⟩ else 0

def psum {n:ℕ} (f:Fin n→ℕ) (k:ℕ) : ℕ := ∑ i∈range k, atNat f i

lemma psum_zero {n:ℕ} (f:Fin n→ℕ) : psum f 0=0:=by simp [psum]

lemma psum_step {n:ℕ} (f:Fin n→ℕ) (i:Fin n) :
    psum f (i.val+1)=psum f i.val+f i := by
  rw [psum,sum_range_succ]
  simp [psum,atNat,i.isLt]

lemma psum_full {n:ℕ} (f:Fin n→ℕ) : psum f n=∑ i:Fin n, f i := by
  rw [psum,←Fin.sum_univ_eq_sum_range]
  apply sum_congr rfl
  intro i _
  simp [atNat,i.isLt]

lemma psum_mono {n:ℕ} (f:Fin n→ℕ) : Monotone (psum f) := by
  intro a b h
  exact sum_le_sum_of_subset_of_nonneg (fun x hx=>mem_range.mpr (lt_of_lt_of_le (mem_range.mp hx) h)) (fun _ _ _=>Nat.zero_le _)

section
variable {V:Type u}

noncomputable def valNat (lab:V→ℕ) {p t:ℕ} (e:Fin (p+1)≃V) (g:Fin (p+2)→Fin t) (i:Fin (p+1)) : ℕ :=
  psum (fun j=>(g j).val) (i.val+1)+psum (desc lab e) i.val

lemma valNat_lt (lab:V→ℕ) {p t:ℕ} (e:Fin (p+1)≃V) (g:Fin (p+2)→Fin t)
    (hg:g∈gaps p t (des lab e)) (i:Fin (p+1)) : valNat lab e g i<t := by
  have h1:=psum_mono (fun j:Fin (p+2)=>(g j).val) (show i.val+1≤p+2 by omega)
  have h2:=psum_mono (desc lab e) (show i.val≤p by omega)
  rw [psum_full] at h1 h2
  have ht:=mem_gaps.mp hg
  unfold valNat
  unfold des at ht
  omega

noncomputable def decode (lab:V→ℕ) {p t:ℕ} (e:Fin (p+1)≃V) (g:Fin (p+2)→Fin t)
    (hg:g∈gaps p t (des lab e)) : Fin (p+1)→Fin t :=
  fun i=>⟨valNat lab e g i,valNat_lt lab e g hg i⟩

lemma valNat_zero (lab:V→ℕ) {p t:ℕ} (e:Fin (p+1)≃V) (g:Fin (p+2)→Fin t) :
    valNat lab e g 0=(g 0).val:=by
  unfold valNat
  change psum (fun j:Fin (p+2)=>(g j).val) 1+psum (desc lab e) 0=_
  have hh:=psum_step (fun j:Fin (p+2)=>(g j).val) 0
  change psum (fun j:Fin (p+2)=>(g j).val) 1=psum (fun j:Fin (p+2)=>(g j).val) 0+(g 0).val at hh
  rw [hh]
  simp [psum_zero]

lemma valNat_step (lab:V→ℕ) {p t:ℕ} (e:Fin (p+1)≃V) (g:Fin (p+2)→Fin t) (i:Fin p) :
    valNat lab e g i.succ=valNat lab e g i.castSucc+(g i.succ.castSucc).val+desc lab e i := by
  unfold valNat
  have h1:=psum_step (fun j:Fin (p+2)=>(g j).val) i.succ.castSucc
  have h2:=psum_step (desc lab e) i
  change psum (fun j:Fin (p+2)=>(g j).val) (i.val+1+1)=psum (fun j:Fin (p+2)=>(g j).val) (i.val+1)+(g i.succ.castSucc).val at h1
  change psum (fun j:Fin (p+2)=>(g j).val) (i.val+1+1)+psum (desc lab e) (i.val+1)=
    psum (fun j:Fin (p+2)=>(g j).val) (i.val+1)+psum (desc lab e) i.val+(g i.succ.castSucc).val+desc lab e i
  rw [h1,h2]
  omega

lemma decode_valid [Fintype V] (lab:V→ℕ) {p t:ℕ} (e:Fin (p+1)≃V) (g:Fin (p+2)→Fin t)
    (hg:g∈gaps p t (des lab e)) : seqValid lab e (decode lab e g hg) := by
  constructor
  · rw [Fin.monotone_iff_le_succ]
    intro i
    change valNat lab e g i.castSucc≤valNat lab e g i.succ
    rw [valNat_step]
    omega
  · intro i hi
    change valNat lab e g i.castSucc<valNat lab e g i.succ
    rw [valNat_step,hi]
    omega

noncomputable def encodedNat (lab:V→ℕ) {p t:ℕ} (e:Fin (p+1)≃V) (u:Fin (p+1)→Fin t) (j:Fin (p+2)) : ℕ :=
  if h0:j.val=0 then (u 0).val
  else if h:j.val≤p then
    (u ⟨j.val,by omega⟩).val-(u ⟨j.val-1,by omega⟩).val-desc lab e ⟨j.val-1,by omega⟩
  else t-1-(u (Fin.last p)).val

lemma encodedNat_lt (lab:V→ℕ) {p t:ℕ} (e:Fin (p+1)≃V) (u:Fin (p+1)→Fin t) (j:Fin (p+2)) :
    encodedNat lab e u j<t := by
  unfold encodedNat
  have h0:0<t:=Nat.zero_lt_of_lt (u 0).isLt
  split
  · exact (u 0).isLt
  · split
    · rename_i hj
      exact lt_of_le_of_lt (Nat.sub_le .. |>.trans (Nat.sub_le ..)) (u ⟨j.val,by omega⟩).isLt
    · omega

noncomputable def encode (lab:V→ℕ) {p t:ℕ} (e:Fin (p+1)≃V) (u:Fin (p+1)→Fin t) :
    Fin (p+2)→Fin t := fun j=>⟨encodedNat lab e u j,encodedNat_lt lab e u j⟩

lemma encode_zero (lab:V→ℕ) {p t:ℕ} (e:Fin (p+1)≃V) (u:Fin (p+1)→Fin t) :
    (encode lab e u 0).val=(u 0).val:=by simp [encode,encodedNat]

lemma encode_mid (lab:V→ℕ) {p t:ℕ} (e:Fin (p+1)≃V) (u:Fin (p+1)→Fin t) (i:Fin p) :
    (encode lab e u i.succ.castSucc).val=(u i.succ).val-(u i.castSucc).val-desc lab e i := by
  have hh:i.val+1≤p:=by omega
  simp [encode,encodedNat,hh]
  rfl

lemma encode_last (lab:V→ℕ) {p t:ℕ} (e:Fin (p+1)≃V) (u:Fin (p+1)→Fin t) :
    (encode lab e u (Fin.last (p+1))).val=t-1-(u (Fin.last p)).val := by
  unfold encode encodedNat
  simp

lemma encode_recovers [Fintype V] (lab:V→ℕ) {p t:ℕ} (e:Fin (p+1)≃V)
    (u:Fin (p+1)→Fin t) (hu:seqValid lab e u) (i:Fin (p+1)) :
    valNat lab e (encode lab e u) i=(u i).val := by
  induction i using Fin.induction with
  | zero => rw [valNat_zero,encode_zero]
  | succ i ih =>
    rw [valNat_step,ih,encode_mid]
    have hle : (u i.castSucc).val≤(u i.succ).val := hu.1 (show i.castSucc≤i.succ by exact Nat.le_succ _)
    have hd := desc_le_one lab e i
    by_cases h : desc lab e i=1
    · have hh : (u i.castSucc).val<(u i.succ).val := hu.2 i h
      omega
    · omega

lemma encode_gaps [Fintype V] (lab:V→ℕ) {p t:ℕ} (e:Fin (p+1)≃V)
    (u:Fin (p+1)→Fin t) (hu:seqValid lab e u) :
    encode lab e u∈gaps p t (des lab e) := by
  apply mem_gaps.mpr
  have hr := encode_recovers lab e u hu (Fin.last p)
  unfold valNat at hr
  change psum (fun j:Fin (p+2)=>(encode lab e u j).val) (p+1)+psum (desc lab e) p=(u (Fin.last p)).val at hr
  rw [psum_full] at hr
  have hg:=psum_step (fun j:Fin (p+2)=>(encode lab e u j).val) (Fin.last (p+1))
  change psum (fun j:Fin (p+2)=>(encode lab e u j).val) (p+2)=psum (fun j:Fin (p+2)=>(encode lab e u j).val) (p+1)+(encode lab e u (Fin.last (p+1))).val at hg
  rw [psum_full,encode_last] at hg
  unfold des
  have ht: (u (Fin.last p)).val<t:=(u _).isLt
  omega

lemma decode_encode [Fintype V] (lab:V→ℕ) {p t:ℕ} (e:Fin (p+1)≃V)
    (u:Fin (p+1)→Fin t) (hu:seqValid lab e u) :
    decode lab e (encode lab e u) (encode_gaps lab e u hu)=u := by
  funext i; apply Fin.ext; exact encode_recovers lab e u hu i

lemma encode_decode [Fintype V] (lab:V→ℕ) {p t:ℕ} (e:Fin (p+1)≃V) (g:Fin (p+2)→Fin t)
    (hg:g∈gaps p t (des lab e)) :
    encode lab e (decode lab e g hg)=g := by
  funext j
  apply Fin.ext
  by_cases h0:j.val=0
  · have hj:j=0:=Fin.ext h0
    subst j
    rw [encode_zero]
    exact valNat_zero lab e g
  · by_cases hp:j.val≤p
    · let i:Fin p:=⟨j.val-1,by omega⟩
      have hj:j=i.succ.castSucc:=Fin.ext (by change j.val=j.val-1+1;omega)
      rw [hj,encode_mid]
      change valNat lab e g i.succ-valNat lab e g i.castSucc-desc lab e i=(g i.succ.castSucc).val
      rw [valNat_step]
      omega
    · have hj:j=Fin.last (p+1):=Fin.ext (by change j.val=p+1;omega)
      subst j
      rw [encode_last]
      change t-1-valNat lab e g (Fin.last p)=(g (Fin.last (p+1))).val
      unfold valNat
      change t-1-(psum (fun j:Fin (p+2)=>(g j).val) (p+1)+psum (desc lab e) p)=(g (Fin.last (p+1))).val
      rw [psum_full]
      have ht:=mem_gaps.mp hg
      unfold des at ht
      have hh:=psum_step (fun j:Fin (p+2)=>(g j).val) (Fin.last (p+1))
      change psum (fun j:Fin (p+2)=>(g j).val) (p+2)=psum (fun j:Fin (p+2)=>(g j).val) (p+1)+(g (Fin.last (p+1))).val at hh
      rw [psum_full] at hh
      omega

end
end CPP
