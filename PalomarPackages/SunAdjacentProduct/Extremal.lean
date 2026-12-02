module
public import Variation
public import Mathlib.Data.List.Chain
@[expose] public section
namespace SunAdjacent
open List
set_option linter.unusedSimpArgs false

def sumSq : List ℕ→ℤ
  | []=>0
  | a::l=>(a:ℤ)^2+sumSq l

theorem sumSq_append (l r:List ℕ):sumSq (l++r)=sumSq l+sumSq r := by
  induction l with
  | nil=>simp [sumSq]
  | cons a l ih=>simp [sumSq,ih]; ring

theorem perm_sumSq {l l':List ℕ}(h:l.Perm l'):sumSq l=sumSq l' := by
  induction h with
  | nil=>rfl
  | cons a h ih=>simp [sumSq,ih]
  | swap a b l=>simp [sumSq]; ring
  | trans _ _ h1 h2=>exact h1.trans h2

theorem sumSq_range (n:ℕ):6*sumSq (List.range' 1 n)=(n:ℤ)*(n+1)*(2*n+1) := by
  induction n with
  | zero=>rfl
  | succ n ih=>
    rw [List.range'_concat,sumSq_append]
    simp only [sumSq,add_zero,one_mul,Nat.cast_add,Nat.cast_one]
    calc
      _ = 6*sumSq (List.range' 1 n)+6*(1+(n:ℤ))^2 := by ring
      _ = _ := by rw [ih]; ring

theorem score_append_zero (l:List ℕ):score (l++[0])=score l := by
  induction l with
  | nil=>rfl
  | cons a l ih=>
    cases l with
    | nil=>simp [score]
    | cons b l=>
      change (a:ℤ)*b+score ((b::l)++[0])=(a:ℤ)*b+score (b::l)
      rw [ih]

theorem score_padded (l:List ℕ):score (0::(l++[0]))=score l := by
  cases l with
  | nil=>rfl
  | cons a l=>
    change (0:ℤ)*a+score ((a::l)++[0])=score (a::l)
    rw [zero_mul,zero_add,score_append_zero]

theorem diff_sq_identity (l:List ℕ)(a b:ℕ)(ha:l.head?=some a)(hb:l.getLast?=some b):
    edgeTotal (fun x y=>(distance x y)^2) l+2*score l=2*sumSq l-(a:ℤ)^2-(b:ℤ)^2 := by
  induction l generalizing a with
  | nil=>simp at ha
  | cons x l ih=>
    simp only [List.head?_cons,Option.some.injEq] at ha
    subst a
    cases l with
    | nil=>simp at hb; subst b; simp [edgeTotal,score,sumSq]; ring
    | cons y l=>
      have h:=ih y rfl (by simpa using hb)
      simp only [edgeTotal,score,sumSq,List.map_cons,List.sum_cons,distance,sq_abs] at *
      linarith [show ((x:ℤ)-y)^2+2*(x:ℤ)*y=(x:ℤ)^2+(y:ℤ)^2 by ring]

theorem defect_sq_identity (n:ℕ)(l:List ℕ)(a b:ℕ)(ha:l.head?=some a)(hb:l.getLast?=some b):
    edgeTotal (fun x y=>(defect n x y)^2) l=
      2*sumSq l-(a:ℤ)^2-(b:ℤ)^2+2*score l-2*n*(2*(l.sum:ℤ)-a-b)+
      ((l.length:ℤ)-1)*(n:ℤ)^2 := by
  induction l generalizing a with
  | nil=>simp at ha
  | cons x l ih=>
    simp only [List.head?_cons,Option.some.injEq] at ha
    subst a
    cases l with
    | nil=>simp at hb; subst b; simp [edgeTotal,score,sumSq]; ring
    | cons y l=>
      have h:=ih y rfl (by simpa using hb)
      change (defect n x y)^2+edgeTotal (fun x y=>(defect n x y)^2) (y::l)=_
      rw [h]
      simp only [defect,sq_abs,score,sumSq,List.map_cons,List.sum_cons,List.length_cons,Nat.cast_add,Nat.cast_one]
      ring

theorem int_abs_sq_ge (z:ℤ):|z|≤|z|^2 := by
  have h:0≤|z|:=abs_nonneg _
  by_cases he:|z|=0
  · simp [he]
  · have h1:1≤|z|:=by omega
    nlinarith [mul_nonneg h (sub_nonneg.mpr h1)]

theorem distance_sq_strong (a b:ℕ)(h:a≠b):3*distance a b-2≤(distance a b)^2 := by
  unfold distance
  have hn:1≤|(a:ℤ)-b|:=by
    have hx:|(a:ℤ)-b|≠0:=by
      intro hz
      have hh:=abs_eq_zero.mp hz
      exact h (by omega)
    have :=abs_nonneg ((a:ℤ)-b)
    omega
  by_cases he:|(a:ℤ)-b|=1
  · rw [he]; norm_num
  · have hh:2≤|(a:ℤ)-b|:=by omega
    nlinarith [mul_nonneg (sub_nonneg.mpr hn) (sub_nonneg.mpr hh)]

theorem distance_total_sq (l:List ℕ)(hne: l≠[])(h:l.IsChain (·≠·)):
    3*edgeTotal distance l-2*((l.length:ℤ)-1)≤edgeTotal (fun x y=>(distance x y)^2) l := by
  induction l with
  | nil=>contradiction
  | cons a l ih=>
    cases l with
    | nil=>norm_num [edgeTotal]
    | cons b l=>
      obtain ⟨hab,hrest⟩:=List.isChain_cons_cons.mp h
      have hi:=ih (by simp) hrest
      have he:=distance_sq_strong a b hab
      simp only [edgeTotal,List.length_cons,Nat.cast_add,Nat.cast_one] at *
      linarith

theorem padded_chain (l:List ℕ)(hne:l≠[])(h0:0∉l)(h:l.Nodup):
    (0::(l++[0])).IsChain (·≠·) := by
  have hf:∀ a∈l,a≠0:=fun a ha he=>h0 (he▸ha)
  have hlast:(l++[0]).Nodup:=by simpa [List.nodup_append] using And.intro h hf
  cases l with
  | nil=>contradiction
  | cons a l=>
    apply List.isChain_cons_cons.mpr
    exact ⟨by intro he; subst a; exact h0 (by simp),hlast.isChain⟩

theorem padded_sum (l:List ℕ):(((0::(l++[0])).sum:ℕ):ℤ)=(l.sum:ℤ):=by simp
theorem padded_sumSq (l:List ℕ):sumSq (0::(l++[0]))=sumSq l:=by simp [sumSq,sumSq_append]

theorem extremal_bounds (n:ℕ)(hn:2≤n)(l:List ℕ)(hp:l.Perm (List.range' 1 n)):
    minimumScore n≤score l ∧ score l≤maximumScore n := by
  have hlen:l.length=n:=by simpa using hp.length_eq
  have hbound (x:ℕ):x∈l↔1≤x∧x≤n:=hp.mem_iff.trans mem_range_one
  have hne:l≠[]:=by intro h; simp [h] at hlen; omega
  have h0:0∉l:=by rw [hbound]; omega
  have hN:n∈l:=(hbound _).mpr (by omega)
  have hhalf:n/2∈l:=(hbound _).mpr (by omega)
  let L:=0::(l++[0])
  have ha:L.head?=some 0:=by simp [L]
  have hb:L.getLast?=some 0:=by simp [L,List.getLast?_cons]
  have hL:L.length=n+2:=by simp [L,hlen]
  have hs:score L=score l:=score_padded l
  have hsq:6*sumSq L=(n:ℤ)*(n+1)*(2*n+1):=by rw [show sumSq L=sumSq l from padded_sumSq l,perm_sumSq hp,sumSq_range]
  have hsum:2*(L.sum:ℤ)=(n:ℤ)*(n+1):=by rw [show (L.sum:ℤ)=(l.sum:ℤ) from padded_sum l,perm_sum hp,twice_range_sum]
  have hd:=distance_cycle_lower l n hN
  have hD:=defect_cycle_lower l n hlen hhalf
  change 2*(n:ℤ)≤edgeTotal distance L at hd
  change (n:ℤ)-(n%2:ℕ)≤edgeTotal (defect n) L at hD
  have hc:L.IsChain (·≠·):=padded_chain l hne h0 (hp.nodup_iff.mpr List.nodup_range')
  have hmax:=distance_total_sq L (by simp [L]) hc
  have hmin:=edgeTotal_mono (defect n) (fun x y=>(defect n x y)^2) L (fun x y=>int_abs_sq_ge ((x:ℤ)+y-n))
  have hmx:=diff_sq_identity L 0 0 ha hb
  have hmn:=defect_sq_identity n L 0 0 ha hb
  simp only [Nat.cast_zero,zero_pow (by decide : 2≠0),sub_zero,hs,hL,Nat.cast_add,Nat.cast_ofNat] at hmax hmx hmn
  have hsum3:2*(n:ℤ)*(2*(L.sum:ℤ))=2*(n:ℤ)^2*(n+1):=by rw [hsum]; ring
  have hhigh:6*score l≤2*(n:ℤ)^3+3*(n:ℤ)^2-11*n+6:=by nlinarith
  have hlow:6*score l≥(n:ℤ)^3+2*n-3*(n%2:ℕ):=by nlinarith
  unfold minimumScore maximumScore
  have hpar:(n%2:ℕ)≤1:=by omega
  omega

theorem adjacency_spectrum (n:ℕ)(hn:6≤n)(s:ℤ):
    (∃ l:List ℕ,l.Perm (List.range' 1 n)∧score l=s) ↔ minimumScore n≤s ∧ s≤maximumScore n := by
  constructor
  · rintro ⟨l,hp,rfl⟩
    exact extremal_bounds n (by omega) l hp
  · rintro ⟨hlo,hhi⟩
    exact explicit_interval n hn s hlo hhi

#print axioms adjacency_spectrum
end SunAdjacent
