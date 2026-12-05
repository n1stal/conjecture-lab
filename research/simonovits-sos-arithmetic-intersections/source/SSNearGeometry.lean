module
public import SSBase
@[expose] public section

/-! Source-only draft: native AP windows and longest-AP geometry for the
1981 Simonovits–Sós exponent question. Literal Finset ℕ progressions. -/
namespace SimonovitsSos
open Finset
open scoped Classical
open Erdos272Prior

/-- Native positions [b,b+k) in the residue r mod d. -/
def nativeAP (d r b k : ℕ) : Finset ℕ := natAP (r+d*b) d k

lemma mem_nativeAP {d r b k x : ℕ} :
    x ∈ nativeAP d r b k ↔ ∃ i : ℕ, b ≤ i ∧ i < b+k ∧ x = r+d*i := by
  unfold nativeAP
  rw [mem_natAP]
  constructor
  · rintro ⟨j,hj,he⟩
    refine ⟨b+j,by omega,by omega,?_⟩
    rw [Nat.mul_add]
    rw [Nat.mul_comm j d] at he
    omega
  · rintro ⟨i,hib,hik,he⟩
    refine ⟨i-b,by omega,?_⟩
    have h' : b+(i-b)=i := by omega
    rw [Nat.mul_comm (i-b) d,Nat.add_assoc,← Nat.mul_add,h',←he]

lemma native_card {d r b k : ℕ} (hd : 0<d) : (nativeAP d r b k).card=k :=
  natAP_card hd

lemma native_prog {d r b k : ℕ} (hd : 0<d) : IsProg (nativeAP d r b k) :=
  ⟨k,natAP_isAP hd⟩

lemma prog_native_rep {A : Finset ℕ} (hA : IsProg A) (hcard : 2≤A.card) :
    ∃ d r b : ℕ,0<d ∧ r<d ∧ A=nativeAP d r b A.card := by
  obtain ⟨l,hl⟩:=hA
  obtain ⟨a,d,hd,he⟩:=nat_ap_eq_natAP hl hcard
  refine ⟨d,a%d,a/d,hd,Nat.mod_lt _ hd,?_⟩
  unfold nativeAP
  rw [Nat.mod_add_div]
  exact he

lemma native_index {d r b k x : ℕ} (hd : 0<d) (hr : r<d)
    (hx : x∈nativeAP d r b k) : x%d=r ∧ b≤x/d ∧ x/d<b+k := by
  obtain ⟨i,hbi,hik,rfl⟩:=mem_nativeAP.mp hx
  rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hr,
    Nat.add_mul_div_left _ _ hd,Nat.div_eq_of_lt hr,zero_add]
  exact ⟨rfl,hbi,hik⟩

lemma native_mem_index {d r b k x : ℕ} (hd : 0<d) (hr : r<d) :
    x∈nativeAP d r b k ↔ x%d=r ∧ b≤x/d ∧ x/d<b+k := by
  constructor
  · exact native_index hd hr
  · rintro ⟨hm,hl,hh⟩
    refine mem_nativeAP.mpr ⟨x/d,hl,hh,?_⟩
    rw [←hm,Nat.mod_add_div]

lemma native_start_mem {d r b k : ℕ} (hk : 0<k) : r+d*b∈nativeAP d r b k :=
  mem_nativeAP.mpr ⟨b,le_rfl,by omega,rfl⟩

lemma native_dvd_diff {d r b k x y : ℕ} (hx : x∈nativeAP d r b k)
    (hy : y∈nativeAP d r b k) (hxy : x≤y) : d∣y-x := by
  obtain ⟨i,hi,hik,hx'⟩:=mem_nativeAP.mp hx
  obtain ⟨j,hj,hjk,hy'⟩:=mem_nativeAP.mp hy
  refine ⟨j-i,?_⟩
  rw [hx',hy',Nat.add_sub_add_left,Nat.mul_sub]

lemma native_between {d r b k x y z : ℕ} (hd : 0<d)
    (hx : x∈nativeAP d r b k) (hz : z∈nativeAP d r b k)
    (hxy : x≤y) (hyz : y≤z) (hdiv : d∣y-x) : y∈nativeAP d r b k :=
  natAP_between hd hx hz hxy hyz hdiv

lemma native_same_step_union {d r b c k l : ℕ} (hd : 0<d) (hr : r<d)
    (hne : (nativeAP d r b k ∩ nativeAP d r c l).Nonempty) :
    IsProg (nativeAP d r b k ∪ nativeAP d r c l) := by
  obtain ⟨x,hx⟩:=hne
  obtain ⟨hxb,hxc⟩:=Finset.mem_inter.mp hx
  have hb:=native_index hd hr hxb
  have hc:=native_index hd hr hxc
  have hEq : nativeAP d r b k ∪ nativeAP d r c l =
      nativeAP d r (min b c) (max (b+k) (c+l)-min b c) := by
    ext z
    rw [Finset.mem_union,native_mem_index hd hr,native_mem_index hd hr,native_mem_index hd hr]
    omega
  rw [hEq]
  exact native_prog hd

lemma longest_same_step_sub {S P Q : Finset ℕ} {d r b c : ℕ}
    (hP : Longest S P) (hQ : Q⊆S) (hd : 0<d) (hr : r<d)
    (hp : P=nativeAP d r b P.card) (hq : Q=nativeAP d r c Q.card)
    (hne : (P∩Q).Nonempty) : Q⊆P := by
  have hunion : P∪Q⊆S := Finset.union_subset hP.1 hQ
  have hprog : IsProg (P∪Q) := by
    have hh : (nativeAP d r b P.card ∩ nativeAP d r c Q.card).Nonempty := by
      rw [←hp,←hq]
      exact hne
    have hu:=native_same_step_union hd hr hh
    rwa [←hp,←hq] at hu
  have hc:=hP.2.2 (P∪Q) hunion hprog
  have he : P=P∪Q := Finset.eq_of_subset_of_card_le Finset.subset_union_left hc
  exact Finset.subset_union_right.trans (by rw [←he])

/-- A model contains an actual chosen maximally long AP for every near row. -/
structure NearModel (G : Finset (Finset ℕ)) where
  P : Finset ℕ → Finset ℕ
  d : Finset ℕ → ℕ
  r : Finset ℕ → ℕ
  b : Finset ℕ → ℕ
  longest : ∀ S∈G, Longest S (P S)
  near : ∀ S∈G, 9*S.card<10*(P S).card
  pos : ∀ S∈G, 0<d S
  res : ∀ S∈G, r S<d S
  rep : ∀ S∈G, P S=nativeAP (d S) (r S) (b S) (P S).card

namespace NearModel

def restrict {G H : Finset (Finset ℕ)} (M : NearModel G) (h : H⊆G) : NearModel H where
  P := M.P
  d := M.d
  r := M.r
  b := M.b
  longest := fun S hS => M.longest S (h hS)
  near := fun S hS => M.near S (h hS)
  pos := fun S hS => M.pos S (h hS)
  res := fun S hS => M.res S (h hS)
  rep := fun S hS => M.rep S (h hS)

def tips {G : Finset (Finset ℕ)} (M : NearModel G) (S : Finset ℕ) := S \ M.P S

lemma tips_nonempty {n : ℕ} {G : Finset (Finset ℕ)} (M : NearModel G)
    (hG : Admissible n G) {S : Finset ℕ} (hS : S∈G) : (M.tips S).Nonempty := by
  by_contra hn
  have hs : S⊆M.P S := by
    intro x hx
    by_contra hp
    exact hn ⟨x,Finset.mem_sdiff.mpr ⟨hx,hp⟩⟩
  have he : S=M.P S := Finset.Subset.antisymm hs (M.longest S hS).1
  apply hG.2.1 S hS
  rw [he]
  exact (M.longest S hS).2.1

lemma tips_card {G : Finset (Finset ℕ)} (M : NearModel G)
    {S : Finset ℕ} (hS : S∈G) : (M.tips S).card=S.card-(M.P S).card :=
  Finset.card_sdiff_of_subset (M.longest S hS).1

lemma row_sub {n : ℕ} {G : Finset (Finset ℕ)} (hG : Admissible n G)
    {S : Finset ℕ} (hS : S∈G) : S⊆Icc 1 n :=
  Finset.mem_powerset.mp (hG.1.1 hS)

lemma row_card {n : ℕ} {G : Finset (Finset ℕ)} (hG : Admissible n G)
    {S : Finset ℕ} (hS : S∈G) : S.card≤n := by
  have hb:=Finset.card_le_card (row_sub hG hS)
  simpa using hb

lemma step_bound {n h : ℕ} {G : Finset (Finset ℕ)} (M : NearModel G)
    (hG : Admissible n G) {S : Finset ℕ} (hS : S∈G)
    (hh : 64≤h) (hlo : h≤S.card) : M.d S * h≤2*n := by
  have hn:=M.near S hS
  have hlen : 2≤(M.P S).card := by omega
  have hlast : M.r S+M.d S*(M.b S+((M.P S).card-1))∈M.P S := by
    have hx : M.r S+M.d S*(M.b S+((M.P S).card-1))∈
        nativeAP (M.d S) (M.r S) (M.b S) (M.P S).card :=
      mem_nativeAP.mpr ⟨_,by omega,by omega,rfl⟩
    rwa [←M.rep S hS] at hx
  have hlastn: M.r S+M.d S*(M.b S+((M.P S).card-1))≤n :=
    (Finset.mem_Icc.mp (row_sub hG hS ((M.longest S hS).1 hlast))).2
  have hD : M.d S*((M.P S).card-1)≤n := by
    have hmul:=Nat.mul_le_mul_left (M.d S) (show (M.P S).card-1≤M.b S+((M.P S).card-1) by omega)
    omega
  have hm:=Nat.mul_le_mul_left (M.d S) (show h≤2*((M.P S).card-1) by omega)
  rw [←Nat.mul_assoc,Nat.mul_comm (M.d S) 2,Nat.mul_assoc] at hm
  omega

abbrev Key := ℕ × ℕ × ℕ

def key {G : Finset (Finset ℕ)} (M : NearModel G) (h : ℕ) (S : Finset ℕ) : Key :=
  (M.d S,M.r S,M.b S/(h/8))

def window (h : ℕ) (q : Key) : Finset ℕ := nativeAP q.1 q.2.1 (q.2.2*(h/8)) (3*h)

lemma bin_bounds {b w : ℕ} (hw : 0<w) : (b/w)*w≤b ∧ b<(b/w)*w+w := by
  have h1:=Nat.div_mul_le_self b w
  have h2:=Nat.mod_lt b hw
  have h3:=Nat.mod_add_div b w
  rw [Nat.mul_comm w (b/w)] at h3
  omega

lemma P_subset_window {h : ℕ} {G : Finset (Finset ℕ)} (M : NearModel G)
    {S : Finset ℕ} (hS : S∈G) (hh : 64≤h) (hhi : S.card<2*h) :
    M.P S⊆window h (M.key h S) := by
  intro x hx
  have hPcard:=Finset.card_le_card (M.longest S hS).1
  have hx' := native_index (M.pos S hS) (M.res S hS) (M.rep S hS ▸ hx)
  have hb:=bin_bounds (b:=M.b S) (w:=h/8) (by omega)
  unfold window key
  dsimp only
  apply (native_mem_index (M.pos S hS) (M.res S hS)).mpr
  exact ⟨hx'.1,by omega,by omega⟩

end NearModel
end SimonovitsSos
