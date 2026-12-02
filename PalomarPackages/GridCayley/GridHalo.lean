module

public import GridAffine
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

@[expose] public section
set_option linter.unusedSectionVars false
open Finset
namespace GridCayley
variable {Γ:Type*} [AddCommGroup Γ] [DecidableEq Γ]
def a (f:Point→Γ) := f (1,0)-f (0,0)
def b (f:Point→Γ) := f (0,1)-f (0,0)
def extend (f:Point→Γ) (p:Point) := f (0,0)+p.1 • a f+p.2 • b f

theorem extend_eq {r:ℕ} {S:Finset Γ} {f:Point→Γ} (E:Embeds r S f)
 (hr:5≤r) (hd:S.card=4) {p:Point} (hp:p∈grid r) : extend f p=f p := by
 rw [mem_grid] at hp
 obtain ⟨u,v⟩ := p
 exact (affine E hr hd u v hp.1 hp.2.1 hp.2.2.1 hp.2.2.2).symm

theorem a_mem {r:ℕ} {S:Finset Γ} {f:Point→Γ} (E:Embeds r S f) (hr:5≤r) : a f∈S := by
 apply (E.adj (0,0) (mem_grid.mpr (by simp; omega)) (1,0) (mem_grid.mpr (by simp; omega))).mpr
 simp [Adj]
theorem b_mem {r:ℕ} {S:Finset Γ} {f:Point→Γ} (E:Embeds r S f) (hr:5≤r) : b f∈S := by
 apply (E.adj (0,0) (mem_grid.mpr (by simp; omega)) (0,1) (mem_grid.mpr (by simp; omega))).mpr
 simp [Adj]

theorem extend_diff (f:Point→Γ) (p q:Point) :
 extend f q-extend f p=(q.1-p.1) • a f+(q.2-p.2) • b f := by
 simp only [extend,sub_zsmul]
 abel

theorem diff_realize (r:ℕ) (u v:ℤ) (hu:-(r:ℤ)<u) (hu':u<(r:ℤ))
 (hv:-(r:ℤ)<v) (hv':v<(r:ℤ)) :
 ∃ p∈grid r, ∃ q∈grid r, q.1-p.1=u ∧ q.2-p.2=v := by
 refine ⟨(max (-u) 0,max (-v) 0),mem_grid.mpr ?_,(max u 0,max v 0),mem_grid.mpr ?_,?_,?_⟩ <;>
 simp <;> omega

theorem relation_small {r:ℕ} {S:Finset Γ} {f:Point→Γ} (E:Embeds r S f)
 (hr:5≤r) (hd:S.card=4) (u v:ℤ) (hu:-(r:ℤ)<u) (hu':u<(r:ℤ))
 (hv:-(r:ℤ)<v) (hv':v<(r:ℤ)) (hz:u • a f+v • b f=0) :
 u=0 ∧ v=0 := by
 obtain ⟨p,hp,q,hq,hx,hy⟩ := diff_realize r u v hu hu' hv hv'
 have h := extend_diff f p q
 rw [extend_eq E hr hd hp,extend_eq E hr hd hq,hx,hy,hz] at h
 have he := E.inj (x₁:=q) (x₂:=p) hq hp (sub_eq_zero.mp h)
 subst q
 omega
theorem relation_adj {r:ℕ} {S:Finset Γ} {f:Point→Γ} (E:Embeds r S f)
 (hr:5≤r) (hd:S.card=4) (u v:ℤ) (hu:-(r:ℤ)<u) (hu':u<(r:ℤ))
 (hv:-(r:ℤ)<v) (hv':v<(r:ℤ)) (hz:u • a f+v • b f∈S) :
 -1≤u ∧ u≤1 ∧ -1≤v ∧ v≤1 := by
 obtain ⟨p,hp,q,hq,hx,hy⟩ := diff_realize r u v hu hu' hv hv'
 have h := extend_diff f p q
 rw [extend_eq E hr hd hp,extend_eq E hr hd hq,hx,hy] at h
 have ha := (E.adj p hp q hq).mp (h ▸ hz)
 unfold Adj at ha
 omega

theorem relation_halo {r:ℕ} {S:Finset Γ} {f:Point→Γ} (E:Embeds r S f)
 (hr:5≤r) (hd:S.card=4) (u v:ℤ) (hu:-(r:ℤ)≤u) (hu':u≤(r:ℤ))
 (hv:-(r:ℤ)≤v) (hv':v≤(r:ℤ))
 (hsmall:(-(r:ℤ)<u ∧ u<(r:ℤ)) ∨ (-(r:ℤ)<v ∧ v<(r:ℤ)))
 (hz:u • a f+v • b f=0) : u=0 ∧ v=0 := by
 by_cases huS : -(r:ℤ)<u ∧ u<(r:ℤ)
 · by_cases hvS : -(r:ℤ)<v ∧ v<(r:ℤ)
   · exact relation_small E hr hd u v huS.1 huS.2 hvS.1 hvS.2 hz
   · by_cases hvpos : v=(r:ℤ)
     · have hh : u • a f+(v-1) • b f= -b f := by
         rw [sub_zsmul,one_zsmul,←add_assoc,hz,zero_add]
       have H := relation_adj E hr hd u (v-1) huS.1 huS.2 (by omega) (by omega) (hh.symm ▸ E.sym _ (b_mem E hr))
       omega
     · have hh : u • a f+(v+1) • b f=b f := by
         rw [add_zsmul,one_zsmul,←add_assoc,hz,zero_add]
       have H := relation_adj E hr hd u (v+1) huS.1 huS.2 (by omega) (by omega) (hh.symm ▸ b_mem E hr)
       omega
 · have hvS := hsmall.resolve_left huS
   by_cases hupos : u=(r:ℤ)
   · have hh : (u-1) • a f+v • b f= -a f := by
       rw [sub_zsmul,one_zsmul]
       calc
         _ = u • a f+v • b f-a f := by abel
         _ = _ := by rw [hz]; simp
     have H := relation_adj E hr hd (u-1) v (by omega) (by omega) hvS.1 hvS.2 (hh.symm ▸ E.sym _ (a_mem E hr))
     omega
   · have hh : (u+1) • a f+v • b f=a f := by
       rw [add_zsmul,one_zsmul]
       calc
         _ = u • a f+v • b f+a f := by abel
         _ = _ := by rw [hz]; simp
     have H := relation_adj E hr hd (u+1) v (by omega) (by omega) hvS.1 hvS.2 (hh.symm ▸ a_mem E hr)
     omega

def haloDomain (r:ℕ) : Finset (Fin 4×ℤ) := Finset.univ.product (Ico 0 (r:ℤ))
def haloPoint (r:ℕ) (p:Fin 4×ℤ) : Point :=
 match p.1 with
 | 0 => (-1,p.2)
 | 1 => (r,p.2)
 | 2 => (p.2,-1)
 | 3 => (p.2,r)
def haloLabel (r:ℕ) (f:Point→Γ) (p:Fin 4×ℤ) := extend f (haloPoint r p)

theorem halo_bounds {r:ℕ} {p:Fin 4×ℤ} (hp:p∈haloDomain r) : 0≤p.2 ∧ p.2<(r:ℤ) := by
 simpa [haloDomain] using hp

theorem halo_not_grid {r:ℕ} {S:Finset Γ} {f:Point→Γ} (E:Embeds r S f) (hr:5≤r)
 (hd:S.card=4) {p:Fin 4×ℤ} (hp:p∈haloDomain r) {q:Point} (hq:q∈grid r) :
 haloLabel r f p≠f q := by
 intro he
 have hz := extend_diff f q (haloPoint r p)
 rw [extend_eq E hr hd hq,←haloLabel,he,sub_self] at hz
 have hb := halo_bounds hp
 rw [mem_grid] at hq
 obtain ⟨s,t⟩ := p
 fin_cases s <;> simp [haloPoint] at hz hb ⊢ <;>
   have H := relation_halo E hr hd _ _ (by omega) (by omega) (by omega) (by omega) (by omega) hz.symm <;> omega

theorem halo_collision {r:ℕ} {S:Finset Γ} {f:Point→Γ} (E:Embeds r S f) (hr:5≤r)
 (hd:S.card=4) {p q:Fin 4×ℤ} (hp:p∈haloDomain r) (hq:q∈haloDomain r)
 (he:haloLabel r f p=haloLabel r f q) :
 p=q ∨ opp p.1=q.1 ∨
 ((haloPoint r q).1-(haloPoint r p).1=(r:ℤ) ∨ (haloPoint r q).1-(haloPoint r p).1=-(r:ℤ)) ∧
 ((haloPoint r q).2-(haloPoint r p).2=(r:ℤ) ∨ (haloPoint r q).2-(haloPoint r p).2=-(r:ℤ)) := by
 have hp' := halo_bounds hp
 have hq' := halo_bounds hq
 have hz := extend_diff f (haloPoint r p) (haloPoint r q)
 rw [←haloLabel,←haloLabel,he,sub_self] at hz
 obtain ⟨s,t⟩ := p
 obtain ⟨u,v⟩ := q
 fin_cases s <;> fin_cases u <;> simp [opp,haloPoint,Prod.mk.injEq] at hz hp' hq' ⊢ <;>
   try {by_contra H; have hh := relation_halo E hr hd _ _ (by omega) (by omega) (by omega) (by omega) (by omega) hz.symm; omega}
 all_goals first
 | have hh := relation_small E hr hd 0 (v-t) (by omega) (by omega) (by omega) (by omega) (by simpa using hz.symm); omega
 | have hh := relation_small E hr hd (v-t) 0 (by omega) (by omega) (by omega) (by omega) (by simpa using hz.symm); omega

theorem halo_no_three {r:ℕ} {S:Finset Γ} {f:Point→Γ} (E:Embeds r S f) (hr:5≤r)
 (hd:S.card=4) {p q t:Fin 4×ℤ} (hp:p∈haloDomain r) (hq:q∈haloDomain r)
 (ht:t∈haloDomain r) (hpq:p≠q) (hpt:p≠t) (hqt:q≠t)
 (h₁:haloLabel r f p=haloLabel r f q) (h₂:haloLabel r f p=haloLabel r f t) : False := by
 have hPQ := (halo_collision E hr hd hp hq h₁).resolve_left hpq
 have hPT := (halo_collision E hr hd hp ht h₂).resolve_left hpt
 have hQT := (halo_collision E hr hd hq ht (h₁.symm.trans h₂)).resolve_left hqt
 have hp' := halo_bounds hp
 have hq' := halo_bounds hq
 have ht' := halo_bounds ht
 obtain ⟨i,x⟩ := p
 obtain ⟨j,y⟩ := q
 obtain ⟨k,z⟩ := t
 fin_cases i <;> fin_cases j <;> fin_cases k <;>
 simp [haloPoint,opp] at hPQ hPT hQT hp' hq' ht' <;> omega

theorem halo_fiber_le_two {r:ℕ} {S:Finset Γ} {f:Point→Γ} (E:Embeds r S f)
 (hr:5≤r) (hd:S.card=4) (g:Γ) :
 ((haloDomain r).filter (fun p=>haloLabel r f p=g)).card≤2 := by
 let F := (haloDomain r).filter (fun p=>haloLabel r f p=g)
 change F.card≤2
 by_cases h:F.card≤1
 · omega
 obtain ⟨p,hp,q,hq,hne⟩ := Finset.one_lt_card.mp (by omega : 1<F.card)
 have hsub : F⊆{p,q} := by
   intro t ht
   by_contra hT
   simp only [mem_insert,mem_singleton,not_or] at hT
   have hp' := mem_filter.mp hp
   have hq' := mem_filter.mp hq
   have ht' := mem_filter.mp ht
   exact halo_no_three E hr hd hp'.1 hq'.1 ht'.1 hne (Ne.symm hT.1) (Ne.symm hT.2)
     (hp'.2.trans hq'.2.symm) (hp'.2.trans ht'.2.symm)
 exact (Finset.card_le_card hsub).trans Finset.card_le_two

theorem degree_four_lower {r:ℕ} {S:Finset Γ} {f:Point→Γ} [Fintype Γ]
 (E:Embeds r S f) (hr:5≤r) (hd:S.card=4) : r*(r+2)≤Fintype.card Γ := by
 let H := (haloDomain r).image (haloLabel r f)
 let G := (grid r).image f
 have hc : (haloDomain r).card=4*r := by simp [haloDomain,Int.card_Ico]
 have hsum : (haloDomain r).card≤∑ g∈H, (2:ℕ) := by
   rw [Finset.card_eq_sum_card_image (haloLabel r f)]
   exact Finset.sum_le_sum (fun g hg=>halo_fiber_le_two E hr hd g)
 have hH:2*r≤H.card := by
   simp at hsum
   omega
 have hG:G.card=r*r := by rw [Finset.card_image_of_injOn E.inj,card_grid]
 have hdis:Disjoint H G := by
   rw [Finset.disjoint_left]
   intro g hg hg'
   obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hg
   obtain ⟨q,hq,he⟩ := Finset.mem_image.mp hg'
   exact halo_not_grid E hr hd hp hq he.symm
 have hmax : (H∪G).card≤Fintype.card Γ := Finset.card_le_univ _
 rw [Finset.card_union_of_disjoint hdis,hG] at hmax
 simpa [Nat.mul_add,Nat.mul_comm r 2] using (show r*r+2*r≤Fintype.card Γ by omega)

end GridCayley
#print axioms GridCayley.degree_four_lower

