module

public import GridHalo

@[expose] public section
open Finset
namespace GridCayley
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySimpa false
instance (u v:Point) : Decidable (Adj u v) := by unfold Adj; infer_instance

def rect (r:ℕ) := (Ico (0:ℤ) ((r:ℤ)-1)).product (Ico 0 (r:ℤ))
def edges (r:ℕ) : Finset (Point×Point) :=
 ((grid r).product (grid r)).filter (fun p=>Adj p.1 p.2)

def edgeCode (p:Point×Point) : Fin 4×Point :=
 if p.2.1=p.1.1+1 then (0,p.1)
 else if p.2.1=p.1.1-1 then (1,p.2)
 else if p.2.2=p.1.2+1 then (2,(p.1.2,p.1.1))
 else (3,(p.2.2,p.2.1))

def edgeDecode (p:Fin 4×Point) : Point×Point :=
 match p.1 with
 | 0 => (p.2,(p.2.1+1,p.2.2))
 | 1 => ((p.2.1+1,p.2.2),p.2)
 | 2 => ((p.2.2,p.2.1),(p.2.2,p.2.1+1))
 | 3 => ((p.2.2,p.2.1+1),(p.2.2,p.2.1))

theorem edgeCode_mem {r:ℕ} {p:Point×Point} (hp:p∈edges r) :
 edgeCode p∈Finset.univ.product (rect r) := by
 obtain ⟨u,v⟩:=p
 have ⟨hp',ha⟩ := mem_filter.mp hp
 have ⟨hu',hv'⟩ := mem_product.mp hp'
 have hu := mem_grid.mp hu'
 have hv := mem_grid.mp hv'
 unfold Adj at ha
 simp only [Prod.fst,Prod.snd] at hu hv ha
 unfold edgeCode
 simp only [Prod.fst,Prod.snd]
 split_ifs <;> simp [rect] <;> omega

theorem edgeCode_inv {u v:Point} (ha:Adj u v) :
 edgeDecode (edgeCode (u,v))=(u,v) := by
 unfold Adj at ha
 unfold edgeCode
 simp only [Prod.fst,Prod.snd]
 split_ifs <;> simp [edgeDecode,Prod.ext_iff] <;> omega

theorem edges_le (r:ℕ) : (edges r).card≤4*(r-1)*r := by
 have h := Finset.card_le_card_of_injOn edgeCode (s:=edges r)
   (t:=Finset.univ.product (rect r)) (fun _ hp=>edgeCode_mem hp) (by
     intro p hp q hq he
     have ha : Adj p.1 p.2 := (mem_filter.mp hp).2
     have hb : Adj q.1 q.2 := (mem_filter.mp hq).2
     calc
       p=edgeDecode (edgeCode p) := (edgeCode_inv ha).symm
       _=edgeDecode (edgeCode q) := congrArg edgeDecode he
       _=q := edgeCode_inv hb)
 have hc : (rect r).card=(r-1)*r := by
   simp [rect,Int.card_Ico]
 simpa [Finset.card_product,hc,Nat.mul_assoc] using h

variable {Γ:Type*} [AddCommGroup Γ] [DecidableEq Γ] [Fintype Γ]

theorem general_degree_bound {r:ℕ} {S:Finset Γ} {f:Point→Γ} (E:Embeds r S f) :
 r*r*S.card+r*r*S.card≤Fintype.card Γ*S.card+4*(r-1)*r := by
 classical
 let G := (grid r).image f
 let U := (grid r).product S
 let I := U.filter (fun p=>f p.1+p.2∈G)
 let O := U.filter (fun p=>f p.1+p.2∉G)
 have hG:G.card=r*r := by rw [Finset.card_image_of_injOn E.inj,card_grid]
 have hU:U.card=r*r*S.card := by simp [U,card_grid]
 have hpart:I.card+O.card=U.card := by
   apply Finset.card_filter_add_card_filter_not
 have hi : I.card≤(edges r).card := by
   let code : Point×Point→Point×Γ := fun p => (p.1,f p.2-f p.1)
   have hIm : (edges r).image code=I := by
     ext p
     obtain ⟨u,s⟩ := p
     simp only [I,U,mem_filter]
     constructor
     · intro hp
       obtain ⟨⟨x,y⟩,hxy,he⟩ := mem_image.mp hp
       have hh := mem_filter.mp hxy
       have ⟨hx,hy⟩ := mem_product.mp hh.1
       simp only [code,Prod.mk.injEq] at he
       obtain ⟨rfl,rfl⟩ := he
       refine ⟨mem_product.mpr ⟨hx,(E.adj x hx y hy).mpr hh.2⟩,?_⟩
       have he : f x+(f y-f x)=f y := by abel
       rw [he]
       exact mem_image_of_mem _ hy
     · rintro ⟨hus,hv⟩
       have ⟨hu,hs⟩ := mem_product.mp hus
       obtain ⟨v,hv,he⟩ := mem_image.mp hv
       have he' : f v-f u=s := by rw [he]; abel
       apply mem_image.mpr
       refine ⟨(u,v),mem_filter.mpr ⟨mem_product.mpr ⟨hu,hv⟩,?_⟩,?_⟩
       · exact (E.adj u hu v hv).mp (he'.symm ▸ hs)
       · simp [code,he']
   rw [←hIm]
   exact Finset.card_image_le
 have ho : O.card≤(Fintype.card Γ-r*r)*S.card := by
   let out := (Finset.univ\G).product S
   have hm : Set.MapsTo (fun p:Point×Γ => (f p.1+p.2,-p.2)) ↑O ↑out := by
     intro p hp
     have hh := mem_filter.mp hp
     have hmem := mem_product.mp hh.1
     simpa [out,E.sym _ hmem.2,hh.2]
   have h_inj : Set.InjOn (fun p:Point×Γ => (f p.1+p.2,-p.2)) ↑O := by
     intro p hp q hq he
     have hh := mem_filter.mp hp
     have hq' := mem_filter.mp hq
     have hmp := mem_product.mp hh.1
     have hmq := mem_product.mp hq'.1
     have hs : p.2=q.2 := neg_inj.mp (congrArg Prod.snd he)
     have hf : f p.1=f q.1 := by
       have he' := congrArg Prod.fst he
       simpa [hs] using he'
     exact Prod.ext (E.inj hmp.1 hmq.1 hf) hs
   have h := Finset.card_le_card_of_injOn _ hm h_inj
   simpa [out,Finset.card_sdiff_of_subset (Finset.subset_univ G),hG] using h
 have hN : r*r≤Fintype.card Γ := by rw [←hG]; exact Finset.card_le_univ _
 have hh := edges_le r
 have hmul : (Fintype.card Γ-r*r)*S.card+r*r*S.card=Fintype.card Γ*S.card := by
   rw [←Nat.add_mul,Nat.sub_add_cancel hN]
 omega
theorem large_grid_lower {r:ℕ} {S:Finset Γ} {f:Point→Γ} (E:Embeds r S f) (hr:6≤r) :
 r*(r+2)≤Fintype.card Γ := by
 have hd := degree_at_least_four E (center_inner (by omega : 5≤r))
 by_cases h4:S.card=4
 · exact degree_four_lower E (by omega) h4
 have h5:5≤S.card := by omega
 by_contra hN
 have h := general_degree_bound E
 have hA : Fintype.card Γ*S.card < (r*(r+2))*S.card :=
   Nat.mul_lt_mul_of_pos_right (by omega) (by omega)
 have hB : 4*(r-1)≤5*(r-2) := by omega
 have hC : 5*(r-2)≤S.card*(r-2) := Nat.mul_le_mul_right _ h5
 have hD := Nat.mul_le_mul_right r (hB.trans hC)
 have hE : S.card*(r-2)*r + (r*(r+2))*S.card=(r*r*S.card)+(r*r*S.card) := by
   have hr2 : r-2+(r+2)=r+r := by omega
   calc
     _= (r-2)*(r*S.card)+(r+2)*(r*S.card) := by ac_rfl
     _=(r-2+(r+2))*(r*S.card) := (Nat.add_mul (r-2) (r+2) (r*S.card)).symm
     _=(r+r)*(r*S.card) := by rw [hr2]
     _=_ := by rw [Nat.add_mul]; ac_rfl
 omega

theorem grid_five_large_degree {S:Finset Γ} {f:Point→Γ} (E:Embeds 5 S f) (hd:6≤S.card) :
 35≤Fintype.card Γ := by
 have h := general_degree_bound E
 by_contra hN
 have ha : Fintype.card Γ*S.card ≤34*S.card := Nat.mul_le_mul_right _ (by omega)
 have hb : 16*S.card=50*S.card-34*S.card := by omega
 omega

theorem grid_five_degree_five {S:Finset Γ} {f:Point→Γ} (E:Embeds 5 S f) (hd:S.card=5) :
 34≤Fintype.card Γ := by
 have h := general_degree_bound E
 rw [hd] at h
 omega
end GridCayley
#print axioms GridCayley.general_degree_bound
