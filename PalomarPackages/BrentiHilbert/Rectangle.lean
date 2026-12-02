module
public import NearShapes

@[expose] public section
open Finset
namespace BrentiHilbert

theorem unique_rectangle (μ:YoungDiagram) (c:Corner μ)
    (H:∀ e:Corner μ,e=c) : μ.cells=range (c.val.val.1+1)×ˢrange (c.val.val.2+1) := by
  ext a
  simp only [mem_product,mem_range]
  constructor
  · intro ha
    obtain ⟨e,he⟩:=exists_corner_above μ ⟨a,ha⟩
    rw [H e] at he
    have h1:a.1≤c.val.val.1:=he.1
    have h2:a.2≤c.val.val.2:=he.2
    omega
  · rintro ⟨h1,h2⟩
    exact μ.up_left_mem (show a.1≤c.val.val.1 by omega) (show a.2≤c.val.val.2 by omega) c.val.property

theorem rectangle_card (μ:YoungDiagram) (c:Corner μ) (H:∀ e:Corner μ,e=c) :
    μ.card=(c.val.val.1+1)*(c.val.val.2+1) := by
  have h := congrArg Finset.card (unique_rectangle μ c H)
  simpa only [card_product,card_range] using h

theorem rectangle_row (μ:YoungDiagram) (c:Corner μ) (H:∀ e:Corner μ,e=c) :
    μ.rowLen 0=c.val.val.2+1 := by
  have h1:(0,c.val.val.2)∈μ:=μ.up_left_mem (Nat.zero_le _) (le_refl _) c.val.property
  have hl:=YoungDiagram.mem_iff_lt_rowLen.mp h1
  have h2:(0,c.val.val.2+1)∉μ:=by
    change (0,c.val.val.2+1)∉μ.cells
    intro hh
    have he := (congrArg (fun S:Finset (ℕ×ℕ)=> (0,c.val.val.2+1)∈S) (unique_rectangle μ c H)).mp hh
    simp at he
  have hu:=YoungDiagram.mem_iff_lt_rowLen.not.mp h2
  omega

theorem rectangle_col (μ:YoungDiagram) (c:Corner μ) (H:∀e:Corner μ,e=c) :
    μ.colLen 0=c.val.val.1+1 := by
  have h1:(c.val.val.1,0)∈μ:=μ.up_left_mem (le_refl _) (Nat.zero_le _) c.val.property
  have hl:=YoungDiagram.mem_iff_lt_colLen.mp h1
  have h2:(c.val.val.1+1,0)∉μ:=by
    change (c.val.val.1+1,0)∉μ.cells
    intro hh
    have he := (congrArg (fun S:Finset (ℕ×ℕ)=> (c.val.val.1+1,0)∈S) (unique_rectangle μ c H)).mp hh
    simp at he
  have hu:=YoungDiagram.mem_iff_lt_colLen.not.mp h2
  omega

theorem rectangle_positive (μ:YoungDiagram) (c:Corner μ) (H:∀e:Corner μ,e=c)
    (hr:0<Drow μ) (hc:0<Dcol μ) :
    0<c.val.val.1 ∧ 0<c.val.val.2 := by
  have hcard:=rectangle_card μ c H
  have hrow:=rectangle_row μ c H
  have hcol:=rectangle_col μ c H
  have hsumr:=top_rowLen_sum μ
  have hsumc:=top_colLen_sum μ
  constructor
  · by_contra hn
    have hh : c.val.val.1=0:=by omega
    rw [hh,zero_add,one_mul] at hcard
    omega
  · by_contra hn
    have hh:c.val.val.2=0:=by omega
    rw [hh,zero_add,mul_one] at hcard
    omega

theorem rectangle_defect (μ:YoungDiagram) (c:Corner μ) (H:∀e:Corner μ,e=c)
    (hn:11≤μ.card) (hr:0<Drow μ) (hc:0<Dcol μ) :
    4≤Drow μ ∧ 4≤Dcol μ := by
  obtain ⟨ha,hb⟩:=rectangle_positive μ c H hr hc
  have hcard:=rectangle_card μ c H
  have hrow:=rectangle_row μ c H
  have hcol:=rectangle_col μ c H
  have hsumr:=top_rowLen_sum μ
  have hsumc:=top_colLen_sum μ
  have hR:=Nat.mul_le_mul_right (c.val.val.2+1) (show 2≤c.val.val.1+1 by omega)
  have hC:=Nat.mul_le_mul_left (c.val.val.1+1) (show 2≤c.val.val.2+1 by omega)
  omega

theorem drop_rectangle_two (μ:YoungDiagram) (c:Corner μ) (H:∀e:Corner μ,e=c)
    (ha:0<c.val.val.1) (hb:0<c.val.val.2) :
    ∃ a b:Corner (drop μ c),a≠b := by
  let r:=c.val.val.1
  let s:=c.val.val.2
  let pa:Cell (drop μ c):=⟨(r-1,s),mem_erase.mpr ⟨by
    intro h
    have hh:r-1=r:=congrArg Prod.fst h
    change 0<r at ha
    omega,μ.up_left_mem (Nat.sub_le _ _) (le_refl _) c.val.property⟩⟩
  let pb:Cell (drop μ c):=⟨(r,s-1),mem_erase.mpr ⟨by
    intro h
    have hh:s-1=s:=congrArg Prod.snd h
    change 0<s at hb
    omega,μ.up_left_mem (le_refl _) (Nat.sub_le _ _) c.val.property⟩⟩
  have hbound : ∀ d:Cell (drop μ c),d.val.1≤r∧d.val.2≤s := by
    intro d
    have hd:d.val∈μ.cells:=(liftCell μ c d).property
    have he := (congrArg (fun S:Finset (ℕ×ℕ)=>d.val∈S) (unique_rectangle μ c H)).mp hd
    simp only [mem_product,mem_range] at he
    exact ⟨by omega,by omega⟩
  have hpa:∀ d:Cell (drop μ c),pa≤d→d=pa := by
    intro d hd
    obtain ⟨h1,h2⟩:=hbound d
    have hlow1:r-1≤d.val.1:=hd.1
    have hlow2:s≤d.val.2:=hd.2
    have hne:d.val≠c.val.val:=(mem_erase.mp d.property).1
    have hne':d.val.1≠r:=by
      intro he
      exact hne (Prod.ext he (by omega))
    apply Subtype.ext
    change d.val=(r-1,s)
    exact Prod.ext (by omega) (by omega)
  have hpb:∀ d:Cell (drop μ c),pb≤d→d=pb := by
    intro d hd
    obtain ⟨h1,h2⟩:=hbound d
    have hl1:r≤d.val.1:=hd.1
    have hl2:s-1≤d.val.2:=hd.2
    have hne:d.val≠c.val.val:=(mem_erase.mp d.property).1
    have hne':d.val.2≠s:=by
      intro he
      exact hne (Prod.ext (by omega) he)
    apply Subtype.ext
    change d.val=(r,s-1)
    exact Prod.ext (by omega) (by omega)
  refine ⟨⟨pa,hpa⟩,⟨pb,hpb⟩,?_⟩
  intro he
  have h:=congrArg (fun z:Corner (drop μ c)=>z.val.val.1) he
  change r-1=r at h
  change 0<r at ha
  omega

#print axioms drop_rectangle_two
end BrentiHilbert
