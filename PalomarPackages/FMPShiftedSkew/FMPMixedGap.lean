module
public import FMPDecodePaths
@[expose] public section
namespace FMPShifted
noncomputable section
open Finset
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1000000

theorem lower_cell_valid (S:Shape) (i j:Fin S.n) (hij:i<j) (x:ℕ) (hx:sourceX S i≤x):
    S.M j.val<x:=by
  by_cases hj:j.val<S.r
  · have hi:i.val<S.r:=by have h:i.val<j.val:=hij;omega
    have hh:=S.inner_strict _ _ hij hj
    have hs:sourceX S i=S.M i.val:=by simp [sourceX,hi]
    omega
  · have hm:=S.inner_zero j.val (by omega)
    have hs:=sourceX_pos S i
    omega

theorem sourceX_le_relcol (S:Shape) (x:S.Cell):sourceX S x.1≤Shape.relcol x:=by
  have hc:=S.relcol_gt_inner x
  have hp:=S.relcol_pos x
  change S.M x.1.val<Shape.relcol x at hc
  by_cases hi:x.1.val<S.r
  · simp only [sourceX,ite_eq_left hi]
    omega
  · simp only [sourceX,ite_eq_right hi]
    omega

theorem sourceX_le_precol (S:Shape) (x:S.Cell) (hb:1<Shape.relcol x):
    sourceX S x.1≤Shape.relcol x-1 := by
  have hc:=S.relcol_gt_inner x
  change S.M x.1.val<Shape.relcol x at hc
  by_cases hi:x.1.val<S.r
  · simp only [sourceX,ite_eq_left hi];omega
  · simp only [sourceX,ite_eq_right hi];omega

theorem gap_adjacent (S:Shape) {t:ℕ} (ht:0<t) (h:MixedSources S t) (F:IdPaths S h)
    (hv:S.VerticalWeak (decodeEntry S ht h F))
    (i j:Fin S.n) (hij:j.val=i.val+1) (x:ℕ)
    (hP:sourceX S i≤x∧x≤S.L i.val) (hQ:sourceX S j≤x∧x≤S.L j.val):
    absHi _ _ (F i) x hP<absLo _ _ (F j) x hQ := by
  have hlt:i<j:=by change i.val<j.val;omega
  have hu:S.M i.val<x+1:=by have hh:=sourceX_ge_inner S i;omega
  have hl:S.M j.val<x:=lower_cell_valid S i j hlt x hP.1
  have hxu:x<S.L i.val:=lt_of_le_of_lt hQ.2 (S.outer_strict _ _ hlt j.isLt)
  let u:=S.mkCell i.val (x+1) i.isLt hu (by omega)
  let v:=S.mkCell j.val x j.isLt hl hQ.2
  have hvv:decodeEntry S ht h F u≤decodeEntry S ht h F v:=
    hv u v (by exact hij) (by change i.val+(x+1)=j.val+x;omega)
  have hdu:=decodeEntry_height S ht h F u
  have hdv:=decodeEntry_height S ht h F v
  have h1:absHi _ _ (F i) x hP=cellHeight S h F u:=colHi_cellHeight S h F i x hP.1 hxu
  have h2:absLo _ _ (F j) x hQ=cellHeight S h F v:=colLo_cellHeight S h F j x hQ.1 hQ.2 hl
  change (decodeEntry S ht h F u).val≤(decodeEntry S ht h F v).val at hvv
  change (decodeEntry S ht h F u).val+i.val=cellHeight S h F u at hdu
  change (decodeEntry S ht h F v).val+j.val=cellHeight S h F v at hdv
  omega

theorem decode_vertical_of_disjoint (S:Shape) {t:ℕ} (ht:0<t) (h:MixedSources S t)
    (F:IdPaths S h) (hd:DisjointPaths (shapeSrc S h) (shapeSink S t) F):
    S.VerticalWeak (decodeEntry S ht h F) := by
  intro u v hrow hcol
  let i:=u.1
  let j:=v.1
  let x:=Shape.relcol v
  have hij:j.val=i.val+1:=hrow
  have hlt:i<j:=by change i.val<j.val;omega
  have hrel:Shape.relcol u=x+1:=by
    change i.val+Shape.relcol u=j.val+x at hcol
    omega
  have hxpos:0<x:=S.relcol_pos v
  have hxgt:1<Shape.relcol u:=by omega
  have hPx:sourceX S i≤x:=by
    have hh:=sourceX_le_precol S u hxgt
    rw [hrel] at hh
    exact hh
  have hP':x<S.L i.val:=by
    have hh:=S.relcol_le u
    change Shape.relcol u≤S.L i.val at hh
    omega
  have hQx:sourceX S j≤x:=sourceX_le_relcol S v
  have hQ':x≤S.L j.val:=S.relcol_le v
  have hQm:S.M j.val<x:=S.relcol_gt_inner v
  have hno:∀s,within (shapeSrc S h i) (shapeSink S t i) s→
     within (shapeSrc S h j) (shapeSink S t j) s→
     pathX (shapeSrc S h i) (F i).val s≠pathX (shapeSrc S h j) (F j).val s := by
      intro s hi hj he
      exact hd ⟨s,i,j,hlt,hi,hj,he⟩
  have hgap:=path_pair_column_order (shapeSrc S h i) (shapeSink S t i)
    (shapeSrc S h j) (shapeSink S t j) (F i) (F j)
    (sourceX_antitone S hlt.le) (h.property.1 hlt) hno x ⟨hPx,hP'.le⟩ ⟨hQx,hQ'⟩
  have hMu:S.M i.val<x+1:=by have hm:=S.relcol_gt_inner u;change S.M i.val<Shape.relcol u at hm;omega
  let u':S.Cell:=S.mkCell i.val (x+1) i.isLt hMu (by omega)
  let v':S.Cell:=S.mkCell j.val x j.isLt hQm hQ'
  have hu:u'=u:=S.cell_ext _ _ rfl hrel.symm
  have hv:v'=v:=S.cell_ext _ _ rfl rfl
  have h1:absHi (shapeSrc S h i) (shapeSink S t i) (F i) x ⟨hPx,hP'.le⟩=cellHeight S h F u':=
    colHi_cellHeight S h F i x hPx hP'
  have h2:absLo (shapeSrc S h j) (shapeSink S t j) (F j) x ⟨hQx,hQ'⟩=cellHeight S h F v':=
    colLo_cellHeight S h F j x hQx hQ' hQm
  rw [h1,h2,hu,hv] at hgap
  have hdu:=decodeEntry_height S ht h F u
  have hdv:=decodeEntry_height S ht h F v
  change (decodeEntry S ht h F u).val+i.val=cellHeight S h F u at hdu
  change (decodeEntry S ht h F v).val+j.val=cellHeight S h F v at hdv
  change (decodeEntry S ht h F u).val≤(decodeEntry S ht h F v).val
  omega

theorem gap_all (S:Shape) {t:ℕ} (ht:0<t) (h:MixedSources S t) (F:IdPaths S h)
    (hv:S.VerticalWeak (decodeEntry S ht h F))
    (i j:Fin S.n) (hij:i<j) (x:ℕ)
    (hP:sourceX S i≤x∧x≤S.L i.val) (hQ:sourceX S j≤x∧x≤S.L j.val):
    absHi _ _ (F i) x hP<absLo _ _ (F j) x hQ := by
  let a:=i.val
  let b:=j.val
  have hab:a<b:=hij
  have hvalid (k:ℕ) (hk:a≤k∧k≤b): k<S.n:=by have hj:=j.isLt;omega
  let v (k:ℕ) (hk:a≤k∧k≤b):Fin S.n:=⟨k,hvalid k hk⟩
  have hbounds (k:ℕ) (hk:a≤k∧k≤b):sourceX S (v k hk)≤x∧x≤S.L k:=by
    constructor
    · have hh:i≤v k hk:=hk.1
      exact (sourceX_antitone S hh).trans hP.1
    · have hh:v k hk≤ j:=hk.2
      exact hQ.2.trans ((shapeSink_x_strict S t).antitone hh)
  let lo (k:ℕ):ℕ:=if hk:a≤k∧k≤b then
    absLo _ _ (F (v k hk)) x (hbounds k hk) else 0
  let hi (k:ℕ):ℕ:=if hk:a≤k∧k≤b then
    absHi _ _ (F (v k hk)) x (hbounds k hk) else 0
  have hnext (k:ℕ) (hk:a≤k) (hk':k<b):hi k<lo (k+1):=by
    have hh:a≤k∧k≤b:=⟨hk,by omega⟩
    have hh':a≤k+1∧k+1≤b:=⟨by omega,by omega⟩
    change (if hk:a≤k∧k≤b then absHi _ _ (F (v k hk)) x (hbounds k hk) else 0) <
      (if hk:a≤k+1∧k+1≤b then absLo _ _ (F (v (k+1) hk)) x (hbounds (k+1) hk) else 0)
    rw [dite_eq_left hh,dite_eq_left hh']
    exact gap_adjacent S ht h F hv _ _ rfl x (hbounds k hh) (hbounds (k+1) hh')
  have hlohi (k:ℕ) (hk:a≤k∧k≤b):lo k≤hi k:=by
    change (if hk:a≤k∧k≤b then absLo _ _ (F (v k hk)) x (hbounds k hk) else 0)≤
      (if hk:a≤k∧k≤b then absHi _ _ (F (v k hk)) x (hbounds k hk) else 0)
    rw [dite_eq_left hk,dite_eq_left hk]
    exact colLo_le_colHi _ _ _ _
  have hchain (k:ℕ) (hk:a<k) (hk':k≤b):hi a<lo k:=by
    induction k with
    | zero => omega
    | succ k ih =>
      by_cases he:k=a
      · subst k
        exact hnext a le_rfl (by omega)
      · exact lt_trans (lt_of_lt_of_le (ih (by omega) (by omega)) (hlohi k ⟨by omega,by omega⟩))
          (hnext k (by omega) (by omega))
  have hh:=hchain b hab le_rfl
  have ha':a≤a∧a≤b:=⟨le_rfl,hab.le⟩
  have hb':a≤b∧b≤b:=⟨hab.le,le_rfl⟩
  change (if hk:a≤a∧a≤b then absHi _ _ (F (v a hk)) x (hbounds a hk) else 0)<
    (if hk:a≤b∧b≤b then absLo _ _ (F (v b hk)) x (hbounds b hk) else 0) at hh
  rw [dite_eq_left ha',dite_eq_left hb'] at hh
  exact hh

theorem disjoint_of_decode_vertical (S:Shape) {t:ℕ} (ht:0<t) (h:MixedSources S t)
    (F:IdPaths S h) (hv:S.VerticalWeak (decodeEntry S ht h F)):
    DisjointPaths (shapeSrc S h) (shapeSink S t) F := by
  intro hd
  obtain ⟨s,i,j,hij,hi,hj,he⟩:=hd
  exact path_pair_gap_disjoint (shapeSrc S h i) (shapeSink S t i)
    (shapeSrc S h j) (shapeSink S t j) (F i) (F j)
    (fun x hP hQ=>gap_all S ht h F hv i j hij x hP hQ) s hi hj he

#print axioms disjoint_of_decode_vertical
end
end FMPShifted
