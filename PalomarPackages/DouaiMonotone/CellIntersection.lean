module
public import RidgeChartExists

@[expose] public section


namespace DouaiBarycentric
open DouaiStellar DouaiStar DouaiSharp MeasureTheory Set ENNReal Finset Matrix Classical
variable {k:Nat}

theorem subCone_inter (F:Fan (L k) k) (hray:∀ r,F.ray r=r)
    {s t f g:Finset (L k)} (hs:s∈F.maxCones) (ht:t∈F.maxCones)
    (hf:f⊆s) (hg:g⊆t) : coneS f∩coneS g=coneS (f∩g) := by
  ext x
  constructor
  · rintro ⟨⟨c,hc⟩,⟨d,hd⟩⟩
    let a:L k→ℝ:=fun r=>if r∈f then c r else 0
    let b:L k→ℝ:=fun r=>if r∈g then d r else 0
    have ha:Feasible s x a:=by
      constructor
      · intro r hr;unfold a;split
        · exact hc.1 r ‹_›
        · norm_num
      · unfold a;rw [rep_extend s f hf,hc.2]
    have hb:Feasible t x b:=by
      constructor
      · intro r hr;unfold b;split
        · exact hd.1 r ‹_›
        · norm_num
      · unfold b;rw [rep_extend t g hg,hd.2]
    have hab:combo F.ray s a=combo F.ray t b:=by
      rw [←rep_eq_combo F hray,←rep_eq_combo F hray,ha.2,hb.2]
    have hasub:∀ r∈s,r∉t→a r=0 := by
      intro r hr hnot
      by_contra hn
      exact hnot (F.intersection s hs t ht a b ha.1 hb.1 hab r hr (lt_of_le_of_ne (ha.1 r hr) (Ne.symm hn)))
    let a':L k→ℝ:=fun r=>if r∈s∩t then a r else 0
    have hre:rep t a'=x := by
      dsimp [a']
      rw [rep_extend t (s∩t) inter_subset_right,
        rep_restrict s (s∩t) inter_subset_left a (fun r hr hn=>hasub r hr (fun h=>hn (mem_inter.mpr ⟨hr,h⟩))),ha.2]
    have hsame:∀ r∈t,a' r=b r := by
      intro r hr
      have hh:=congrArg (dotR (F.dual t r)) (hre.trans hb.2.symm)
      rw [rep_eq_combo F hray,rep_eq_combo F hray,F.coeff_combo ht hr,F.coeff_combo ht hr] at hh
      exact hh
    have hzero:∀ r∈f,r∉g→c r=0 := by
      intro r hr hnot
      by_contra hn
      have hpos:0<c r:=lt_of_le_of_ne (hc.1 r hr) (Ne.symm hn)
      have has:0<a r:=by simp [a,hr,hpos]
      have hrt:F.ray r=r:=hray r
      have hit:=F.intersection s hs t ht a b ha.1 hb.1 hab r (hf hr) has
      have hh:=hsame r hit
      simp [a',a,b,hr,hf hr,hit,hnot] at hh
      exact hn hh
    refine ⟨c,⟨fun r hr=>hc.1 r (mem_inter.mp hr).1,?_⟩⟩
    rw [rep_restrict f (f∩g) inter_subset_left c (fun r hr hn=>hzero r hr (fun h=>hn (mem_inter.mpr ⟨hr,h⟩))),hc.2]
  · intro hx
    exact ⟨inCone_mono inter_subset_left hx,inCone_mono inter_subset_right hx⟩

theorem exists_positive_wall_cell (P:ReflexiveHV (Dim k))
    (F:Fan (L k) k) (hray:∀ r,F.ray r=r) {w:Finset (L k)}
    (N:WallNeighbors F w) (hw:w.card=k+1) {u z:L k}
    (hu:NormalProfile P (insert N.left w) u)
    (hz:NormalProfile P (insert N.right w) z) (hne:u≠z) (C:RidgeChart u z) :
    ∃ y∈ridgeCell C w,∀ r∈w,0<dotR (F.dual (insert N.left w) r) (C.real.symm (1,0,y)) := by
  let H:ℝ:=∑ j:Fin (k+1),wallHeights P w hw j
  have hp:0<H:=sum_pos (fun j _=>wallHeights_pos P F hray N hw j) univ_nonempty
  let c:Fin (k+1)→ℝ:=fun _=>H⁻¹
  let x:=wallLinR w hw c
  have hn:∀ j,0≤c j:=fun _=>inv_nonneg.mpr hp.le
  have hx:x∈coneS w:=wallLinR_inCone w hw c hn
  have hzero:(C.real x).2.1=0:=wallChartReal_second_zero P F hray N hw hu hz hne C c
  have hone:(C.real x).1=1 := by
    have hh:=wallChartReal_first P F hray N hw hu hz hne C c
    rw [wallChartReal_apply] at hh
    change (C.real x).1=∑ j,wallHeights P w hw j*H⁻¹ at hh
    rw [hh,←sum_mul]
    change H*H⁻¹=1
    exact mul_inv_cancel₀ hp.ne'
  let y:Fin k→ℝ:=(C.real x).2.2
  have hchart:C.real x=(1,0,y):=Prod.ext hone (Prod.ext hzero rfl)
  have hy:C.real.symm (1,0,y)=x := by rw [←hchart,C.real.symm_apply_apply]
  refine ⟨y,by change C.real.symm (1,0,y)∈coneS w;rw [hy];exact hx,?_⟩
  intro r hr
  rw [hy]
  have hrep:x=rep w (fun _=>H⁻¹):=(wallLinR_rep w hw (fun _=>H⁻¹))
  let d:L k→ℝ:=fun a=>if a∈w then H⁻¹ else 0
  have hh:rep (insert N.left w) d=x := by
    dsimp [d]
    rw [rep_extend _ _ (subset_insert _ _),←hrep]
  rw [←hh,rep_eq_combo F hray,F.coeff_combo N.left_present (mem_insert_of_mem hr)]
  simp [d,hr,inv_pos.mpr hp]

#print axioms subCone_inter
#print axioms exists_positive_wall_cell
end DouaiBarycentric


