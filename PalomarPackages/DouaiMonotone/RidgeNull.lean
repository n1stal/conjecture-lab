module
public import CellIntersection

@[expose] public section


namespace DouaiBarycentric
open DouaiStellar DouaiStar DouaiSharp MeasureTheory Set ENNReal Finset Matrix Classical
variable {k:Nat}

theorem affine_zero_measure (f:(Fin k→ℝ)→ₗ[ℝ] ℝ) (c:ℝ)
    (hn:∃ y:Fin k→ℝ,f y+c≠0) :
    volume {y:Fin k→ℝ|f y+c=0}=0 := by
  by_cases h:∃ p:Fin k→ℝ,f p+c=0
  · obtain ⟨p,hp⟩:=h
    obtain ⟨q,hq⟩:=hn
    have hproper:f.ker≠⊤ := by
      intro he
      have hqk:q-p∈f.ker := he.symm ▸ Submodule.mem_top
      change f (q-p)=0 at hqk
      rw [map_sub] at hqk
      exact hq (by linarith)
    have he:{y:Fin k→ℝ|f y+c=0}=(fun y:Fin k→ℝ=>y+(-p))⁻¹' (f.ker:Set (Fin k→ℝ)) := by
      ext y
      change f y+c=0↔f (y+(-p))=0
      rw [map_add,map_neg]
      constructor <;> intro h <;> linarith
    rw [he,measure_preimage_add_right,Measure.addHaar_submodule volume f.ker hproper]
  · have he:{y:Fin k→ℝ|f y+c=0}=∅:=Set.eq_empty_iff_forall_notMem.mpr (fun y hy=>h ⟨y,hy⟩)
    rw [he,measure_empty]

def ridgeInject (k:ℕ) : (Fin k→ℝ)→ₗ[ℝ] ℝ×(ℝ×(Fin k→ℝ)) where
  toFun y:=(0,0,y)
  map_add' _ _:=by ext <;> simp
  map_smul' _ _:=by ext <;> simp

theorem chart_affine_null {u z:L k} (C:RidgeChart u z)
    (l:RV (Dim k)→ₗ[ℝ] ℝ)
    (hne:∃ y:Fin k→ℝ,l (C.real.symm (1,0,y))≠0) :
    volume {y:Fin k→ℝ|l (C.real.symm (1,0,y))=0}=0 := by
  let f: (Fin k→ℝ)→ₗ[ℝ] ℝ:=l.comp (C.real.symm.toLinearMap.comp (ridgeInject k))
  let a:ℝ:=l (C.real.symm (1,0,0))
  have hA:∀ y:Fin k→ℝ,l (C.real.symm (1,0,y))=f y+a := by
    intro y
    have he:(1,0,y)=(ridgeInject k y)+(1,0,0) := by ext <;> simp [ridgeInject]
    rw [he,map_add,map_add]
    rfl
  have he:{y:Fin k→ℝ|l (C.real.symm (1,0,y))=0}={y|f y+a=0} := by ext y;simp [hA]
  rw [he]
  exact affine_zero_measure f a (by obtain ⟨y,hy⟩:=hne;exact ⟨y,by rwa [←hA]⟩)

theorem ridgeCells_null_inter (P:ReflexiveHV (Dim k))
    (F:Fan (L k) k) (hray:∀ r,F.ray r=r) {u z:L k} (hne:u≠z) (C:RidgeChart u z)
    {f g:Finset (L k)} (hf:f∈fullShared P F u z) (hg:g∈fullShared P F u z) (hfg:f≠g) :
    volume (ridgeCell C f∩ridgeCell C g)=0 := by
  obtain ⟨Nf,hfu,hfz⟩:=fullShared_is_wall P F hf
  obtain ⟨Ng,hgu,hgz⟩:=fullShared_is_wall P F hg
  have hcf:f.card=k+1:=(mem_filter.mp hf).2
  have hcg:g.card=k+1:=(mem_filter.mp hg).2
  have hr:∃ r∈f,r∉g := by
    by_contra! hn
    apply hfg
    exact eq_of_subset_of_card_le hn (by rw [hcf,hcg])
  obtain ⟨r,hrf,hrg⟩:=hr
  let l:RV (Dim k)→ₗ[ℝ] ℝ:=scalarMap (castVec (F.dual (insert Nf.left f) r))
  have hl:∀ x:RV (Dim k),l x=dotR (F.dual (insert Nf.left f) r) x:=fun _=>rfl
  have hnon:∃ y:Fin k→ℝ,l (C.real.symm (1,0,y))≠0 := by
    obtain ⟨y,hy,hp⟩:=exists_positive_wall_cell P F hray Nf hcf hfu hfz hne C
    exact ⟨y,by rw [hl];exact ne_of_gt (hp r hrf)⟩
  have hnull:=chart_affine_null C l hnon
  apply measure_mono_null _ hnull
  intro y hy
  let x:=C.real.symm (1,0,y)
  have hxf:x∈coneS f:=hy.1
  have hxg:x∈coneS g:=hy.2
  have he:=subCone_inter F hray Nf.left_present Ng.left_present (subset_insert _ _) (subset_insert _ _)
  have hx:x∈coneS (f∩g):=he ▸ And.intro hxf hxg
  obtain ⟨c,hc⟩:=hx
  let d:L k→ℝ:=fun a=>if a∈f∩g then c a else 0
  have hsub:f∩g⊆insert Nf.left f:=Finset.Subset.trans inter_subset_left (subset_insert _ _)
  have hre:rep (insert Nf.left f) d=x:=by unfold d;rw [rep_extend _ _ hsub,hc.2]
  change l x=0
  rw [hl,←hre,rep_eq_combo F hray,F.coeff_combo Nf.left_present (mem_insert_of_mem hrf)]
  have hrnot:r∉f∩g:=fun h=>hrg (mem_inter.mp h).2
  exact ite_eq_right hrnot

#print axioms chart_affine_null
#print axioms ridgeCells_null_inter
end DouaiBarycentric


