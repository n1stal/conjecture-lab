module
public import FaceModel
@[expose] public section
namespace LWWReal
open Finset Submodule Module
open Classical
noncomputable section
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

variable {E V:Type*} [Fintype E] [DecidableEq E]
variable [AddCommGroup V] [Module ℝ V] [Module.Finite ℝ V]

theorem sign_preserves (a b t:ℝ) (ht:|t| < |a| / (|b| + 1)) (ha:a≠0) :
    sign3 (a+t*b)=sign3 a := by
  have hp : 0 < |b| + 1 := by positivity
  have hm:= (lt_div_iff₀ hp).mp ht
  have htb : |t*b| < |a| := by
    rw [abs_mul]
    nlinarith [abs_nonneg t,abs_nonneg b]
  rcases lt_or_gt_of_ne ha with h|h
  · have hnew : a+t*b<0 := by
      rw [abs_of_neg h] at htb
      have hu := (abs_lt.mp htb).2
      linarith
    rw [(sign3_neg_iff _).2 h,(sign3_neg_iff _).2 hnew]
  · have hnew : 0<a+t*b := by
      rw [abs_of_pos h] at htb
      have hl := (abs_lt.mp htb).1
      linarith
    rw [(sign3_pos_iff _).2 h,(sign3_pos_iff _).2 hnew]

theorem stable_signs (L:E→V→ₗ[ℝ]ℝ)(A:Finset E)(x y:V)
    (hzero:∀e∈A,L e x=0→L e y=0) :
    ∃ δ:ℝ,0<δ ∧ ∀ t:ℝ,|t|<δ→∀e∈A,sign3 (L e (x+t•y))=sign3 (L e x) := by
  induction A using Finset.induction_on with
  | empty => exact ⟨1,by norm_num,by simp⟩
  | @insert e A he ih =>
    obtain ⟨d,hd,h⟩:=ih (fun a ha=>hzero a (mem_insert_of_mem ha))
    by_cases hx:L e x=0
    · refine ⟨d,hd,fun t ht a ha=>?_⟩
      rcases mem_insert.mp ha with rfl|ha
      · have hy:=hzero a (mem_insert_self a A) hx
        simp [map_add,map_smul,hx,hy]
      · exact h t ht a ha
    · let d' := |L e x| / (|L e y| + 1)
      have hd' : 0<d' := div_pos (abs_pos.mpr hx) (by positivity)
      refine ⟨min d d',lt_min hd hd',fun t ht a ha=>?_⟩
      rcases mem_insert.mp ha with rfl|ha
      · simpa [map_add,map_smul,smul_eq_mul] using sign_preserves (L a x) (L a y) t (ht.trans_le (min_le_right _ _)) hx
      · exact h t (ht.trans_le (min_le_left _ _)) a ha

theorem sign_interpolate (a b t:ℝ) (ht:0<t)(ht':t<1)(h:sign3 a=sign3 b) :
    sign3 ((1-t)*a+t*b)=sign3 a := by
  rcases lt_trichotomy a 0 with ha|ha|ha
  · have hb : b<0 := (sign3_neg_iff _).1 (h.symm.trans ((sign3_neg_iff _).2 ha))
    rw [(sign3_neg_iff _).2 ha,(sign3_neg_iff _).2 (add_neg (mul_neg_of_pos_of_neg (by linarith) ha) (mul_neg_of_pos_of_neg ht hb))]
  · have hb : b=0 := (sign3_zero_iff _).1 (h.symm.trans ((sign3_zero_iff _).2 ha))
    simp [ha,hb]
  · have hb : 0<b := (sign3_pos_iff _).1 (h.symm.trans ((sign3_pos_iff _).2 ha))
    rw [(sign3_pos_iff _).2 ha,(sign3_pos_iff _).2 (add_pos (mul_pos (by linarith) ha) (mul_pos ht hb))]

def extendSign (L:E→V→ₗ[ℝ]ℝ)(S:Submodule ℝ V)(A:Finset E)(f:E→Fin 3)(e:E)(t:Fin 3):Prop :=
  ∃x∈S,(∀a∈A,sign3 (L a x)=f a) ∧ sign3 (L e x)=t

theorem ext_zero_only (L:E→V→ₗ[ℝ]ℝ)(S:Submodule ℝ V)(A:Finset E)(f:E→Fin 3)(e:E)
    (hf:realized L S A f)(hz:zeroSpace L S (zeros A f)≤LinearMap.ker (L e)) :
    ∀t:Fin 3,extendSign L S A f e t ↔ t=1 := by
  intro t; constructor
  · rintro ⟨x,hx,hxA,hxt⟩
    have hxZ:=realized_zero L S A f x hx hxA
    have hx0:=LinearMap.mem_ker.mp (hz hxZ)
    exact hxt.symm.trans ((sign3_zero_iff _).2 hx0)
  · rintro rfl
    obtain ⟨_,x,hx,hxA⟩:=hf
    refine ⟨x,hx,hxA,?_⟩
    exact (sign3_zero_iff _).2 (LinearMap.mem_ker.mp (hz (realized_zero L S A f x hx hxA)))

theorem ext_zero_both (L:E→V→ₗ[ℝ]ℝ)(S:Submodule ℝ V)(A:Finset E)(f:E→Fin 3)(e:E)
    (hz:¬zeroSpace L S (zeros A f)≤LinearMap.ker (L e))
    (h0:extendSign L S A f e 1) :
    extendSign L S A f e 0 ∧ extendSign L S A f e 2 := by
  have hh : ∃ y, y∈zeroSpace L S (zeros A f) ∧ y∉LinearMap.ker (L e) := by
    by_contra! h
    exact hz (fun y hy=>h y hy)
  obtain ⟨y,hy,hyn⟩:=hh
  have hy0 : L e y≠0 := fun h=>hyn (LinearMap.mem_ker.mpr h)
  have hyS := (mem_zeroSpace L S _ y).mp hy
  obtain ⟨x,hx,hxA,hxe⟩:=h0
  have hx0: L e x=0 := (sign3_zero_iff _).1 hxe
  have hsame : ∀a∈A,L a x=0→L a y=0 := by
    intro a ha hax
    apply hyS.2 a
    exact mem_filter.mpr ⟨ha,(hxA a ha).symm.trans ((sign3_zero_iff _).2 hax)⟩
  obtain ⟨d,hd,hs⟩:=stable_signs L A x y hsame
  have hsmall : |d/2|<d := by rw [abs_of_pos (by linarith)]; linarith
  have hsmall' : |-(d/2)|<d := by rw [abs_neg]; exact hsmall
  have hplus : ∀a∈A,sign3 (L a (x+(d/2)•y))=f a := fun a ha=>(hs _ hsmall a ha).trans (hxA a ha)
  have hminus : ∀a∈A,sign3 (L a (x+(-(d/2))•y))=f a := fun a ha=>(hs _ hsmall' a ha).trans (hxA a ha)
  have hp : x+(d/2)•y∈S := S.add_mem hx (S.smul_mem _ hyS.1)
  have hm : x+(-(d/2))•y∈S := S.add_mem hx (S.smul_mem _ hyS.1)
  rcases lt_or_gt_of_ne hy0 with hyN|hyP
  · refine ⟨⟨_,hp,hplus,(sign3_neg_iff _).2 ?_⟩,⟨_,hm,hminus,(sign3_pos_iff _).2 ?_⟩⟩
    · simp [map_add,map_smul,smul_eq_mul,hx0]; exact mul_neg_of_pos_of_neg (by linarith) hyN
    · simp [map_add,map_smul,smul_eq_mul,hx0]; nlinarith
  · refine ⟨⟨_,hm,hminus,(sign3_neg_iff _).2 ?_⟩,⟨_,hp,hplus,(sign3_pos_iff _).2 ?_⟩⟩
    · simp [map_add,map_smul,smul_eq_mul,hx0]; nlinarith
    · simp [map_add,map_smul,smul_eq_mul,hx0]; exact mul_pos (by linarith) hyP

theorem ext_both_zero (L:E→V→ₗ[ℝ]ℝ)(S:Submodule ℝ V)(A:Finset E)(f:E→Fin 3)(e:E)
    (hn:extendSign L S A f e 0)(hp:extendSign L S A f e 2) :
    extendSign L S A f e 1 := by
  obtain ⟨x,hx,hxA,hxe⟩:=hn
  obtain ⟨y,hy,hyA,hye⟩:=hp
  have ha := (sign3_neg_iff _).1 hxe
  have hb := (sign3_pos_iff _).1 hye
  let t:= -(L e x)/(L e y-L e x)
  have hd:0<L e y-L e x := by linarith
  have ht:0<t := div_pos (by linarith) hd
  have ht':t<1 := (div_lt_one hd).2 (by linarith)
  refine ⟨(1-t)•x+t•y,S.add_mem (S.smul_mem _ hx) (S.smul_mem _ hy),?_,(sign3_zero_iff _).2 ?_⟩
  · intro a hA
    simp only [map_add,map_smul,smul_eq_mul]
    exact (sign_interpolate _ _ t ht ht' ((hxA a hA).trans (hyA a hA).symm)).trans (hxA a hA)
  · simp only [map_add,map_smul,smul_eq_mul]
    dsimp [t]
    field_simp [ne_of_gt hd];
     ring

theorem weight_cut (L:E→V→ₗ[ℝ]ℝ)(S:Submodule ℝ V)(B:Finset E)(e:E)
    (h:¬zeroSpace L S B≤LinearMap.ker (L e)) :
    weight L S (insert e B) = -weight L S B := by
  let Z:=zeroSpace L S B
  let f : Z→ₗ[ℝ]ℝ := (L e).comp Z.subtype
  have hh : ∃ y, y∈Z ∧ y∉LinearMap.ker (L e) := by
    by_contra! hn
    exact h (fun y hy=>hn y hy)
  obtain ⟨y,hy,hyn⟩:=hh
  have hy0:L e y≠0 := fun h=>hyn (LinearMap.mem_ker.mpr h)
  have hsurj:Function.Surjective f := by
    intro a
    refine ⟨(a/(L e y))•(⟨y,hy⟩:Z),?_⟩
    simp [f,smul_eq_mul,hy0]
  have hr:=LinearMap.finrank_range_add_finrank_ker f
  rw [LinearMap.range_eq_top.mpr hsurj,finrank_top,Module.finrank_self] at hr
  have hk : f.ker = Submodule.comap Z.subtype (Z⊓LinearMap.ker (L e)) := by
    rw [Submodule.comap_inf,Submodule.comap_subtype_self,top_inf_eq]
    exact LinearMap.ker_comp _ _
  rw [hk,LinearEquiv.finrank_eq (Submodule.comapSubtypeEquivOfLe (inf_le_left : Z⊓LinearMap.ker (L e)≤Z))] at hr
  have hn : finrank ℝ Z = finrank ℝ (zeroSpace L S (insert e B))+1 := by
    rw [zeroSpace_insert]
    change 1 + finrank ℝ ↥(Z ⊓ LinearMap.ker (L e)) = finrank ℝ Z at hr
    change finrank ℝ Z = finrank ℝ ↥(Z⊓LinearMap.ker (L e))+1
    omega
  unfold weight
  change (-1:ℤ)^finrank ℝ (zeroSpace L S (insert e B)) = -((-1:ℤ)^finrank ℝ Z)
  rw [hn,pow_succ]; ring

end
end LWWReal
