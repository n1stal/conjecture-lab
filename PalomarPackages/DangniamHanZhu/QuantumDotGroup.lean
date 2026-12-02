module
public import QuantumGroupLower
@[expose] public section
namespace QuantumCover
noncomputable section
open Finset LinearMap
set_option linter.unusedSectionVars false
variable {V:Type*} [Fintype V] [DecidableEq V]
def characteristic : Vec V := fun _=>1
lemma dot_characteristic (x:Vec V) :
    dotForm x x=dotForm (characteristic (V:=V)) x := by
  simp only [dot_apply,characteristic,one_mul]
  apply sum_congr rfl
  intro i _
  exact (show ∀ a:K,a*a=a by decide) (x i)
lemma characteristic_norm : dotForm (characteristic (V:=V)) characteristic=(Fintype.card V:K) := by
  simp [dot_apply,characteristic]
lemma characteristic_orth_alt (P:Submodule K (Vec V)) (h:characteristic∈P) :
    (dotForm.restrict (dotForm.orthogonal P)).IsAlt := by
  intro x
  change dotForm (x:Vec V) x=0
  rw [dot_characteristic]
  exact x.2 _ h
lemma cast_even_zero {n:ℕ} (hn:Even n) : (n:K)=0 := by
  obtain ⟨k,hk⟩:=hn
  rw [hk,Nat.cast_add,zmod2_add_self]
lemma cast_odd_one {n:ℕ} (hn:Odd n) : (n:K)=1 := by
  obtain ⟨k,hk⟩:=hn
  rw [hk,Nat.cast_add,Nat.cast_mul,show ((2:ℕ):K)=0 by decide,zero_mul,zero_add,Nat.cast_one]
lemma dot_group_from_plane (P:Submodule K (Vec V)) (hP:(dotForm.restrict P).Nondegenerate)
    (hchar:characteristic∈P) (m:ℕ) (hdim:Module.finrank K (dotForm.orthogonal P)=2*m) :
    2^(2*m*m)≤Nat.card (DotIso V) := by
  have hlo:=symp_group_lower m (dotForm.restrict (dotForm.orthogonal P))
    (complement_nd dotForm dot_nondegenerate dot_refl P hP)
    (characteristic_orth_alt P hchar) hdim
  exact hlo.trans (Nat.card_le_card_of_injective (extendOrthIso dotForm dot_refl P hP)
    (extendOrthIso_injective dotForm dot_refl P hP))
lemma characteristic_line_nd (hn:Odd (Fintype.card V)) :
    (dotForm.restrict (K ∙ characteristic (V:=V))).Nondegenerate := by
  have hn':dotForm (characteristic (V:=V)) characteristic=1:=by rw [characteristic_norm,cast_odd_one hn]
  apply (dotForm.restrict_nondegenerate_iff_isCompl_orthogonal dot_refl).mpr
  exact LinearMap.BilinForm.isCompl_span_singleton_orthogonal (by rw [hn'];exact one_ne_zero)
lemma characteristic_ne_zero_odd (hn:Odd (Fintype.card V)) : characteristic (V:=V)≠0 := by
  intro h
  have hn':dotForm (characteristic (V:=V)) characteristic=1:=by rw [characteristic_norm,cast_odd_one hn]
  rw [h,LinearMap.BilinForm.zero_left] at hn'
  exact zero_ne_one hn'
lemma dot_vec_dim : Module.finrank K (Vec V)=Fintype.card V := by simp
theorem card_dotIso_lower_odd (hn:Odd (Fintype.card V)) :
    2^((Fintype.card V-1)^2/2)≤Nat.card (DotIso V) := by
  let P:=K ∙ characteristic (V:=V)
  have hP:Module.finrank K P=1:=finrank_span_singleton (characteristic_ne_zero_odd hn)
  obtain ⟨m,hm⟩:=hn
  have hW:Module.finrank K (dotForm.orthogonal P)=2*m:=by
    rw [LinearMap.BilinForm.finrank_orthogonal dot_nondegenerate,hP,dot_vec_dim]
    omega
  have h:=dot_group_from_plane P (characteristic_line_nd ⟨m,hm⟩)
    (Submodule.mem_span_singleton_self _) m hW
  have hExp:(Fintype.card V-1)^2/2=2*m*m:=by
    have hh:Fintype.card V-1=2*m:=by omega
    rw [hh]
    have he:(2*m)^2=2*(2*m*m):=by ring
    rw [he]
    omega
  simpa only [hExp] using h
lemma even_plane_injective (v:V) (hn:Even (Fintype.card V)) :
    Function.Injective (pairMap (characteristic (V:=V)) (Pi.single v (1:K))) := by
  let c:=characteristic (V:=V)
  let e:Vec V:=Pi.single v (1:K)
  have hcc:dotForm c c=0:=by rw [characteristic_norm,cast_even_zero hn]
  have hce:dotForm c e=1:=by simp [dot_apply,c,e,characteristic]
  have hec:dotForm e c=1:=by rw [dot_symm,hce]
  have hee:dotForm e e=1:=by
    classical
    simp [dot_apply,e,Pi.single_apply,mul_ite]
  intro p q hp
  have h1:=congrArg (fun z:Vec V=>dotForm c z) hp
  have h2:=congrArg (fun z:Vec V=>dotForm e z) hp
  change dotForm c (pairMap c e p)=dotForm c (pairMap c e q) at h1
  change dotForm e (pairMap c e p)=dotForm e (pairMap c e q) at h2
  simp [pairMap_apply,LinearMap.BilinForm.add_right,hcc,hce] at h1
  simp [pairMap_apply,LinearMap.BilinForm.add_right,hec,hee,h1] at h2
  exact Prod.ext h2 h1
lemma even_plane_nd (v:V) (hn:Even (Fintype.card V)) :
    (dotForm.restrict (pairSpace (characteristic (V:=V)) (Pi.single v (1:K)))).Nondegenerate := by
  let c:=characteristic (V:=V)
  let e:Vec V:=Pi.single v (1:K)
  have hcc:dotForm c c=0:=by rw [characteristic_norm,cast_even_zero hn]
  have hce:dotForm c e=1:=by simp [dot_apply,c,e,characteristic]
  have hec:dotForm e c=1:=by rw [dot_symm,hce]
  have hee:dotForm e e=1:=by
    classical
    simp [dot_apply,e,Pi.single_apply,mul_ite]
  change (dotForm.restrict (pairSpace c e)).Nondegenerate
  constructor
  · rintro ⟨x,hx⟩ hz
    obtain ⟨p,rfl⟩:=hx
    have h1:=hz ⟨c,pairSpace_left c e⟩
    have h2:=hz ⟨e,pairSpace_right c e⟩
    change dotForm (pairMap c e p) c=0 at h1
    change dotForm (pairMap c e p) e=0 at h2
    simp [pairMap_apply,hcc,hec] at h1
    simp [pairMap_apply,hce,h1] at h2
    apply Subtype.ext
    simp [pairMap_apply,h1,h2]
  · rintro ⟨x,hx⟩ hz
    obtain ⟨p,rfl⟩:=hx
    have h1:=hz ⟨c,pairSpace_left c e⟩
    have h2:=hz ⟨e,pairSpace_right c e⟩
    change dotForm c (pairMap c e p)=0 at h1
    change dotForm e (pairMap c e p)=0 at h2
    simp [pairMap_apply,LinearMap.BilinForm.add_right,hcc,hce] at h1
    simp [pairMap_apply,hec,h1] at h2
    apply Subtype.ext
    simp [pairMap_apply,h1,h2]
theorem card_dotIso_lower (hN:2≤Fintype.card V) :
    2^((Fintype.card V-2)^2/2)≤Nat.card (DotIso V) := by
  rcases Nat.even_or_odd (Fintype.card V) with he|ho
  · have hpos:0<Fintype.card V:=by omega
    obtain ⟨v⟩:=Fintype.card_pos_iff.mp hpos
    let P:=pairSpace (characteristic (V:=V)) (Pi.single v (1:K))
    have hP:Module.finrank K P=2:=by
      change Module.finrank K (LinearMap.range (pairMap characteristic (Pi.single v (1:K))))=2
      rw [LinearMap.finrank_range_of_inj (even_plane_injective v he),Module.finrank_prod]
      simp
    obtain ⟨k,hk⟩:=he
    let m:=k-1
    have hW:Module.finrank K (dotForm.orthogonal P)=2*m:=by
      rw [LinearMap.BilinForm.finrank_orthogonal dot_nondegenerate,hP,dot_vec_dim]
      dsimp [m]
      omega
    have hlo:=dot_group_from_plane P (even_plane_nd v ⟨k,hk⟩)
      (pairSpace_left _ _) m hW
    have hExp:(Fintype.card V-2)^2/2=2*m*m:=by
      have he:Fintype.card V-2=2*m:=by dsimp [m];omega
      rw [he]
      have h:(2*m)^2=2*(2*m*m):=by ring
      rw [h]
      omega
    simpa only [hExp] using hlo
  · apply (Nat.pow_le_pow_right (by decide:0<2) ?_).trans (card_dotIso_lower_odd ho)
    apply Nat.div_le_div_right
    exact Nat.pow_le_pow_left (by omega) 2
#print axioms card_dotIso_lower
end
end QuantumCover
