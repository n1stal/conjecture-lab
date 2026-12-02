module
public import AUObstruction
public import AUCoordDim
@[expose] public section
namespace PureMulti
open Module Submodule LinearMap Set Classical
noncomputable section
variable {F:Type*}[Field F]

theorem au_no_linear_code_below_n_sub_one (m n k:ℕ)(hm:0<m)(hmn:m+1<n)(hk:0<k)(hk':k<n)
    (C:Submodule F ((Fin m→F)→ₗ[F](Fin n→F))) (W0:Submodule F (Fin n→F))
    (hW:finrank F W0=n-k)(hC:finrank F C=k*m)
    (hmin:∀A∈C,A≠0→n-k≤finrank F A.range)
    (hexc:∀A∈C,A≠0→finrank F A.range=n-k→A.range=W0):False := by
  let d:=n-k
  have hd:0<d:=by dsimp[d];omega
  by_cases hdm:d≤m
  · obtain ⟨V,hV⟩:=au_kernel_of_dim F m (m-d) (by omega)
    obtain ⟨w,hw⟩:=au_score_nonzero F W0 (by rw [hW];exact hd)
    have hUV:finrank F (Fin m→F)=finrank F V+d:=by
      rw [Module.finrank_fintype_fun_eq_card,Fintype.card_fin,hV]
      omega
    have hinj:Function.Injective (scoreMap C V w):=by
      intro a b h
      have hh:w.comp a.val.val=w.comp b.val.val:=congrArg Subtype.val h
      have hE:=score_unique C W0 d hW hmin w hw a.val.property b.val.property
        (vanish_image_le C V W0 d hUV hmin hexc a) (vanish_image_le C V W0 d hUV hmin hexc b) hh
      exact Subtype.ext (Subtype.ext hE)
    have hle:=LinearMap.finrank_le_finrank_of_injective hinj
    have hAnn:=Subspace.finrank_add_finrank_dualAnnihilator_eq V
    have hA:finrank F V.dualAnnihilator=d:=by omega
    rw [hA] at hle
    have hpoor:=vanish_finrank_lower C V
    rw [hC,hV,Module.finrank_fintype_fun_eq_card,Fintype.card_fin] at hpoor
    let s:=m-d
    let e:=n-m
    have he:2≤e:=by dsimp[e];omega
    have hme:m=s+d:=by dsimp[s];omega
    have hne:n=s+d+e:=by dsimp[s,e];omega
    have hke:k=s+e:=by dsimp[s,e,d];omega
    have hbig:2*d≤d*e:=by
      rw [Nat.mul_comm 2 d]
      exact Nat.mul_le_mul_left d he
    have hprod:k*m=s*n+d*e:=by
      rw [hke,hme,hne]
      ring
    change k*m≤s*n+finrank F (vanishSpace C V) at hpoor
    omega
  · have hpos:0<finrank F C:=by rw [hC];exact Nat.mul_pos (by omega) hm
    obtain ⟨a,ha⟩:=(Module.finrank_pos_iff_exists_ne_zero (R:=F) (M:=↥C)).mp hpos
    have ha0:a.val≠0:=fun h=>ha (Subtype.ext h)
    have hlow:=hmin _ a.property ha0
    have hhigh:=LinearMap.finrank_range_le a.val
    rw [Module.finrank_fintype_fun_eq_card,Fintype.card_fin] at hhigh
    change d≤finrank F a.val.range at hlow
    omega


theorem au_no_linear_code_subcritical (m n k:ℕ)(hm:0<m)(hmn:m<n)(hk:1<k)(hk':k+1<n)
    (C:Submodule F ((Fin m→F)→ₗ[F](Fin n→F))) (W0:Submodule F (Fin n→F))
    (hW:finrank F W0=n-k)(hC:finrank F C=k*m)
    (hmin:∀A∈C,A≠0→n-k≤finrank F A.range)
    (hexc:∀A∈C,A≠0→finrank F A.range=n-k→A.range=W0):False := by
  by_cases hn:m+1=n
  · exact au_no_linear_code m n k hn hk (by omega) C W0 hW hC hmin hexc
  · exact au_no_linear_code_below_n_sub_one m n k hm (by omega) (by omega) (by omega) C W0 hW hC hmin hexc

#print axioms au_no_linear_code_below_n_sub_one
#print axioms au_no_linear_code_subcritical
end
end PureMulti
