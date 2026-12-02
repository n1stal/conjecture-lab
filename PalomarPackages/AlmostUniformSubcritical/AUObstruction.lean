module
public import AUObstructionCore
public import AUCoords
@[expose] public section
namespace PureMulti
open Module Submodule LinearMap Set Classical
noncomputable section

variable {F:Type*}[Field F]

/-- There is no linear rank-metric code of dimension k*m and unique minimum-rank
column support when m=n-1 and 1<k<m. This proof uses only linear algebra. -/
theorem au_no_linear_code (m n k:ℕ)(hm:m+1=n)(hk:1<k)(hk':k<m)
    (C:Submodule F ((Fin m→F)→ₗ[F](Fin n→F))) (W0:Submodule F (Fin n→F))
    (hW:finrank F W0=n-k)(hC:finrank F C=k*m)
    (hmin:∀A∈C,A≠0→n-k≤finrank F A.range)
    (hexc:∀A∈C,A≠0→finrank F A.range=n-k→A.range=W0):False := by
  obtain ⟨V,V',hV,hV',hVV',l,hl,hlV,hlV'⟩:=au_distinct_kernels F m k hk hk'
  obtain ⟨w,hw⟩:=au_score_nonzero F W0 (by rw [hW];omega)
  have hdim (Z:Submodule F (Fin m→F))(hZ:finrank F Z=k-1):n-k≤finrank F (vanishSpace C Z):=by
    have h:=vanish_finrank_lower C Z
    rw [hC,hZ,Module.finrank_fintype_fun_eq_card,Fintype.card_fin] at h
    have he:k*m=(k-1)*n+(n-k):=by
      calc
        _ = (k-1+1)*m:=by congr 1;omega
        _ = (k-1)*m+m:=by simp [Nat.add_mul]
        _ = _:=by rw [←hm,Nat.mul_add];simp;omega
    omega
  have hUV (Z:Submodule F (Fin m→F))(hZ:finrank F Z=k-1):finrank F (Fin m→F)=finrank F Z+(n-k):=by
    rw [Module.finrank_fintype_fun_eq_card,Fintype.card_fin,hZ]
    omega
  let vl:V.dualAnnihilator:=⟨l,(Submodule.mem_dualAnnihilator l).mpr (fun u hu=>hlV hu)⟩
  let vl':V'.dualAnnihilator:=⟨l,(Submodule.mem_dualAnnihilator l).mpr (fun u hu=>hlV' hu)⟩
  obtain ⟨a,ha⟩:=scoreMap_surj C V W0 (n-k) (hUV V hV) hW (hdim V hV) hmin hexc w hw vl
  obtain ⟨b,hb⟩:=scoreMap_surj C V' W0 (n-k) (hUV V' hV') hW (hdim V' hV') hmin hexc w hw vl'
  have ha' : w.comp a.val.val=l := congrArg Subtype.val ha
  have hb' : w.comp b.val.val=l := congrArg Subtype.val hb
  have ha0:a.val.val≠0:=by
    intro he
    rw [he,LinearMap.comp_zero] at ha'
    exact hl ha'.symm
  have hb0:b.val.val≠0:=by
    intro he
    rw [he,LinearMap.comp_zero] at hb'
    exact hl hb'.symm
  have hA:=vanish_nonzero_data C V W0 (n-k) (hUV V hV) hmin hexc a ha0
  have hB:=vanish_nonzero_data C V' W0 (n-k) (hUV V' hV') hmin hexc b hb0
  have hEq:=score_unique C W0 (n-k) hW hmin w hw a.val.property b.val.property hA.2.le hB.2.le (ha'.trans hb'.symm)
  exact hVV' (hA.1.symm.trans ((congrArg LinearMap.ker hEq).trans hB.1))

#print axioms au_no_linear_code
end
end PureMulti
