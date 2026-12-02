module
public import NPEffectiveCode
public import NPExactExtension
@[expose] public section
namespace PureMulti
open Matrix Module Set Submodule
noncomputable section
set_option linter.style.haveILetI false

theorem np_code_effective_width (F:Type*)[Field F][Finite F] :
    ∃ C:Submodule F (Matrix (Fin 9) (Fin 168) F),∀U:Submodule F (Fin 9→F),
      matrixCodeRank C U=168*npQRank U := by
  classical
  obtain ⟨K,hK,hAlg,hD,hdeg⟩:=np_exact_extension F 84 (by decide)
  let :Field K:=hK
  let :Algebra F K:=hAlg
  let :FiniteDimensional F K:=hD
  let :Finite K:=Module.finite_of_finite F
  let :Fintype F:=Fintype.ofFinite F
  let :Fintype K:=Fintype.ofFinite K
  let q:=Fintype.card F
  have hq:2≤q:=Fintype.one_lt_card
  have hcard:Fintype.card K=q^84:=by rw [Module.card_eq_pow_finrank (K:=F),hdeg]
  have hbig:9477<Fintype.card K:=by
    rw [hcard]
    exact (show 9477<2^84 by decide).trans_le (Nat.pow_le_pow_left hq _)
  have hsize:6*q^81<Fintype.card K:=by
    rw [hcard,show 84=3+81 by decide,pow_add]
    have hq3:6<q^3:=(show 6<2^3 by decide).trans_le (Nat.pow_le_pow_left hq _)
    exact Nat.mul_lt_mul_of_pos_right hq3 (Nat.pow_pos (by omega))
  obtain ⟨x,hx⟩:=generic_np_of_card (K:=K) hbig
  let A:Fin 9→Matrix (Fin 6) (Fin 2) K:=npGeneric x
  choose Y hY using fun U:Submodule F (Fin 9→F)=>padded9 U
  obtain ⟨t,ht⟩:=np_specialized_same_field (algebraMap F K) A hx hsize Y hY
  let A':Fin 9→Matrix (Fin 6) (Fin 2) K:=fun e i b=>A e i b*t e
  have hd:finrank F (Fin 2→K)=168:=by
    rw [Module.finrank_pi_fintype,hdeg]
    simp
  let h:(Fin 2→K)≃ₗ[F](Fin 168→F):=((Module.finBasis F (Fin 2→K)).reindex (finCongr hd)).equivFun
  refine ⟨matrixCode h A',?_⟩
  intro U
  have he:(blockMatrix A' ((Y U).map (algebraMap F K)) (fun _=>1))=
      blockMatrix A ((Y U).map (algebraMap F K)) t:=by
    funext i jb
    change ∑e:Fin 9,(A e i jb.2*t e)*1*algebraMap F K (Y U e jb.1)=
      ∑e:Fin 9,A e i jb.2*t e*algebraMap F K (Y U e jb.1)
    simp
  rw [matrixCode_rank_eq h A' (Y U) U (hY U),he,ht,hdeg]
  ring

#print axioms np_code_effective_width
end
end PureMulti
