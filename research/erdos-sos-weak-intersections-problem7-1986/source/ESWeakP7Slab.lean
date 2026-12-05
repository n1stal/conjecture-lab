module
public import ESWeakP7SlabNumeric
public import ESWeakP7SparseFinal
public import ESWeakP7Geometry

@[expose] public section
noncomputable section
namespace ErdosSos1986.P7
open Finset
open scoped Classical
set_option maxHeartbeats 1500000
set_option maxRecDepth 4000

/-- Every relatively small subset of a good slab has the uniform
hereditary square-root independent-set lower bound. -/
theorem slab_independent {m L:ℕ} {G:Finset (Finset (Vertex m))}
    (hG:Good m G) (hL:firstLevel≤L) {S:Finset (Vertex m)} (hS:S⊆slab m L)
    (hsize:S.card≤2^16*slabUnit L) :
    ∃ I⊆S,Independent G I ∧ S.card≤slabConstant^2*I.card^2 := by
  classical
  by_cases hsmall:L^2*S.card≤slabUnit L
  · exact small_slab_independent hG hL hS hsmall
  · let s:=S.card
    let Q:=2^(8*L)
    let p:=slabProb L
    let D:=512*L*s/Q+1
    let d:=2^(2*L)
    let K:=4*D/d+1
    have hn:=large_slab_numeric (s:=s) hL (lt_of_not_ge hsmall)
    change (L:ℚ)≤p*s ∧ (512:ℚ)*p*s≤D ∧ (D:ℚ)≤513*p*s ∧
      0<D ∧ d≤D ∧ 0<d ∧ 0<K ∧ 4*D≤d*K ∧ K*d≤5*D ∧
      64*(p+(L:ℚ)/D)≤1/((d:ℚ)^2) at hn
    obtain ⟨hps,hDlo,hDhi,hDpos,hdD,hdpos,hKpos,hDK,hKD,hloc⟩:=hn
    have hden:=hG.2.2.1 L hL S hS
    have hbudget:4*edgeCount G S≤D*S.card:=by
      have hsq:(L:ℚ)*s≤p*(s:ℚ)^2:=by
        nlinarith [mul_le_mul_of_nonneg_right hps (show (0:ℚ)≤s by positivity)]
      have hdd:512*p*(s:ℚ)^2≤(D:ℚ)*s:=by
        nlinarith [mul_le_mul_of_nonneg_right hDlo (show (0:ℚ)≤s by positivity)]
      change (edgeCount G S:ℚ)≤64*(p*(s:ℚ)^2+(L:ℚ)*s) at hden
      have hh:(4:ℚ)*(edgeCount G S:ℚ)≤(D:ℚ)*s:=by nlinarith
      exact_mod_cast hh
    obtain ⟨H,hHS,hhalf,hdeg⟩:=degree_prune hG.1 S D hDpos hbudget
    have hNbr (v:Vertex m) (hv:v∈H):
        (edgeCount G (neighbors G H v):ℚ)≤(D:ℚ)^2/(d:ℚ)^2 := by
      have hsub:(neighbors G H v)⊆slab m L:=(neighbors_subset G H v).trans (hHS.trans hS)
      have hh:=hG.2.2.1 L hL (neighbors G H v) hsub
      have hc:((neighbors G H v).card:ℚ)≤D:=by exact_mod_cast hdeg v hv
      have hnon:(0:ℚ)≤p:=(slabProb_pos hL).le
      have hsq:((neighbors G H v).card:ℚ)^2≤(D:ℚ)^2:=by nlinarith
      have hbound:(edgeCount G (neighbors G H v):ℚ)≤64*(p*(D:ℚ)^2+(L:ℚ)*D):=by
        change _≤64*(p*((neighbors G H v).card:ℚ)^2+(L:ℚ)*(neighbors G H v).card) at hh
        nlinarith [mul_le_mul_of_nonneg_left hsq hnon,
          mul_le_mul_of_nonneg_left hc (show (0:ℚ)≤L by positivity)]
      have hDq:(0:ℚ)<D:=by exact_mod_cast hDpos
      have hmul:=mul_le_mul_of_nonneg_right hloc (show (0:ℚ)≤(D:ℚ)^2 by positivity)
      have he:64*(p+(L:ℚ)/D)*(D:ℚ)^2=64*(p*(D:ℚ)^2+(L:ℚ)*D):=by
        field_simp [hDq.ne']
      rw [he] at hmul
      exact hbound.trans (by simpa [div_eq_mul_inv,mul_assoc,mul_comm,mul_left_comm] using hmul)
    have htri:4*triangleCount G H≤H.card*K^2:=by
      have htri0:=triangle_neighborhood_bound G H
      have htriQ:(3:ℚ)*(triangleCount G H:ℚ)≤∑v∈H,(edgeCount G (neighbors G H v):ℚ):=by exact_mod_cast htri0
      have hsum:(∑v∈H,(edgeCount G (neighbors G H v):ℚ))≤(H.card:ℚ)*((D:ℚ)^2/(d:ℚ)^2):=by
        calc
          _≤∑v∈H,(D:ℚ)^2/(d:ℚ)^2:=sum_le_sum hNbr
          _=_:=by simp [nsmul_eq_mul]
      have hdq:(0:ℚ)<d:=by exact_mod_cast hdpos
      have hDKq:(4:ℚ)*D≤(d:ℚ)*K:=by exact_mod_cast hDK
      have h1:(4:ℚ)*D^2≤(d:ℚ)^2*(K:ℚ)^2:=by
        have hs:=mul_self_le_mul_self (show (0:ℚ)≤4*D by positivity) hDKq
        nlinarith
      have h2:4*((D:ℚ)^2/(d:ℚ)^2)≤(K:ℚ)^2:=by
        field_simp [hdq.ne']
        nlinarith
      have hh:(4:ℚ)*(triangleCount G H:ℚ)≤(H.card:ℚ)*(K:ℚ)^2:=by
        nlinarith [mul_le_mul_of_nonneg_left h2 (show (0:ℚ)≤H.card by positivity)]
      exact_mod_cast hh
    obtain ⟨I,hI,hInd,hIc⟩:=sparse_independent G H D K d L hG.1 hdeg htri hDK hKpos hdpos (by rfl)
    refine ⟨I,hI.trans hHS,hInd,?_⟩
    have hcard1:s*L≤160*D*I.card:=by
      calc
        _≤(2*H.card)*L:=Nat.mul_le_mul_right _ hhalf
        _=2*(H.card*L):=by ring
        _≤2*(16*K*d*I.card):=Nat.mul_le_mul_left _ hIc
        _≤_:=by nlinarith [Nat.mul_le_mul_right I.card hKD]
    have hcardQ:(s:ℚ)*L≤160*(D:ℚ)*I.card:=by exact_mod_cast hcard1
    have hspos:0<s:=by
      by_contra! hs
      have hz:s=0:=by omega
      exact hsmall (by simp [s] at hz; simp [hz])
    have hsq:(0:ℚ)<s:=by exact_mod_cast hspos
    have hLq:(0:ℚ)<L:=by unfold firstLevel at hL;exact_mod_cast (show 0<L by omega)
    have hQq:(0:ℚ)<Q:=by positivity
    have hpeq:p=(L:ℚ)/Q:=by simp [p,slabProb,Q]
    have hboundQ:(Q:ℚ)≤82080*(I.card:ℚ):=by
      have hmul: (s:ℚ)*L≤160*(513*p*s)*(I.card:ℚ):=hcardQ.trans (by
        nlinarith [mul_le_mul_of_nonneg_right hDhi (show (0:ℚ)≤160*I.card by positivity)])
      rw [hpeq] at hmul
      field_simp [hQq.ne'] at hmul
      linarith only [hmul]
    have hbound:Q≤82080*I.card:=by exact_mod_cast hboundQ
    have hpow:slabUnit L=Q^2:=by dsimp [slabUnit,Q];rw [←pow_mul];ring
    have hsize':S.card≤(256*Q)^2:=by rw [hpow] at hsize; simpa [mul_pow] using hsize
    have hlast:256*Q≤slabConstant*I.card:=by
      calc
        _≤256*(82080*I.card):=Nat.mul_le_mul_left _ hbound
        _≤_:=by unfold slabConstant;norm_num;nlinarith
    exact hsize'.trans (by simpa [mul_pow] using Nat.pow_le_pow_left hlast 2)

end ErdosSos1986.P7
#print axioms ErdosSos1986.P7.slab_independent
