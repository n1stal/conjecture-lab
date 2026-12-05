module
public import FSSSingletonBound
public import FSSCoarsePivot
public import FSSCoarseR1
public import FSSSingletonR1Factor
public import FSSFaceFactorConstant
public import FSSProduct
@[expose] public section
namespace FSS1986
open Finset
open scoped Classical

theorem singleton_face_explicit {k m r:ℕ} (hk:2≤k) (hm:0<m) (hr:r<k)
    (A:Finset (Fin (m*k+r)→Bool)) (hA:CubeAgree k A)
    (hc:A.card=2^(m*k+r-k)) : IntervalFace k A := by
  classical
  let hpos:0<k:=by omega
  by_cases h0:r=0
  · subst r
    let F:=coarseFamily hpos A
    let head:=coarseHead k m 0 hpos hm
    have hF : CyclicMax k F:=coarse_family_max hm hA hc
    have hProd : FullProductShape F := by
      apply full_product_of_all_agree head
      · intro w hw u hu i
        obtain ⟨s,hs⟩:=hF.1 w hw u hu
        exact hs i (by rw [show run s k=univ by simpa using run_all s]; simp)
      · simpa using hF.2
    obtain ⟨H,hH,hMem⟩:=hProd
    exact coarse_full_pivot hk hm A hA H hH hMem
  by_cases h1:r=1
  · subst r
    let F:=coarseFamily hpos A
    let head:=coarseHead k m 1 hpos hm
    have hF : CyclicMax k F:=coarse_family_max hm hA hc
    obtain ⟨j,c,hSlice,hLocal⟩:=edge_field_of_cyclic_max head hk rfl hF
    obtain ⟨a,ha,H,G,hH,hG,hMem⟩:=
      r1_factor (by omega : 3≤k+1) head F (r1Tail k)
        (r1_tail_input_const hpos hm) j c hSlice hLocal
        (r1_fine_marker hpos hm hA)
    let T:Finset (Fin (k+1)):=univ \ {a,r1Tail k}
    have hT:T.card=k-1 := by
      have hEq:(univ\({a,r1Tail k}:Finset (Fin (k+1)))).card+({a,r1Tail k}:Finset (Fin (k+1))).card=
        (univ:Finset (Fin (k+1))).card :=
        Finset.card_sdiff_add_card_eq_card (subset_univ _)
      have hp:({a,r1Tail k}:Finset (Fin (k+1))).card=2:=by simp [ha]
      rw [hp,card_univ,Fintype.card_fin] at hEq
      change T.card+2=k+1 at hEq
      omega
    exact coarse_pair_pivot hk hm A hA T hT ha (by simp [T]) (by simp [T]) H G hH hG hMem
  · let F:=coarseFamily hpos A
    let head:=coarseHead k m r hpos hm
    obtain ⟨L,c,hFace⟩:=coarse_eq_faces hpos hm hr A hA hc
    have hAgree : CyclicAgree k F:=coarse_family_agree hm hA
    obtain ⟨s,H,G,hH,hG,hMem⟩:=face_system_middle head
      (by omega : 5≤k+r) hk (by omega : k+2≤k+r) hAgree L c hFace
    let T:=coreRun s k
    have hT:T.card=k-1:=run_card _ (by omega)
    obtain ⟨haT,hbT,hab⟩:=coreRun_endpoints_out hpos (by omega : k<k+r) s
    exact coarse_pair_pivot hk hm A hA T hT hab haT hbT H G hH hG hMem

theorem singleton_face {l k:ℕ} (hk:2≤k) (hkl:k≤l)
    (A:Finset (Fin l→Bool)) (hA:CubeAgree k A)
    (hc:A.card=2^(l-k)) : IntervalFace k A := by
  obtain ⟨m,r,hm,hr,hl⟩ : ∃m r:ℕ,0<m∧r<k∧l=m*k+r := by
    refine ⟨l/k,l%k,Nat.div_pos hkl (by omega),Nat.mod_lt _ (by omega),?_⟩
    simpa [Nat.mul_comm,Nat.add_comm] using (Nat.mod_add_div l k).symm
  subst l
  exact singleton_face_explicit hk hm hr A hA hc

theorem middle_of_cyclic_max {q k:ℕ} {V:Fin q→Type*}
    [∀i,Fintype (V i)] [∀i,DecidableEq (V i)] (head:∀i,V i)
    (hq:5≤q) (hk:2≤k) (hkl:k+2≤q) {F:Finset (Word V)} (hF:CyclicMax k F) :
    MiddleShape k F := by
  classical
  have hB : ∀x:Input V head,(slice head F x).card≤2^(q-k) :=
    fun x=>singleton_bound (by omega) (by omega) _ (slice_cubeAgree head hF.1 x)
  have hC:=slice_card_eq_of_cyclicMax head (by omega : k≤q) hF hB
  have hf : ∀x:Input V head,IntervalFace k (slice head F x) :=
    fun x=>singleton_face hk (by omega) _ (slice_cubeAgree head hF.1 x) (hC x)
  choose L c hc using hf
  exact face_system_middle head hq hk hkl hF.1 L c hc

end FSS1986
