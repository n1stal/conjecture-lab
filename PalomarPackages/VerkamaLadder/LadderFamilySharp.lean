module

public import LadderFamilyCount
public import LadderFamilyAvoid

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 2500000
namespace VerkamaSharp
noncomputable section
open D5.S3.Combinatorics.Permutation.Verkama62Local

theorem family_avoids {k N : ℕ} (hk : 1 ≤ k) (hN : 2 ≤ N) :
    ¬HasCartesianLadder (familyPerm hk hN) (k+2) := by
  rintro ⟨g,hg⟩
  let π := familyPerm hk hN
  let f : Role (k+2) ↪ Role N := g.trans (π.symm.toEmbedding.trans (posEquiv hN).symm.toEmbedding)
  have hf : ∀ a b, roleEdge hk hN (f a) (f b) ↔ cadj a b := by
    intro a b
    unfold roleEdge cadj
    rw [← value_posAdj]
    change (valueGraph π).Adj (π (posEquiv hN (f a))) (π (posEquiv hN (f b))) ↔ _
    have he (a : Role (k+2)) : π (posEquiv hN (f a))=g a := by simp [f]
    rw [he,he]
    exact hg a b
  have hr : 2 ≤ k+2 := by omega
  obtain ⟨u,_,hum⟩ := Finset.exists_max_image (Finset.univ : Finset (Role (k+2)))
    (fun a => (f a).1.val) ⟨(⟨0,by omega⟩,false),Finset.mem_univ _⟩
  let M := (f u).1.val
  let L := (k+1)*(M/(k+1))
  have hM : M<N := (f u).1.isLt
  have hmod := Nat.mod_add_div M (k+1)
  have hmod' := Nat.mod_lt M (by omega : 0<k+1)
  have hML : L ≤ M ∧ M < L+k+1 := by dsimp [L]; omega
  have hmax (a : Role (k+2)) : (f a).1.val ≤ M := hum a (Finset.mem_univ _)
  have hleft (a b : Role (k+2)) (ha : (f a).1.val < L) (hb : (f b).1.val < L) : a=b := by
    let h : Fin N := ⟨L-1,by omega⟩
    have hval : h.val+1=L := by dsimp [h]; omega
    have hup : UpSwap k N h.val := by
      unfold UpSwap
      rw [hval]
      refine ⟨?_,by omega⟩
      dsimp [L]
      simp
    have hur : h.val < (f u).1.val := by change h.val<M; omega
    have ha' : (f a).1.val ≤ h.val := by omega
    have hb' : (f b).1.val ≤ h.val := by omega
    exact f.injective ((separator_left_only hk hN hr h hup f hf u hur a ha').trans
      (separator_left_only hk hN hr h hup f hf u hur b hb').symm)
  let code (a : Role (k+2)) : ℕ :=
    if (f a).1.val < L then 0 else 1+2*((f a).1.val-L)+(if (f a).2 then 1 else 0)
  have hc (a : Role (k+2)) : code a < 2*(k+1)+1 := by
    have h := hmax a
    dsimp [code]
    split
    · omega
    · split <;> omega
  let e (a : Role (k+2)) : Fin (2*(k+1)+1) := ⟨code a,hc a⟩
  have hei : Function.Injective e := by
    intro a b hab
    have he : code a=code b := congrArg Fin.val hab
    dsimp [code] at he
    by_cases ha : (f a).1.val < L <;> by_cases hb : (f b).1.val < L
    · exact hleft a b ha hb
    · rw [if_pos ha,if_neg hb] at he; omega
    · rw [if_neg ha,if_pos hb] at he; omega
    · rw [if_neg ha,if_neg hb] at he
      apply f.injective
      have h1 : (f a).1=(f b).1 := Fin.ext (by split at he <;> split at he <;> omega)
      have h2 : (f a).2=(f b).2 := by
        cases ha' : (f a).2 <;> cases hb' : (f b).2 <;>
          simp_all
      exact Prod.ext h1 h2
  have hcard := Fintype.card_le_of_injective e hei
  simp [Role] at hcard
  omega

theorem family_connected {k N : ℕ} (hk : 1 ≤ k) (hN : 2 ≤ N) :
    (valueGraph (familyPerm hk hN)).Connected ∧
    ∀ v, ((valueGraph (familyPerm hk hN)).induce {v}ᶜ).Connected := by
  let π := familyPerm hk hN
  have hr := (family_prefix hk hN N hN le_rfl).1
  rw [prefix_all hN] at hr
  have hd : ∀ v, ((valueGraph π).induce {v}ᶜ).Connected := by
    intro v
    have hh := EarRun.robust hr (π.symm v)
    have he : π '' (((Finset.univ.erase (π.symm v) : Finset (Fin (2*N))) : Set _)) = {v}ᶜ := by
      ext x
      simp only [Set.mem_image,Finset.mem_coe,Finset.mem_erase,Finset.mem_univ,and_true,Set.mem_compl_iff,Set.mem_singleton_iff]
      constructor
      · rintro ⟨y,hy,rfl⟩ he
        apply hy
        apply π.injective
        simpa using he
      · intro hx
        refine ⟨π.symm x,?_,π.apply_symm_apply x⟩
        intro h
        exact hx (π.symm.injective h)
    change ((valueGraph π).induce _).Connected at hh
    rw [he] at hh
    exact hh
  refine ⟨?_,hd⟩
  letI : Nonempty (Fin (2*N)) := ⟨⟨0,by omega⟩⟩
  apply SimpleGraph.Connected.mk
  intro a b
  have hcard : ({a,b} : Finset (Fin (2*N))).card < Fintype.card (Fin (2*N)) := by
    have h := Finset.card_le_two (a:=a) (b:=b)
    simp
    omega
  obtain ⟨v,_,hv⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (by simpa only [Finset.card_univ] using hcard : ({a,b} : Finset (Fin (2*N))).card < Finset.univ.card)
  simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at hv
  let a' : {x : Fin (2*N) // x ∈ ({v}ᶜ : Set _)} := ⟨a,by simpa using Ne.symm hv.1⟩
  let b' : {x : Fin (2*N) // x ∈ ({v}ᶜ : Set _)} := ⟨b,by simpa using Ne.symm hv.2⟩
  let hom : (valueGraph π).induce ({v}ᶜ : Set _) →g valueGraph π :=
    { toFun := Subtype.val, map_rel' := fun {_ _} h => h }
  exact SimpleGraph.Reachable.map hom ((hd v).preconnected a' b')

end
end VerkamaSharp
