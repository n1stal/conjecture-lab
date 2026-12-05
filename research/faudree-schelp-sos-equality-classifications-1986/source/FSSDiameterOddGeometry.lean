module
public import FSSDiameterParity

@[expose] public section
namespace FSS1986.DiameterProof
open Finset
open scoped Classical BigOperators
variable {α:Type*} [DecidableEq α]

def EdgeBall (S:Finset α)(r:ℕ)(j:α)(C:Finset α):Finset (Finset α):=
  S.powerset.filter (fun A=>SDist (A.erase j) (C.erase j)≤r)

@[simp] theorem mem_edgeBall {S A C:Finset α}{r:ℕ}{j:α}:
    A∈EdgeBall S r j C ↔ A⊆S∧SDist (A.erase j) (C.erase j)≤r:=by simp [EdgeBall]

theorem edgeBall_slices {S C:Finset α}{j:α}(hj:j∈S)(r:ℕ):
    (EdgeBall S r j C).nonMemberSubfamily j=Ball (S.erase j) r (C.erase j) ∧
    (EdgeBall S r j C).memberSubfamily j=Ball (S.erase j) r (C.erase j):=by
  constructor
  · ext A
    simp only [mem_nonMemberSubfamily,mem_edgeBall,mem_ball]
    constructor
    · rintro ⟨⟨hS,hD⟩,hjA⟩
      refine ⟨?_,by simpa [erase_eq_of_notMem hjA] using hD⟩
      intro x hx
      exact mem_erase.mpr ⟨fun e=>hjA (e ▸ hx),hS hx⟩
    · rintro ⟨hS,hD⟩
      have hn:j∉A:=fun h=>(mem_erase.mp (hS h)).1 rfl
      exact ⟨⟨hS.trans (erase_subset _ _),by simpa [erase_eq_of_notMem hn] using hD⟩,hn⟩
  · ext A
    simp only [mem_memberSubfamily,mem_edgeBall,mem_ball]
    constructor
    · rintro ⟨⟨hS,hD⟩,hn⟩
      refine ⟨?_,by simpa [erase_insert hn] using hD⟩
      intro x hx
      exact mem_erase.mpr ⟨fun e=>hn (e ▸ hx),hS (mem_insert_of_mem hx)⟩
    · rintro ⟨hS,hD⟩
      have hn:j∉A:=fun h=>(mem_erase.mp (hS h)).1 rfl
      exact ⟨⟨insert_subset hj (hS.trans (erase_subset _ _)),by simpa [erase_insert hn] using hD⟩,hn⟩

theorem edgeBall_card {S C:Finset α}{j:α}(hj:j∈S)(hC:C⊆S)(r:ℕ):
    (EdgeBall S r j C).card=2*(LowBall (S.erase j) r).card:=by
  obtain ⟨he0,he1⟩:=edgeBall_slices (C:=C) hj r
  have hc':C.erase j⊆S.erase j:=by
    intro x hx
    exact mem_erase.mpr ⟨(mem_erase.mp hx).1,hC (mem_erase.mp hx).2⟩
  have h:=card_memberSubfamily_add_card_nonMemberSubfamily j (EdgeBall S r j C)
  rw [he0,he1,ball_card hc'] at h
  omega

theorem toggle_center_erase {j:α} (C:Finset α):
    (sxor C {j}).erase j=C.erase j:=by
  ext x
  simp only [mem_erase,mem_sxor,mem_singleton]
  tauto

theorem toggle_center_mem {j:α}(C:Finset α):j∈sxor C {j}↔j∉C:=by
  simp

theorem parity_center_geometry {z j:α}(hjz:j≠z){U C:Finset α}
    (hzC:z∉C)(r:ℕ):
    let C':Finset α:=if (C.card+r)%2=1 then insert z (C.erase j) else C.erase j
    SDist (U.erase z) (if U.card%2=0 then C else sxor C {j})≤r ↔
      SDist (U.erase j) C'≤r := by
  classical
  dsimp only
  let A:=U.erase z
  let V:=A.erase j
  let W:=C.erase j
  let C':Finset α:=if (C.card+r)%2=1 then insert z W else W
  change SDist A (if U.card%2=0 then C else sxor C {j})≤r ↔ SDist (U.erase j) C'≤r
  have hDC : SDist A C=SDist V W+(if (j∈A↔j∈C) then 0 else 1):=sdist_split j A C
  have hDT : SDist A (sxor C {j})=SDist V W+(if (j∈A↔j∈C) then 1 else 0):=by
    rw [sdist_split j A (sxor C {j}),toggle_center_erase]
    change SDist V W+_ = _
    simp only [toggle_center_mem]
    by_cases ha:j∈A <;> by_cases hc:j∈C <;> simp [ha,hc]
  have hC'e:C'.erase z=W:=by
    have hn:z∉W:=fun h=>hzC (mem_erase.mp h).2
    by_cases h:(C.card+r)%2=1
    · simp [C',h,erase_insert hn]
    · simp [C',h,erase_eq_of_notMem hn]
  have hC'm:z∈C'↔(C.card+r)%2=1:=by
    have hn:z∉W:=fun h=>hzC (mem_erase.mp h).2
    by_cases h:(C.card+r)%2=1 <;> simp [C',h,hn]
  have hVm:(U.erase j).erase z=V:=by
    ext x
    simp only [V,A,mem_erase]
    tauto
  have hzU:z∈U.erase j↔z∈U:=by simp [mem_erase,hjz.symm]
  have hFinal:SDist (U.erase j) C'=SDist V W+
      (if (z∈U↔(C.card+r)%2=1) then 0 else 1):=by
    rw [sdist_split z (U.erase j) C',hVm,hC'e]
    simp only [hzU,hC'm]
  rw [hFinal]
  have hu:=card_split_erase U z
  have ha:=card_split_erase A j
  have hc:=card_split_erase C j
  have hjA:j∈A↔j∈U:=by simp [A,mem_erase,hjz]
  have hParity:=sdist_card_formula V W
  change U.card=A.card+(if z∈U then 1 else 0) at hu
  change A.card=V.card+(if j∈A then 1 else 0) at ha
  change C.card=W.card+(if j∈C then 1 else 0) at hc
  simp only [hjA] at ha hDC hDT
  by_cases hp:U.card%2=0
  · rw [ite_eq_left hp,hDC]
    by_cases hjU:j∈U <;> by_cases hjC:j∈C <;> by_cases hz: z∈U <;>
      by_cases hcr:(C.card+r)%2=1 <;>
      simp [hjU,hjC,hz,hcr] at hu ha hc ⊢ <;> omega
  · rw [ite_eq_right hp,hDT]
    by_cases hjU:j∈U <;> by_cases hjC:j∈C <;> by_cases hz: z∈U <;>
      by_cases hcr:(C.card+r)%2=1 <;>
      simp [hjU,hjC,hz,hcr] at hu ha hc ⊢ <;> omega

end FSS1986.DiameterProof
