import EntropyUCGateWF
open scoped BigOperators
noncomputable section
namespace FranklRecovery.SetAdapter
open FranklEntropy
attribute [local instance] Classical.propDecidable
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2400000
def bitFreq {n:ℕ}(F:Finset (Fin n→Bool))(i:Fin n):ℝ:=
  (F.filter (fun x=>x i=true)).card/(F.card:ℝ)
def setFreq {X:Type}[DecidableEq X](F:Finset (Finset X))(x:X):ℝ:=
  (F.filter (fun A=>x∈A)).card/(F.card:ℝ)

theorem member_bit_mass {n:ℕ}(F:Finset (Fin n→Bool))[Nonempty F](i:Fin n):
    (push (uniformLaw F) (fun x:F=>x.val i)).mass true=bitFreq F i:=by
  rw [push_mass]
  unfold pushMass
  calc
    _ = ∑ x:F,if x.val i=true then 1/(Fintype.card F:ℝ) else 0:=by
      apply Finset.sum_congr rfl;intro x _
      by_cases hx:x.val i=true <;> simp only [hx,ite_true,uniformLaw,reduceCtorEq,ite_false]
    _ = _ := by
      rw [Fintype.card_coe]
      let f:(Fin n→Bool)→ℝ:=fun x=>if x i=true then 1/(F.card:ℝ) else 0
      change (∑ x:F,f x)=_
      rw [Finset.sum_coe_sort F f]
      unfold f bitFreq
      rw [←Finset.sum_filter]
      simp [div_eq_mul_inv]

/-- A reusable transport theorem: this is pure finite-set combinatorics and
does not import the 552-plane certificate, or even its numerical target. -/
theorem set_of_bool (c:ℝ)(solve:∀n:ℕ,∀G:Finset (Fin n→Bool),
    G.Nonempty→bitUC G→(∃a∈G,∃i:Fin n,a i=true)→∃i:Fin n,c<bitFreq G i)
    {X:Type}[DecidableEq X](F:Finset (Finset X))(hF:F.Nonempty)
    (hc:∀A∈F,∀B∈F,A∪B∈F)(hne:∃A∈F,A.Nonempty):∃x:X,c<setFreq F x:=by
  classical
  let U:=F.biUnion id
  let n:=Fintype.card U
  let e:U≃Fin n:=Fintype.equivFin U
  let enc:Finset X→Fin n→Bool:=fun A i=>decide ((e.symm i).val∈A)
  have hsub:∀A∈F,A⊆U:=by
    intro A hA x hx
    exact Finset.mem_biUnion.mpr ⟨A,hA,hx⟩
  have hinj:Set.InjOn enc (F:Set (Finset X)):=by
    intro A hA B hB h
    ext x
    by_cases hx:x∈U
    · let i:=e ⟨x,hx⟩
      have he:enc A i=enc B i:=congrFun h i
      simpa [enc,i] using he
    · have ha:x∉A:=fun h=>hx (hsub A hA h)
      have hb:x∉B:=fun h=>hx (hsub B hB h)
      simp [ha,hb]
  let G:=F.image enc
  have hG:G.Nonempty:=hF.image enc
  have hGc:bitUC G:=by
    intro a ha b hb
    obtain ⟨A,hA,rfl⟩:=Finset.mem_image.mp ha
    obtain ⟨B,hB,rfl⟩:=Finset.mem_image.mp hb
    apply Finset.mem_image.mpr
    refine ⟨A∪B,hc A hA B hB,?_⟩
    funext i
    unfold enc unionBits
    by_cases ha:(e.symm i).val∈A <;> by_cases hb:(e.symm i).val∈B <;> simp [Finset.mem_union,ha,hb]
  have hGne:∃a∈G,∃i:Fin n,a i=true:=by
    obtain ⟨A,hA,x,hx⟩:=hne
    have hxU:=hsub A hA hx
    refine ⟨enc A,Finset.mem_image_of_mem enc hA,e ⟨x,hxU⟩,?_⟩
    simp [enc,hx]
  obtain ⟨i,hi⟩:=solve n G hG hGc hGne
  let x:X:=(e.symm i).val
  refine ⟨x,?_⟩
  have hcard:G.card=F.card:=Finset.card_image_of_injOn hinj
  have hfilter:G.filter (fun a=>a i=true)=(F.filter (fun A=>x∈A)).image enc:=by
    ext a
    simp only [Finset.mem_filter,Finset.mem_image,G]
    constructor
    · rintro ⟨⟨A,hA,rfl⟩,ha⟩
      exact ⟨A,⟨hA,by simpa [enc,x] using ha⟩,rfl⟩
    · rintro ⟨A,⟨hA,hx⟩,rfl⟩
      exact ⟨⟨A,hA,rfl⟩,by simp [enc,x,hx]⟩
  have hfc:((F.filter (fun A=>x∈A)).image enc).card=(F.filter (fun A=>x∈A)).card:=
    Finset.card_image_of_injOn (by intro A hA B hB h;exact hinj (Finset.mem_filter.mp hA).1 (Finset.mem_filter.mp hB).1 h)
  unfold bitFreq at hi
  rw [hfilter,hfc,hcard] at hi
  exact hi

#print axioms member_bit_mass
#print axioms set_of_bool
end FranklRecovery.SetAdapter
