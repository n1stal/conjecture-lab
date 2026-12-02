module
public import GreedyLevels
public import FieldCodeBridge
@[expose] public section
namespace CoordinateMulti
noncomputable section
open Set Matroid Finset
open FulcherCoordinate
set_option linter.unusedSectionVars false
variable {E B:Type*} [Fintype E] [DecidableEq E] [Fintype B] [DecidableEq B]

def fiberCard (X:Finset (E×B))(e:E):ℕ := (univ.filter (fun b=> (e,b)∈X)).card

def level (X:Finset (E×B))(j:ℕ):Set E:={e | j<fiberCard X e}

theorem fiber_le (X:Finset (E×B))(e:E):fiberCard X e≤Fintype.card B:=Finset.card_le_univ _

theorem level_anti (X:Finset (E×B)):Antitone (level X) := by
  intro i j hij e he
  exact lt_of_le_of_lt hij he

theorem fiber_compl (X:Finset (E×B))(e:E):
    fiberCard Xᶜ e=Fintype.card B-fiberCard X e := by
  unfold fiberCard
  have h:(univ.filter (fun b:B=>(e,b)∈Xᶜ))=(univ.filter (fun b:B=>(e,b)∈X))ᶜ:=by
    ext b;simp
  rw [h,Finset.card_compl]

theorem level_compl_rev (X:Finset (E×B))(j:Fin (Fintype.card B)):
    level Xᶜ j.rev.val=(level X j.val)ᶜ := by
  ext e
  change j.rev.val<fiberCard Xᶜ e ↔ ¬j.val<fiberCard X e
  rw [fiber_compl]
  have h:=fiber_le X e
  rw [Fin.val_rev]
  omega

theorem card_over_fibers (X:Finset (E×B))(I:Finset E):
    (X.filter (fun p=>p.1∈I)).card=∑e∈I,fiberCard X e := by
  classical
  rw [show X.filter (fun p=>p.1∈I) = univ.filter (fun p=>p∈X∧p.1∈I) from by ext p;simp]
  rw [Finset.card_filter,Fintype.sum_prod_type]
  unfold fiberCard
  rw [←show (univ.filter (fun e:E=>e∈I))=I from by ext e;simp,Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro e _
  by_cases he:e∈I <;> simp [he]

theorem layer_count (X:Finset (E×B))(I:Finset E):
    ∑j∈Finset.range (Fintype.card B),(I.filter (fun e=>j<fiberCard X e)).card=
       (X.filter (fun p=>p.1∈I)).card := by
  rw [card_over_fibers]
  simp_rw [Finset.card_filter (fun e:E=>_ < fiberCard X e) I]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro e he
  rw [←Finset.card_filter]
  have h: (range (Fintype.card B)).filter (fun j=>j<fiberCard X e)=range (fiberCard X e):=by
    ext j
    simp only [mem_filter,Finset.mem_range]
    exact ⟨And.right,fun hj=>⟨lt_of_lt_of_le hj (fiber_le X e),hj⟩⟩
  rw [h,card_range]

end
end CoordinateMulti
