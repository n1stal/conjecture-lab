module
public import GerlingPartition
@[expose] public section
namespace Gerling
open Classical Finset
noncomputable section
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
variable {n:ℕ}(G:Graph n)(y:ℕ)
variable (T:Finset (Fin n))(v:Fin n)

def Available (f:Special G T y) :=
  {c:Fin y // ∀ i:T,G v i.val=true→c≠f.val i}

def restrictSpecial (f:Special G (insert v T) y):Special G T y :=
  ⟨fun i=>f.val ⟨i.val,mem_insert_of_mem i.property⟩,by
    intro i j hij
    exact f.property ⟨i.val,mem_insert_of_mem i.property⟩ ⟨j.val,mem_insert_of_mem j.property⟩ hij⟩

def insertSplit (f:Special G (insert v T) y):Σ c:Special G T y,Available G y T v c :=
  ⟨restrictSpecial G y T v f,⟨f.val ⟨v,mem_insert_self _ _⟩,by
    intro i hij
    exact f.property ⟨v,mem_insert_self _ _⟩ ⟨i.val,mem_insert_of_mem i.property⟩ hij⟩⟩

def insertCombine (hSym:∀i j,G i j=G j i)(hLoop:G v v=false)
    (a:Σ c:Special G T y,Available G y T v c):Special G (insert v T) y :=
  ⟨fun i=>if hi:i.val=v then a.2.val else a.1.val ⟨i.val,(mem_insert.mp i.property).resolve_left hi⟩,by
    intro i j hij
    by_cases hi:i.val=v <;> by_cases hj:j.val=v
    · simp [hi,hj,hLoop] at hij
    · have hh:G v j.val=true:=by simpa [hi] using hij
      simpa [hi,hj] using a.2.property ⟨j.val,(mem_insert.mp j.property).resolve_left hj⟩ hh
    · have hh:G v i.val=true:=(hSym v i.val).trans (by simpa only [hj] using hij)
      simpa [hi,hj] using (a.2.property ⟨i.val,(mem_insert.mp i.property).resolve_left hi⟩ hh).symm
    · simpa [hi,hj] using a.1.property ⟨i.val,(mem_insert.mp i.property).resolve_left hi⟩
          ⟨j.val,(mem_insert.mp j.property).resolve_left hj⟩ hij⟩

theorem available_heq {c d:Special G T y} (h:c=d) (a:Available G y T v c)(b:Available G y T v d)(hv:a.val=b.val): HEq a b := by
  subst d
  exact heq_of_eq (Subtype.ext hv)

def insertSpecialEquiv (hSym:∀i j,G i j=G j i)(hLoop:G v v=false)(hv:v∉T):
    Special G (insert v T) y ≃ (Σ c:Special G T y,Available G y T v c) where
  toFun:=insertSplit G y T v
  invFun:=insertCombine G y T v hSym hLoop
  left_inv:=by
    intro f
    apply Subtype.ext
    funext i
    by_cases hi:i.val=v
    · simp [insertSplit,insertCombine,restrictSpecial,hi]
      exact congrArg f.val (Subtype.ext hi.symm)
    · simp [insertSplit,insertCombine,restrictSpecial,hi]
  right_inv:=by
    rintro ⟨c,a⟩
    have hc:restrictSpecial G y T v (insertCombine G y T v hSym hLoop ⟨c,a⟩)=c := by
      apply Subtype.ext
      funext i
      have hi:i.val≠v:=fun h=>hv (h ▸ i.property)
      simp [restrictSpecial,insertCombine,hi]
    apply Sigma.ext hc
    -- the colour at the new vertex is unchanged
    change HEq ((insertSplit G y T v (insertCombine G y T v hSym hLoop ⟨c,a⟩)).2) a
    apply available_heq G y T v hc
    simp [insertSplit,insertCombine]

def neighborSubtype (T:Finset (Fin n))(v:Fin n) := {i:↥T // G v i.val=true}

noncomputable instance neighborFintype : Fintype (neighborSubtype G T v) := by
  unfold neighborSubtype
  infer_instance

def neighborColours (f:Special G T y):Finset (Fin y) :=
  univ.image (fun i:neighborSubtype G T v=>f.val i.val)

theorem mem_neighborColours (f:Special G T y)(c:Fin y):
    c∈neighborColours G y T v f ↔ ∃i:T,G v i.val=true ∧ c=f.val i := by
  unfold neighborColours
  rw [Finset.mem_image]
  constructor
  · rintro ⟨i,_,hi⟩
    exact ⟨i.val,i.property,hi.symm⟩
  · rintro ⟨i,hi,rfl⟩
    exact ⟨⟨i,hi⟩,mem_univ _,rfl⟩

theorem available_card (f:Special G T y)(hCliq:EarlierClique G)(hmax:∀i∈T,i<v):
    Nat.card (Available G y T v f)=y-(T.filter (fun i=>G v i=true)).card := by
  have hinj:Function.Injective (fun i:neighborSubtype G T v=>f.val i.val) := by
    intro i j h
    by_contra hij
    have hi:i.val.val≠j.val.val:=fun h=>hij (Subtype.ext (Subtype.ext h))
    exact f.property i.val j.val (hCliq v _ _ (hmax _ i.val.property) (hmax _ j.val.property) hi i.property j.property) h
  have hc: (neighborColours G y T v f).card=(T.filter (fun i=>G v i=true)).card := by
    unfold neighborColours
    rw [Finset.card_image_of_injective _ hinj,Finset.card_univ]
    let e:neighborSubtype G T v ≃ ↥(T.filter (fun i=>G v i=true)) := {
      toFun:=fun i=>⟨i.val.val,mem_filter.mpr ⟨i.val.property,i.property⟩⟩
      invFun:=fun i=>⟨⟨i.val,(mem_filter.mp i.property).1⟩,(mem_filter.mp i.property).2⟩
      left_inv:=by intro i;rfl
      right_inv:=by intro i;rfl
    }
    rw [Fintype.card_congr e,Fintype.card_coe]
  let e:Available G y T v f ≃ ↥((neighborColours G y T v f)ᶜ) := {
    toFun:=fun c=>⟨c.val,mem_compl.mpr (fun h=>by
      obtain ⟨i,hi,hc⟩:=(mem_neighborColours G y T v f _).mp h
      exact c.property i hi hc)⟩
    invFun:=fun c=>⟨c.val,fun i hi h=> (mem_compl.mp c.property) ((mem_neighborColours G y T v f _).mpr ⟨i,hi,h⟩)⟩
    left_inv:=by intro i;rfl
    right_inv:=by intro i;rfl
  }
  rw [Nat.card_congr e,Nat.card_eq_fintype_card,Fintype.card_coe,Finset.card_compl,Fintype.card_fin,hc]

end
end Gerling
