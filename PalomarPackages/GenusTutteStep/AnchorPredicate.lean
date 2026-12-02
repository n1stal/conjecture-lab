module
public import AnchorRequest
public import GeneralProfile
@[expose] public section
namespace GenusTutteStep
open Classical Finset Matroid
noncomputable section
set_option linter.unusedSectionVars false
variable {E:Type*}[Fintype E][DecidableEq E]

structure AnchorSpec (m:ℕ) (s:Fin m→ℕ)(l c n r:ℕ)(p:Test (m+3)→ℕ×ℕ) : Prop where
  cls_profile : ∀i:Fin m,p (Sum.inl (clsIdx m i))=(s i,1)
  cls_inter : ∀i j:Fin m,∀h:i<j,(p (interT (clsIdx m i) (clsIdx m j) (clsIdx_lt_clsIdx h))).1=0
  cls_union : ∀i j:Fin m,∀h:i<j,(p (unionT (clsIdx m i) (clsIdx m j) (clsIdx_lt_clsIdx h))).2=2
  loop_profile : p (Sum.inl (loopIdx m))=(l,0)
  coloop_profile : p (Sum.inl (coloopIdx m))=(c,c)
  complement_profile : p (Sum.inl (complementIdx m))=(n-c,r-c)
  cls_loop : ∀i:Fin m,(p (interT (clsIdx m i) (loopIdx m) (clsIdx_lt_loop i))).1=0
  cls_coloop : ∀i:Fin m,(p (interT (clsIdx m i) (coloopIdx m) (clsIdx_lt_coloop i))).1=0
  loop_coloop : (p (interT (loopIdx m) (coloopIdx m) (loop_lt_coloop m))).1=0
  coloop_complement : (p (interT (coloopIdx m) (complementIdx m) (coloop_lt_complement m))).1=0

def anchorJoin {m:ℕ}(A:Fin m→Finset E)(L C U:Finset E):Tuple E (m+3):=
  Fin.addCases A (fun i:Fin 3=>if i=0 then L else if i=1 then C else U)

@[simp] theorem anchorJoin_cls {m:ℕ}(A:Fin m→Finset E)(L C U:Finset E)(i:Fin m):
    anchorJoin A L C U (clsIdx m i)=A i:=by simp [anchorJoin,clsIdx]
@[simp] theorem anchorJoin_loop {m:ℕ}(A:Fin m→Finset E)(L C U:Finset E):
    anchorJoin A L C U (loopIdx m)=L:=by simp [anchorJoin,loopIdx]
@[simp] theorem anchorJoin_coloop {m:ℕ}(A:Fin m→Finset E)(L C U:Finset E):
    anchorJoin A L C U (coloopIdx m)=C:=by simp [anchorJoin,coloopIdx]
@[simp] theorem anchorJoin_complement {m:ℕ}(A:Fin m→Finset E)(L C U:Finset E):
    anchorJoin A L C U (complementIdx m)=U:=by simp [anchorJoin,complementIdx]

theorem anchorJoin_extract {m:ℕ}(A:Tuple E (m+3)):
    anchorJoin (fun i=>A (clsIdx m i)) (A (loopIdx m)) (A (coloopIdx m)) (A (complementIdx m))=A := by
  funext j
  refine Fin.addCases ?_ ?_ j
  · intro i
    exact anchorJoin_cls _ _ _ _ _
  · intro i
    fin_cases i
    · exact anchorJoin_loop _ _ _ _
    · exact anchorJoin_coloop _ _ _ _
    · exact anchorJoin_complement _ _ _ _

def extraPredicate {m d:ℕ}(s:Fin m→ℕ)(req:Fin d→Option (Finset (Fin m)))
    (v:Finset (Fin m)→ℕ)(p:Test ((m+3)+d)→ℕ×ℕ):Prop :=
  ∀j:Fin d,match req j with
    | none => (p (Sum.inl (Fin.natAdd (m+3) j))).1=0
    | some I => (p (Sum.inl (Fin.natAdd (m+3) j))).2=v I ∧
      (∀i:Fin m,(p (crossInter (m+3) d (clsIdx m i) j)).1=if i∈I then s i else 0) ∧
      (p (crossInter (m+3) d (loopIdx m) j)).1=0 ∧
      (p (crossInter (m+3) d (coloopIdx m) j)).1=0

def fullPredicate {m d:ℕ}(s:Fin m→ℕ)(l c n r:ℕ)(req:Fin d→Option (Finset (Fin m)))
    (v:Finset (Fin m)→ℕ)(p:Test ((m+3)+d)→ℕ×ℕ):Prop :=
  AnchorSpec m s l c n r (restrictProfile (m+3) d p) ∧ extraPredicate s req v p

def labelledRank {m:ℕ}(M:Matroid E)(A:Fin m→Finset E)(I:Finset (Fin m)):ℕ:=
  rankN M (I.biUnion A)

def extraJoin {m d:ℕ}(A:Fin m→Finset E)(req:Fin d→Option (Finset (Fin m))):Tuple E d:=
  fun j=>match req j with
    | none => ∅
    | some I => I.biUnion A

end
end GenusTutteStep
