module
public import CausalProof.PermutationProtocol
public import Mathlib.GroupTheory.QuotientGroup.Basic
public import Mathlib.Algebra.Group.Subgroup.Lattice
public import Mathlib.Data.Fintype.EquivFin

@[expose] public section
noncomputable section
namespace CommonMonodromy
open SameOrderBox
set_option maxHeartbeats 6000000
set_option maxRecDepth 4096
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.style.haveILetI false

variable {d:ℕ → ℕ}{X Y A:Type*}

/-- The monodromy group of a normalized finite uniform permutation box. -/
def monodromy (π:X → Y → Equiv.Perm A):Subgroup (Equiv.Perm A) :=
  Subgroup.closure (Set.range (fun p:X×Y => π p.1 p.2))

lemma generator_mem (π:X → Y → Equiv.Perm A)(x:X)(y:Y):
    π x y∈monodromy π :=
  Subgroup.subset_closure ⟨(x,y),rfl⟩

/-- Actual orbit of a base label, with the faithful action quotient
rather than the possibly much larger ambient monodromy group. -/
def Orbit (G:Subgroup (Equiv.Perm A))(a:A) :=
  {b:A // ∃ g:G,g.val a=b}

def orbitPerm (G:Subgroup (Equiv.Perm A))(a:A)(g:G):Equiv.Perm (Orbit G a) where
  toFun b:=⟨g.val b.val,by
    obtain ⟨h,hh⟩:=b.property
    exact ⟨g*h,by change g.val (h.val a)=g.val b.val;rw [hh]⟩⟩
  invFun b:=⟨g.val.symm b.val,by
    obtain ⟨h,hh⟩:=b.property
    exact ⟨g⁻¹*h,by change g.val.symm (h.val a)=g.val.symm b.val;rw [hh]⟩⟩
  left_inv b:=Subtype.ext (g.val.symm_apply_apply b.val)
  right_inv b:=Subtype.ext (g.val.apply_symm_apply b.val)

def orbitAction (G:Subgroup (Equiv.Perm A))(a:A):G →*Equiv.Perm (Orbit G a) where
  toFun:=orbitPerm G a
  map_one':=by ext b;apply Subtype.ext;rfl
  map_mul' g h:=by ext b;apply Subtype.ext;rfl

abbrev OrbitGroup (G:Subgroup (Equiv.Perm A))(a:A) := (orbitAction G a).range

def joined (P:GProtocol d X Y A)(π:X → Y → Equiv.Perm A)
    (x0:X)(hA:gDense P.alice)(n:ℕ):Subgroup (triangle d n × Equiv.Perm A) :=
  respectingPairs P x0 hA n ⊓
    (monodromy π).comap (MonoidHom.snd (triangle d n) (Equiv.Perm A))

def joinedFirst (P:GProtocol d X Y A)(π:X → Y → Equiv.Perm A)
    (x0:X)(hA:gDense P.alice)(n:ℕ):
    joined P π x0 hA n →*triangle d n :=
  (MonoidHom.fst (triangle d n) (Equiv.Perm A)).comp
    (joined P π x0 hA n).subtype

def joinedSecond (P:GProtocol d X Y A)(π:X → Y → Equiv.Perm A)
    (x0:X)(hA:gDense P.alice)(n:ℕ):
    joined P π x0 hA n →*monodromy π where
  toFun h:=⟨h.val.2,h.property.2⟩
  map_one':=rfl
  map_mul' _ _:=rfl

theorem joinedSecond_surj (P:GProtocol d X Y A)(π:X → Y → Equiv.Perm A)
    (x0:X)(y0:Y)(hn:Normalized π x0 y0)(hA:gDense P.alice)
    (hB:gDense P.bob)(hP:Legal P π)(n:ℕ):
    Function.Surjective (joinedSecond P π x0 hA n) := by
  let H:=joined P π x0 hA n
  let S: H →*Equiv.Perm A:=
    (MonoidHom.snd (triangle d n) (Equiv.Perm A)).comp H.subtype
  have hle:monodromy π ≤ S.range:=by
    rw [monodromy,Subgroup.closure_le]
    rintro σ ⟨⟨x,y⟩,rfl⟩
    let T:=gLoop P x0 y0 x y
    have ht:Respects P x0 T (π x y):=loop_respects P π x0 y0 hn hA hB hP x y
    have hp:(ofShift d (T.map n),π x y)∈H:=
      ⟨⟨T,rfl,ht⟩,generator_mem π x y⟩
    exact ⟨⟨_,hp⟩,rfl⟩
  intro σ
  obtain ⟨p,hp⟩:=hle σ.property
  exact ⟨p,Subtype.ext hp⟩

/-- Trivial finite history action must give trivial action on the entire
orbit of an actually read base label. Conjugate by every preimage of a
monodromy element to move that label through the orbit. -/
theorem orbit_kernel_inclusion (P:GProtocol d X Y A)(π:X → Y → Equiv.Perm A)
    (x0:X)(y0:Y)(hn:Normalized π x0 y0)(hA:gDense P.alice)
    (hB:gDense P.bob)(hP:Legal P π)
    {n:ℕ}(s:History d n)(a:A)(ha:P.alice.output x0 n s=some a):
    (joinedFirst P π x0 hA n).ker ≤
      (((orbitAction (monodromy π) a).rangeRestrict).comp
        (joinedSecond P π x0 hA n)).ker := by
  let F:=joinedFirst P π x0 hA n
  let S:=joinedSecond P π x0 hA n
  have hSur:=joinedSecond_surj P π x0 y0 hn hA hB hP n
  intro h hh
  have hf:F h=1:=MonoidHom.mem_ker.mp hh
  apply MonoidHom.mem_ker.mpr
  apply Subtype.ext
  apply Equiv.ext
  intro b
  apply Subtype.ext
  obtain ⟨g,hg⟩:=b.property
  obtain ⟨k,hk⟩:=hSur g
  let z:=k⁻¹*h*k
  have hz:F z=1:=by simp [z,hf]
  have hzpair:((1:triangle d n),(S z).val)∈respectingPairs P x0 hA n:=by
    have hp:=z.property.1
    have hfirst:z.val.1=1:=hz
    change (z.val.1,z.val.2)∈respectingPairs P x0 hA n at hp
    rw [hfirst] at hp
    exact hp
  have hfix:=pair_kernel_fixes P x0 hA s a ha (S z).val hzpair
  change S k=g at hk
  have hS:S z=g⁻¹*(S h)*g:=by simp [z,hk]
  rw [hS] at hfix
  change g.val.symm ((S h).val (g.val a))=a at hfix
  have hfix':(S h).val (g.val a)=g.val a:=
    (g.val.symm_apply_eq.mp hfix)
  change (S h).val b.val=b.val
  rwa [←hg]

/-- A genuine finite halting cylinder forces the faithful orbit
monodromy to be a quotient of a finite subgroup of the triangular
resource-prefix group. Hence the orbit group is solvable. -/
theorem halted_orbit_solvable (P:GProtocol d X Y A)(π:X → Y → Equiv.Perm A)
    (x0:X)(y0:Y)(hn:Normalized π x0 y0)(hA:gDense P.alice)
    (hB:gDense P.bob)(hP:Legal P π)
    {n:ℕ}(s:History d n)(a:A)(ha:P.alice.output x0 n s=some a):
    Group.IsSolvable (OrbitGroup (monodromy π) a) := by
  let F:=joinedFirst P π x0 hA n
  let S:=((orbitAction (monodromy π) a).rangeRestrict).comp
      (joinedSecond P π x0 hA n)
  have hker:F.ker ≤ S.ker:=orbit_kernel_inclusion P π x0 y0 hn hA hB hP s a ha
  let M:=QuotientGroup.lift F.ker S hker
  have hS:Function.Surjective S:=
    (MonoidHom.rangeRestrict_surjective _).comp
      (joinedSecond_surj P π x0 y0 hn hA hB hP n)
  have hM:Function.Surjective M:=by
    intro v
    obtain ⟨h,rfl⟩:=hS v
    exact ⟨QuotientGroup.mk h,rfl⟩
  letI : Group.IsSolvable (triangle d n):=triangle_solvable d n
  let E:=QuotientGroup.quotientKerEquivRange F
  letI : Group.IsSolvable (_⧸F.ker):=
    Group.isSolvable_of_isSolvable_injective (f:=E.toMonoidHom) E.injective
  exact Group.isSolvable_of_surjective hM

theorem halted_orbit_card_dvd (P:GProtocol d X Y A)(π:X → Y → Equiv.Perm A)
    (x0:X)(y0:Y)(hn:Normalized π x0 y0)(hA:gDense P.alice)
    (hB:gDense P.bob)(hP:Legal P π)
    {n:ℕ}(s:History d n)(a:A)(ha:P.alice.output x0 n s=some a):
    Nat.card (OrbitGroup (monodromy π) a)∣Nat.card (triangle d n) := by
  let F:=joinedFirst P π x0 hA n
  let S:=((orbitAction (monodromy π) a).rangeRestrict).comp
      (joinedSecond P π x0 hA n)
  have hker:F.ker ≤ S.ker:=orbit_kernel_inclusion P π x0 y0 hn hA hB hP s a ha
  let M:=QuotientGroup.lift F.ker S hker
  have hS:Function.Surjective S:=
    (MonoidHom.rangeRestrict_surjective _).comp
      (joinedSecond_surj P π x0 y0 hn hA hB hP n)
  have hM:Function.Surjective M:=by
    intro v
    obtain ⟨h,rfl⟩:=hS v
    exact ⟨QuotientGroup.mk h,rfl⟩
  have h:=Subgroup.card_dvd_of_surjective hM
  rw [Nat.card_congr (QuotientGroup.quotientKerEquivRange F).toEquiv] at h
  exact h.trans F.range.card_subgroup_dvd_card

/-- The exact homogeneous-resource group-theoretic condition. The
divisibility by a q-power is equivalent to all its order primes lying
among the prime divisors of q for every finite group. -/
def Admissible (q:ℕ)(G:Type*)[Group G]:Prop :=
  Group.IsSolvable G ∧ ∃ k:ℕ,Nat.card G∣q^k

theorem halted_orbit_admissible (q:ℕ)[NeZero q]
    (P:GProtocol (constantSizes q) X Y A)(π:X → Y → Equiv.Perm A)
    (x0:X)(y0:Y)(hn:Normalized π x0 y0)(hA:gDense P.alice)
    (hB:gDense P.bob)(hP:Legal P π)
    {n:ℕ}(s:History (constantSizes q) n)(a:A)(ha:P.alice.output x0 n s=some a):
    Admissible q (OrbitGroup (monodromy π) a) := by
  obtain ⟨k,hk⟩:=triangle_card_power q n
  refine ⟨halted_orbit_solvable P π x0 y0 hn hA hB hP s a ha,k,?_⟩
  rw [←hk]
  exact halted_orbit_card_dvd P π x0 y0 hn hA hB hP s a ha

#print axioms orbit_kernel_inclusion
#print axioms halted_orbit_admissible
end CommonMonodromy
