module
public import Mathlib.Algebra.EuclideanDomain.Int
public import Mathlib.Topology.Sequences
public import Mathlib.Topology.Order
public import Mathlib.Topology.Constructions
public import Mathlib.RingTheory.PrincipalIdealDomain
public import Mathlib.RingTheory.Noetherian.Basic
@[expose] public section
open Filter Set
open scoped Topology
namespace EhrhartCluster
/-- A fixed-dimensional sequence of dual lattice submodules has a subsequence
with stable membership at every character, and the entire limiting module is
contained in each member of the sequence from some point on. -/
theorem stabilize_dual {d:ℕ}(L:ℕ→Submodule ℤ (Fin d→ℤ)):
    ∃σ:ℕ→ℕ, StrictMono σ ∧ ∃M:Submodule ℤ (Fin d→ℤ),
    (∀z,∀ᶠ n in atTop,z∈L (σ n) ↔ z∈M) ∧ (∀ᶠ n in atTop,M≤L (σ n)):=by
  classical
  let c:ℕ→(Fin d→ℤ)→Bool:=fun n z=>decide (z∈L n)
  obtain ⟨f,σ,hσ,hf⟩:=SeqCompactSpace.tendsto_subseq c
  have E(z:Fin d→ℤ):∀ᶠ n in atTop, c (σ n) z=f z:=by
    have h: Tendsto (fun n=>c (σ n) z) atTop (𝓝 (f z)):=(tendsto_pi_nhds.mp hf) z
    exact h.eventually (isOpen_discrete {f z} |>.mem_nhds (Set.mem_singleton _))
  let M:Submodule ℤ (Fin d→ℤ):={
    carrier:={z|∀ᶠ n in atTop,z∈L (σ n)}
    zero_mem':=Filter.Eventually.of_forall (fun n=>(L _).zero_mem)
    add_mem':=fun {x y} hx hy=>by filter_upwards [hx,hy] with n a b;exact (L _).add_mem a b
    smul_mem':=fun a x hx=>by filter_upwards [hx] with n h;exact (L _).smul_mem a h }
  have stab(z:Fin d→ℤ):∀ᶠ n in atTop,z∈L (σ n) ↔ z∈M:=by
    by_cases hz:z∈M
    · have h:∀ᶠ n in atTop,z∈L (σ n):=hz
      filter_upwards [h] with n hn;exact ⟨fun _=>hz,fun _=>hn⟩
    · have h:f z=false:=by
        cases hh:f z with
        | false=>rfl
        | true=>apply False.elim;apply hz;change ∀ᶠ n in atTop,z∈L (σ n)
                filter_upwards [E z] with n hn;simpa [c,hh] using hn
      filter_upwards [E z] with n hn
      simp only [h,c,decide_eq_false_iff_not] at hn
      simp [hn,hz]
  refine ⟨σ,hσ,M,stab,?_⟩
  obtain ⟨S,hS⟩:=IsNoetherian.noetherian M
  have H:∀ᶠ n in atTop,∀z∈S,z∈L (σ n):=by
    apply S.eventually_all.mpr
    intro z hz
    have hM:z∈M:=hS ▸ Submodule.subset_span hz
    filter_upwards [stab z] with n hn;exact hn.mpr hM
  filter_upwards [H] with n h
  rw [←hS,Submodule.span_le]
  exact h
#print axioms stabilize_dual
end EhrhartCluster
