import RauzyN4.OriginalHighHitRecurrentGerm
import DifferentialGeometry.External.CanonicalTopology.Topology.Homology.ZeroHomologyMaps
import Mathlib.Topology.LocallyConstant.Basic

/-! A nontrivial clopen separation of a puncture is detected by ORIGINAL
integer relative H1. This is a necessary realizability test for pointed
carrier models, not a manifold-recognition theorem. -/
noncomputable section
open Set CategoryTheory CategoryTheory.Limits AlgebraicTopology ContinuousMap Module
open DifferentialGeometry.Topology
namespace RauzyN4.LocalH1Separation
set_option autoImplicit false
universe u
variable {X : Type u} [TopologicalSpace X]

def vertexEvaluation (f : C(X, ℤ)) : (integralSingularChains X).X 0 →ₗ[ℤ] ℤ :=
  (integralSingularChainBasis 0 X).constr (M' := ℤ) ℕ
    (fun σ => f (TopCat.toSSetObj₀Equiv σ))

theorem vertexEvaluation_simplex (f : C(X, ℤ)) (σ : integralSingularSimplex 0 X) :
    vertexEvaluation f (integralSimplexChain 0 σ) = f (TopCat.toSSetObj₀Equiv σ) := by
  rw [← integralSingularChainBasis_apply]
  exact (integralSingularChainBasis 0 X).constr_basis ℕ _ σ

theorem vertexEvaluation_vertex (f : C(X, ℤ)) (x : X) :
    vertexEvaluation f (integralVertexChain x) = f x := by
  unfold integralVertexChain
  rw [vertexEvaluation_simplex,Equiv.apply_symm_apply]

theorem continuous_int_eq_of_joined (f : C(X, ℤ)) {x y : X} (h : Joined x y) :
    f x = f y := by
  obtain ⟨p⟩ := h
  have hc : Continuous (fun t => f (p t)) := f.continuous.comp p.continuous
  have hl : IsLocallyConstant (fun t => f (p t)) :=
    (IsLocallyConstant.iff_continuous _).mpr hc
  simpa only [Path.source,Path.target] using hl.apply_eq_of_preconnectedSpace 0 1

theorem vertexEvaluation_boundary (f : C(X, ℤ)) :
    (vertexEvaluation f).comp ((integralSingularChains X).d 1 0).hom = 0 := by
  apply (integralSingularChainBasis 1 X).ext
  intro σ
  rw [integralSingularChainBasis_apply]
  change vertexEvaluation f ((integralSingularChains X).d 1 0 (integralSimplexChain 1 σ)) = 0
  rw [integralSimplexChain_boundary_one,map_sub,vertexEvaluation_simplex,vertexEvaluation_simplex]
  exact sub_eq_zero.mpr (continuous_int_eq_of_joined f ⟨(integralSimplexPath σ).symm⟩)

theorem same_H0_class_same_int_value (f : C(X, ℤ)) (x y : X)
    (h : integralZeroChainClass (integralVertexChain x) =
      integralZeroChainClass (integralVertexChain y)) : f x = f y := by
  obtain ⟨b,hb⟩ := (integralZeroChainClass_eq_iff _ _).mp h
  have hh := LinearMap.congr_fun (vertexEvaluation_boundary f) b
  change vertexEvaluation f ((integralSingularChains X).d 1 0 b) = 0 at hh
  rw [hb,map_sub,vertexEvaluation_vertex,vertexEvaluation_vertex] at hh
  exact sub_eq_zero.mp hh

theorem H0_inclusion_injective (A : Set X)
    [Subsingleton (integralRelativeHomology 1 A)] :
    Function.Injective (integralSingularHomologyMap 0 (singularSubspaceInclusion A)) := by
  intro a b hab
  apply sub_eq_zero.mp
  have hz : integralSingularHomologyMap 0 (singularSubspaceInclusion A) (a-b) = 0 := by
    rw [map_sub,hab,sub_self]
  obtain ⟨t,ht⟩ := (integralRelative_exact_subspace 0 A (a-b)).mp hz
  have ht0 : t = 0 := Subsingleton.elim _ _
  rw [ht0,map_zero] at ht
  exact ht.symm

/-- A separating discrete-valued function on A contradicts vanishing
relative H1 whenever the two points are joined in the ambient space. -/
theorem relative_one_zero_int_constant (A : Set X)
    [Subsingleton (integralRelativeHomology 1 A)]
    (f : C(A, ℤ)) (a b : A) (hab : Joined (a : X) (b : X)) : f a = f b := by
  apply same_H0_class_same_int_value f a b
  apply H0_inclusion_injective A
  rw [integralZeroChainClass_map,integralZeroChainClass_map,
    integralVertexChain_map,integralVertexChain_map]
  exact integralZeroVertexClass_eq_of_joined hab

/-- Neither side of a nontrivial clopen separation is silently discarded. -/
theorem relative_one_zero_no_clopen_split (A : Set X)
    [Subsingleton (integralRelativeHomology 1 A)]
    (U : Set A) (hU : IsClopen U) (a b : A)
    (ha : a ∈ U) (hb : b ∉ U) (hab : Joined (a : X) (b : X)) : False := by
  classical
  let f : C(A, ℤ) := ⟨U.indicator (fun _ => 1),hU.continuous_indicator continuous_const⟩
  have hh := relative_one_zero_int_constant A f a b hab
  change U.indicator (fun _ => (1:ℤ)) a = U.indicator (fun _ => (1:ℤ)) b at hh
  simp only [Set.indicator_of_mem ha,Set.indicator_of_notMem hb] at hh
  exact one_ne_zero hh

/-- A closed wedge with nonempty punctured sides forces nonzero local H1. -/
theorem no_closed_wedge (q : X)
    [Subsingleton (integralLocalHomology 1 q)]
    (A B : Set X) (hA : IsClosed A) (hB : IsClosed B)
    (hcover : A ∪ B = univ) (hinter : A ∩ B ⊆ {q})
    (a b : X) (ha : a ∈ A) (hb : b ∈ B)
    (haq : a ≠ q) (hbq : b ≠ q) (hab : Joined a b) : False := by
  let V : Set X := {q}ᶜ
  let U : Set V := Subtype.val ⁻¹' A
  have huclosed : IsClosed U := hA.preimage continuous_subtype_val
  have hcomp : Uᶜ = Subtype.val ⁻¹' B := by
    ext z
    change ¬z.val ∈ A ↔ z.val ∈ B
    constructor
    · intro hza
      have hc : z.val ∈ A ∪ B := by rw [hcover]; trivial
      exact hc.resolve_left hza
    · intro hzb hza
      have hq : z.val = q := mem_singleton_iff.mp (hinter ⟨hza,hzb⟩)
      exact z.property hq
  have huopen : IsOpen U := by
    have hc : IsClosed Uᶜ := by rw [hcomp]; exact hB.preimage continuous_subtype_val
    simpa only [compl_compl] using hc.isOpen_compl
  let aa : V := ⟨a,haq⟩
  let bb : V := ⟨b,hbq⟩
  have hbb : bb ∉ U := by
    intro hba
    exact hbq (mem_singleton_iff.mp (hinter ⟨hba,hb⟩))
  exact relative_one_zero_no_clopen_split V U ⟨huclosed,huopen⟩ aa bb ha hbb hab

end RauzyN4.LocalH1Separation
