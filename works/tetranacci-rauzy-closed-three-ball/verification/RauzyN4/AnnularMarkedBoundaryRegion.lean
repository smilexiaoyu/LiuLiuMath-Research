import RauzyN4.AnnularDoubleFold
import RauzyN4.AnnularDoubleReturn

/-!
Relative boundary markings survive the actual copy inclusion and
continuous tower projections.  These lemmas construct the maps between
the literal relative carriers; no identification of abstract boundary
components is supplied as extra data.
-/

noncomputable section
open Set Topology Classical
open scoped ContinuousMap
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear

namespace RauzyN4.AnnularMarkedBoundaryRegion

open AnnularDoubleModel AnnularDoubleFold

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

theorem fold_mem_boundary_of_mem_wall
    (N : Geometry.SimplicialComplex ℝ E) {x : (double 3 N).space}
    (hx : x ∈ boundaryWall N) : (fold N x : E) ∈ (boundaryComplex 3 N).space := by
  obtain ⟨y, hy, hyx⟩ := hx
  have heq : (fold N x : E) = y := congrArg Subtype.val
    (fold_eq_of_value N (y := ⟨y, boundaryComplex_space_subset 3 N hy⟩) hyx.symm)
  rwa [heq]

theorem marked_mem_iff_fold_mem
    (N : Geometry.SimplicialComplex ℝ E) {x : (double 3 N).space}
    (hx : x ∈ boundaryWall N) (R : Set E) :
    x ∈ markedBoundary N R ↔ (fold N x : E) ∈ R := by
  constructor
  · rintro ⟨y, hy, hyx⟩
    have heq : (fold N x : E) = y := congrArg Subtype.val
      (fold_eq_of_value N (y := ⟨y, boundaryComplex_space_subset 3 N hy.1⟩) hyx.symm)
    rw [heq]
    exact hy.2
  · intro hR
    obtain ⟨y, hy, hyx⟩ := hx
    have heq : (fold N x : E) = y := congrArg Subtype.val
      (fold_eq_of_value N (y := ⟨y, boundaryComplex_space_subset 3 N hy⟩) hyx.symm)
    exact ⟨y, ⟨hy, heq ▸ hR⟩, hyx⟩

/-- The exact relatively clopen predicate consumed by marked annular
elimination is paid from the original manifold's literal boundary. -/
theorem marked_clopen_of_original_clopen
    (N : Geometry.SimplicialComplex ℝ E) (V R : Set E)
    (hR : IsClopen (((↑) : ↥((boundaryComplex 3 N).space ∩ V) → E) ⁻¹' R)) :
    IsClopen (((↑) : ↥(markedBoundary N V ∩ boundaryWall N) → (double 3 N).space) ⁻¹'
      markedBoundary N R) := by
  let f : ↥(markedBoundary N V ∩ boundaryWall N) → ↥((boundaryComplex 3 N).space ∩ V) :=
    fun x => ⟨(fold N x.val : E), fold_mem_boundary_of_mem_wall N x.property.2,
      (marked_mem_iff_fold_mem N x.property.2 V).mp x.property.1⟩
  have hf : Continuous f :=
    (continuous_subtype_val.comp ((fold N).continuous.comp continuous_subtype_val)).subtype_mk _
  have heq : (((↑) : ↥(markedBoundary N V ∩ boundaryWall N) → (double 3 N).space) ⁻¹'
        markedBoundary N R) =
      f ⁻¹' (((↑) : ↥((boundaryComplex 3 N).space ∩ V) → E) ⁻¹' R) := by
    ext x
    change x.val ∈ markedBoundary N R ↔ (fold N x.val : E) ∈ R
    exact marked_mem_iff_fold_mem N x.property.2 R
  rw [heq]
  exact hR.preimage hf

/-- A whole projection carrying an actual wall region into an original
wall region pulls back its literal relatively clopen markings. -/
theorem relatively_clopen_projection_preimage
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {C : Set X} {S R : Set Y} (f : X → Y)
    (hf : ContinuousOn f C) (hfS : MapsTo f C S)
    (hR : IsClopen (((↑) : S → Y) ⁻¹' R)) :
    IsClopen (((↑) : C → X) ⁻¹' (f ⁻¹' R)) := by
  let g : C → S := fun x => ⟨f x, hfS x.property⟩
  have hg : Continuous g := hf.domRestrict.subtype_mk _
  exact hR.preimage hg

/-- A literal partition into two closed boundary pieces gives the
relative marking used to distinguish the original early and late faces. -/
theorem relatively_clopen_of_two_closed_pieces
    {X : Type*} [TopologicalSpace X] {S F₀ F₁ : Set X}
    (h₀ : IsClosed F₀) (h₁ : IsClosed F₁) (hcover : S = F₀ ∪ F₁)
    (hdisjoint : Disjoint F₀ F₁) :
    IsClopen (((↑) : S → X) ⁻¹' F₀) := by
  have heq : ((((↑) : S → X) ⁻¹' F₀)ᶜ) = (((↑) : S → X) ⁻¹' F₁) := by
    ext x
    constructor
    · intro hx
      have hcases := hcover.subset x.property
      exact hcases.resolve_left hx
    · intro hx₁ hx₀
      exact disjoint_left.mp hdisjoint hx₀ hx₁
  have hc : IsClosed ((((↑) : S → X) ⁻¹' F₀)ᶜ) := by
    rw [heq]
    exact h₁.preimage continuous_subtype_val
  exact ⟨h₀.preimage continuous_subtype_val,
    by simpa only [compl_compl] using hc.isOpen_compl⟩

theorem marked_clopen_of_two_closed_boundary_pieces
    (N : Geometry.SimplicialComplex ℝ E) (V F₀ F₁ : Set E)
    (h₀ : IsClosed F₀) (h₁ : IsClosed F₁)
    (hcover : (boundaryComplex 3 N).space = F₀ ∪ F₁)
    (hdisjoint : Disjoint F₀ F₁) :
    IsClopen (((↑) : ↥(markedBoundary N V ∩ boundaryWall N) → (double 3 N).space) ⁻¹'
      markedBoundary N F₀) := by
  apply marked_clopen_of_original_clopen N V F₀
  exact relatively_clopen_projection_preimage (C := (boundaryComplex 3 N).space ∩ V)
    (S := (boundaryComplex 3 N).space) (R := F₀) id continuous_id.continuousOn
    (fun _ hx => hx.1) (relatively_clopen_of_two_closed_pieces h₀ h₁ hcover hdisjoint)

end RauzyN4.AnnularMarkedBoundaryRegion
