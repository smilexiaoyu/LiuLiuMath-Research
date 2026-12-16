import RauzyN4.SurfaceNondiskDetectedCircle
import RauzyN4.SurfaceNonseparatingCut

/-!
Every actual boundary circle of a connected orientable finite surface
injects on fundamental groups unless the surface itself is a PL disk.
For several boundary components the detector is produced directly.  For
one boundary component, an actual nonseparating interior circle is
chosen, its actual finite cut is formed, and the old boundary is
detected in that cut.  The actual cut inclusion then pays the final
injection in the original surface.
-/

noncomputable section
open Set Topology Classical
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear

namespace RauzyN4.SurfaceBoundaryInjection

open SurfaceBoundaryCircleInjection

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000

private theorem map_comp {S T U : Type*}
    [TopologicalSpace S] [TopologicalSpace T] [TopologicalSpace U]
    (f : C(S, T)) (g : C(T, U)) (x : S) :
    (FundamentalGroup.map g (f x)).comp (FundamentalGroup.map f x) =
      FundamentalGroup.map (g.comp f) x := by
  apply MonoidHom.ext
  intro p
  change Path.Homotopic.Quotient.map
      (Path.Homotopic.Quotient.map p f) g = Path.Homotopic.Quotient.map p (g.comp f)
  rw [← Path.Homotopic.Quotient.map_comp]

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]

/-- The actual circle may be any boundary component, and the result
holds at every specified basepoint.  No detection or cut data are inputs. -/
theorem circle_inclusion_injective_unless_disk
    (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces]
    (hK : IsCombinatorialManifoldWithBoundary 2 K) (hor : IsOrientable 2 K)
    (hconn : IsConnected K.space)
    {B : Set E} (hB : IsPLSphere 1 B)
    (hBB : B ⊆ (boundaryComplex 2 K).space)
    (hnot : ¬ IsPLBall 2 K.space) (x : B) :
    Function.Injective (FundamentalGroup.map
      (circleInclusion K (hBB.trans (boundaryComplex_space_subset 2 K))) x) := by
  by_cases hother : ((boundaryComplex 2 K).space \ B).Nonempty
  · exact circle_inclusion_injective_of_other_boundary_point
      K hK hconn.isPreconnected hB hBB hother x
  have hbd : (boundaryComplex 2 K).space = B := by
    apply Subset.antisymm _ hBB
    intro y hy
    by_contra hyB
    exact hother ⟨y, hy, hyB⟩
  have hsingle : IsPLSphere 1 (boundaryComplex 2 K).space := by
    rw [hbd]
    exact hB
  obtain ⟨J, hJK, hJ, hJbd, hnonsep, _⟩ :=
    SurfaceNondiskDetectedCircle.exists_circle_of_single_boundary_of_not_isPLBall
      K hK hor hconn hsingle hnot
  obtain ⟨D⟩ := SurfaceNonseparatingCut.exists_actual_cut
    K hK hor hJ hJK hJbd hnonsep
  letI : Finite D.remainder.faces := D.finite_remainder.to_subtype
  have hBRbd : B ⊆ (boundaryComplex 2 D.remainder).space := hBB.trans D.old_boundary
  have hBR : B ⊆ D.remainder.space :=
    hBRbd.trans (boundaryComplex_space_subset 2 D.remainder)
  have hRother : ((boundaryComplex 2 D.remainder).space \ B).Nonempty := by
    obtain ⟨y, hy⟩ := D.new_circle_sphere.nonempty
    refine ⟨y, D.new_circle_boundary hy, ?_⟩
    intro hyB
    exact disjoint_left.mp D.new_circle_disjoint hy (hBB hyB)
  let f : C(B, D.remainder.space) := circleInclusion D.remainder hBR
  let g : C(D.remainder.space, K.space) := circleInclusion K D.subset
  have hf : Function.Injective (FundamentalGroup.map f x) :=
    circle_inclusion_injective_of_other_boundary_point D.remainder D.manifold
      D.connected.isPreconnected hB hBRbd hRother x
  have hg : Function.Injective (FundamentalGroup.map g (f x)) := D.remainder_injective (f x)
  have heq : g.comp f =
      circleInclusion K (hBB.trans (boundaryComplex_space_subset 2 K)) := by
    apply ContinuousMap.ext
    intro y
    rfl
  have hi := hg.comp hf
  change Function.Injective ((FundamentalGroup.map g (f x)).comp
    (FundamentalGroup.map f x)) at hi
  rw [map_comp] at hi
  exact Eq.mp (congrArg (fun k : C(B, K.space) =>
    Function.Injective (FundamentalGroup.map k x)) heq) hi

/-- Failure of the literal boundary-circle injection produces an
actual PL disk, rather than merely a trivial fundamental group. -/
theorem isPLBall_of_boundary_circle_not_injective
    (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces]
    (hK : IsCombinatorialManifoldWithBoundary 2 K) (hor : IsOrientable 2 K)
    (hconn : IsConnected K.space)
    {B : Set E} (hB : IsPLSphere 1 B)
    (hBB : B ⊆ (boundaryComplex 2 K).space) (x : B)
    (hfail : ¬ Function.Injective (FundamentalGroup.map
      (circleInclusion K (hBB.trans (boundaryComplex_space_subset 2 K))) x)) :
    IsPLBall 2 K.space := by
  by_contra hnot
  exact hfail (circle_inclusion_injective_unless_disk K hK hor hconn hB hBB hnot x)

end RauzyN4.SurfaceBoundaryInjection
