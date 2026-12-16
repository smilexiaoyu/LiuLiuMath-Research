import RauzyN4.LinearWalledCoordinates
import RauzyN4.OriginalCoordinateSlabProduct
import RauzyN4.OriginalFaithfulProductCompletion

/-!
The original cofinal slabs feed the actual finite walled hierarchy.
All coordinates and both boundary identifications are constructed
from the same System and its same slab triangulation.  The final
theorem in this file is explicitly a reduction to the hierarchy.
-/

noncomputable section
open Set Topology Classical
open scoped ContinuousMap
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear

namespace RauzyN4.OriginalSlabWalledCoordinates

open SphericalCoreDomains FiniteCapDecomposition OriginalPLSurfaceCore
open OriginalComplementComponents OriginalFaithfulEndSystem
open OriginalIncompressibleEndSurfaces GeometricEngulfingGoal

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000

local instance : DecidableEq R3Coordinates := Classical.decEq _

variable {O : Set SphereThree} {hO : ControlledDomain O} {p : SphereThree}
  {hp : p ∉ O} {d : System O hO p hp} {j k : ℕ} {i : Index O}

abbrev earlyComplex (N : SlabTriangulation d j k i) :=
  connectedComponentComplex (boundaryComplex 3 N.complex) (N.boundaryEquiv false)

abbrev lateComplex (N : SlabTriangulation d j k i) :=
  connectedComponentComplex (boundaryComplex 3 N.complex) (N.boundaryEquiv true)

instance early_finite (N : SlabTriangulation d j k i) : Finite (earlyComplex N).faces := by
  letI : Finite (boundaryComplex 3 N.complex).faces :=
    (boundaryComplex_faces_finite 3 N.complex).to_subtype
  exact (connectedComponentComplex_faces_finite _ _).to_subtype

instance late_finite (N : SlabTriangulation d j k i) : Finite (lateComplex N).faces := by
  letI : Finite (boundaryComplex 3 N.complex).faces :=
    (boundaryComplex_faces_finite 3 N.complex).to_subtype
  exact (connectedComponentComplex_faces_finite _ _).to_subtype

/-- The supplied filling and nonspherical late face are exactly the
accepted original-input slab conclusions.  Orientations, empty walls,
new finite triangulations and inclusion-map transport are internal. -/
theorem exists_actual_realization (N : SlabTriangulation d j k i) (hjk : j < k)
    (hfill : RetainedChartFillings.ChartSphereFilling p (d.slabCoordinates j k i))
    (hns : ¬ IsPLSphere 2 (d.slabBoundaryComplex j k i true).space) :
    Nonempty (LinearWalledCoordinates.Realization N.complex (earlyComplex N) (lateComplex N)) := by
  let A := earlyComplex N
  let B := lateComplex N
  letI : Finite (boundaryComplex 3 N.complex).faces :=
    (boundaryComplex_faces_finite 3 N.complex).to_subtype
  have hA : IsCombinatorialManifold 2 A :=
    (isCombinatorialManifold_boundaryComplex N.complex N.manifold).connectedComponentComplex _
  have hB : IsCombinatorialManifold 2 B :=
    (isCombinatorialManifold_boundaryComplex N.complex N.manifold).connectedComponentComplex _
  have hAc : IsConnected A.space := isConnected_connectedComponentComplex_space _ _
  have hBc : IsConnected B.space := isConnected_connectedComponentComplex_space _ _
  have hAK : A.space ⊆ N.complex.space :=
    (space_mono_of_faces_subset (restrict_faces_subset (boundaryComplex 3 N.complex) _)).trans
      (boundaryComplex_space_subset 3 N.complex)
  have hBK : B.space ⊆ N.complex.space :=
    (space_mono_of_faces_subset (restrict_faces_subset (boundaryComplex 3 N.complex) _)).trans
      (boundaryComplex_space_subset 3 N.complex)
  have hdis : Disjoint A.space B.space := by
    change Disjoint (earlyComplex N).space (lateComplex N).space
    rw [N.boundary_eq false, N.boundary_eq true]
    exact d.slabBoundaryComplex_pairwise_disjoint hjk i Bool.false_ne_true
  have hcover : A.space ∪ B.space = (boundaryComplex 3 N.complex).space := by
    calc
      A.space ∪ B.space = frontier (d.slabCoordinates j k i) := by
        rw [N.boundary_eq false, N.boundary_eq true]
        exact (d.slab_coordinate_frontier hjk i).symm
      _ = (boundaryComplex 3 N.complex).space := by
        rw [← N.space_eq]
        exact frontier_space_eq_boundaryComplex_space_of_finrank
          (by simp [R3Coordinates]) N.complex N.manifold
  have hAi : ∀ x : A.space,
      Function.Bijective (FundamentalGroup.map (ContinuousMap.inclusion hAK) x) := by
    intro x
    exact N.early_boundary_bijective hjk x
  have hBi : ∀ x : B.space,
      Function.Injective (FundamentalGroup.map (ContinuousMap.inclusion hBK) x) := by
    intro x
    exact N.innerIncompressible hjk (N.boundaryEquiv true) x
  have hfillK : ∀ S : Set R3Coordinates, IsPLSphere 2 S → S ⊆ interior N.complex.space →
      ∃ Q : Set R3Coordinates, IsPLBall 3 Q ∧ frontier Q = S ∧ Q ⊆ interior N.complex.space := by
    rw [N.space_eq]
    exact fun _ hS hSK => ActualSlabBallSupport.coordinate_ball_of_chartSphereFilling hfill hS hSK
  have hnsB : ¬ IsPLSphere 2 B.space := by
    rw [N.boundary_eq true]
    exact hns
  exact LinearWalledCoordinates.exists_realization N.complex A B N.manifold hA hB
    N.connected hAc hBc hdis hcover hAK hBK hAi hBi hfillK hnsB

/-- A solved hierarchy yields the genuine marked product of the same
consecutive original slab, including both literal boundary sets. -/
def markedProduct_of_solved_realization (N : SlabTriangulation d j (j + 1) i)
    (R : LinearWalledCoordinates.Realization N.complex (earlyComplex N) (lateComplex N))
    (h : R.data.HasMarkedProduct) : d.MarkedSlabProduct j i := by
  apply Classical.choice
  obtain ⟨F, hF, hF0, hF1⟩ := R.coordinate_product h
  refine ⟨?_⟩
  let a : (d.slabBoundaryComplex j (j + 1) i false).space ≃ₜ (earlyComplex N).space :=
    Homeomorph.setCongr (N.boundary_eq false).symm
  let q0 : ((earlyComplex N).space × SlabInterval) ≃ₜ N.complex.space :=
    (Homeomorph.Set.prod (earlyComplex N).space (Icc (0 : ℝ) 1)).symm.trans hF.homeomorph
  let q : ((d.slabBoundaryComplex j (j + 1) i false).space × SlabInterval) ≃ₜ
      N.complex.space := (a.prodCongr (Homeomorph.refl SlabInterval)).trans q0
  apply N.markedProduct_of_coordinateProduct q
  · ext x
    constructor
    · rintro ⟨z, rfl⟩
      change F (z.val, 0) ∈ (d.slabBoundaryComplex j (j + 1) i false).space
      rw [hF0 z.val ((N.boundary_eq false).symm.subset z.property)]
      exact z.property
    · intro hx
      refine ⟨⟨x, hx⟩, ?_⟩
      change F (x, 0) = x
      exact hF0 x ((N.boundary_eq false).symm.subset hx)
  · ext x
    constructor
    · rintro ⟨z, rfl⟩
      apply (N.boundary_eq true).subset
      apply hF1.subset
      exact ⟨(z.val, 1), ⟨(N.boundary_eq false).symm.subset z.property, rfl⟩, rfl⟩
    · intro hx
      obtain ⟨⟨y, t⟩, ⟨hy, ht⟩, hyx⟩ := hF1.symm.subset ((N.boundary_eq true).symm.subset hx)
      have ht' : t = 1 := ht
      subst t
      exact ⟨⟨y, (N.boundary_eq false).subset hy⟩, hyx⟩

/-- This final adapter introduces no cofinal system or geometric
witness as an extra original premise.  The remaining premise is
explicitly the universal finite hierarchy theorem. -/
theorem actualMarkedSlabProducts_of_walled_hierarchy
    (hierarchy : ∀ D : WalledSurfaceCobordism.Data, D.HasMarkedProduct) :
    ActualMarkedSlabProducts := by
  intro O hO p hp hSF hno d
  obtain ⟨JF, hF⟩ := d.eventually_slab_filling hSF hno
  obtain ⟨JN, hN⟩ := d.eventually_new_boundary_nonspherical hSF hno
  let J := max JF JN
  refine ⟨J, ?_⟩
  intro i n
  have hjF : JF ≤ J + n := (le_max_left JF JN).trans (Nat.le_add_right J n)
  have hjN : JN ≤ J + n := (le_max_right JF JN).trans (Nat.le_add_right J n)
  have hjk : J + n < J + n + 1 := Nat.lt_succ_self _
  obtain ⟨N⟩ := d.exists_slabTriangulation hjk i
  have hns : ¬ IsPLSphere 2 (d.slabBoundaryComplex (J + n) (J + n + 1) i true).space :=
    hN (J + n + 1) (hjN.trans hjk.le) i
  obtain ⟨R⟩ := exists_actual_realization N hjk (hF (J + n) hjF (J + n + 1) hjk i) hns
  exact ⟨markedProduct_of_solved_realization N R (hierarchy R.data)⟩

/-- The target is the unchanged original TerminalCompletion proposition.
This is a reduction; the finite hierarchy premise is not asserted here. -/
theorem terminalCompletion_of_walled_hierarchy
    (hierarchy : ∀ D : WalledSurfaceCobordism.Data, D.HasMarkedProduct) :
    ∀ O : Set SphereThree, ControlledDomain O → Oᶜ.Nonempty →
      ChartwiseSphereFilling O → CompletionBoundaryCharts.HasBoundaryCompletion O :=
  terminalCompletion_of_actualMarkedSlabProducts
    (actualMarkedSlabProducts_of_walled_hierarchy hierarchy)

end RauzyN4.OriginalSlabWalledCoordinates
