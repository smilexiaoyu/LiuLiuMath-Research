import RauzyN4.PositiveBoundarySupport
import RauzyN4.UnpairedBoundaryObstruction

/-! Positive raw boundary parameters cannot occur as the image of ANY
whole-plane-charted space. This is proved from a raw unpaired arc point,
not assumed as invariance of the boundary in a classification theorem. -/
noncomputable section
open Set Topology
open scoped Manifold
open LeanEval.Topology.ClassificationOfSurfaces
namespace RauzyN4.PositiveBoundaryExclusion
open CanonicalRim PositiveBoundarySupport UnpairedBoundaryObstruction
set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

variable (S : Type*) [TopologicalSpace S] [ChartedSpace Plane S]

theorem no_orientable_positive_boundary (p n : ℕ) (hn : 0<n)
    (e : S ≃ₜ Quot (OrientableRel p n)) : False :=
  no_plane_homeomorph_of_unpaired_point (OrientableRel p n)
    (support (4*p) n) (support_closed (4*p) n) (orientable_support p n)
    (witness (4*p) n) (witness_outside_support (4*p) n hn) (witness_on_circle (4*p) n) S e

theorem no_nonorientable_positive_boundary (p n : ℕ) (hn : 0<n)
    (e : S ≃ₜ Quot (NonOrientableRel p n)) : False :=
  no_plane_homeomorph_of_unpaired_point (NonOrientableRel p n)
    (support (2*p) n) (support_closed (2*p) n) (nonorientable_support p n)
    (witness (2*p) n) (witness_outside_support (2*p) n hn) (witness_on_circle (2*p) n) S e

theorem orientable_boundary_parameter_zero (p n : ℕ)
    (e : S ≃ₜ Quot (OrientableRel p n)) : n=0 := by
  by_contra h
  exact no_orientable_positive_boundary S p n (Nat.pos_of_ne_zero h) e

theorem nonorientable_boundary_parameter_zero (p n : ℕ)
    (e : S ≃ₜ Quot (NonOrientableRel p n)) : n=0 := by
  by_contra h
  exact no_nonorientable_positive_boundary S p n (Nat.pos_of_ne_zero h) e

end RauzyN4.PositiveBoundaryExclusion
