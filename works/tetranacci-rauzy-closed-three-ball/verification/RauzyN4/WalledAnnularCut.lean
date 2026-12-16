import RauzyN4.WalledAnnularCutPi1
import RauzyN4.WalledAnnularCutFillings

/-!
A complete actual annular-cut node for the walled hierarchy.  The
successor is the same literal quarter-band remainder with its actual
finite horizontal complements and full prescribed wall.  Connectedness,
both fundamental-group properties, sphere fillings, and admissibility
are supplied internally.  The step preserves Euler characteristic;
the subsequent proper-arc step supplies the strict macro-step descent.
-/

noncomputable section
open Set Topology Classical
open scoped ContinuousMap
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear

namespace RauzyN4.WalledAnnularCut

open WalledAnnularCutTopology

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000

local instance : DecidableEq E3 := Classical.decEq _

variable {D : WalledSurfaceCobordism.Data} {U : Set E3}
  {f : (Fin 3 → ℝ) × ℝ → E3}
  {C : RelativeAnnulusCutCore.Data D.carrier (f '' Cylinder) U}
  {S : RelativeAnnulusSeam.Coordinates C} {P : ActualCenteredAnnulusProduct.Data S}

/-- One of the actual new seam circles witnesses nonempty late
boundary.  No independent admissibility hypothesis is needed. -/
theorem late_boundary_nonempty
    (G : WalledAnnularCutGeometry.Data P (1 / 4) (3 / 4)) :
    (boundaryComplex 2 G.lateCut.remainder).space.Nonempty := by
  obtain ⟨z, hz⟩ := circle_sphere.nonempty
  refine ⟨P.lateParameter (z, 1 / 4), G.lateCut.remainder_boundary.symm.subset (Or.inr ?_)⟩
  exact ⟨(z, 1 / 4), ⟨hz, Or.inl rfl⟩, rfl⟩

/-- This constructor retains all literal sets and maps of `G`.
Its filling proof and boundary witness are generated from that same
cut; the group and connectivity certificate is the actual theorem
proved in `WalledAnnularCutPi1`. -/
def successor
    (G : WalledAnnularCutGeometry.Data P (1 / 4) (3 / 4))
    (hG : WalledAnnularCutPi1.Invariants G) : WalledSurfaceCobordism.Data where
  carrier := G.cut.remainder
  early := G.earlyCut.remainder
  late := G.lateCut.remainder
  finite_carrier := G.cut.finite_remainder
  finite_early := G.earlyCut.finite_remainder
  finite_late := G.lateCut.finite_remainder
  manifold := G.cut.remainder_manifold
  connected := hG.carrier_connected
  early_manifold := G.earlyCut.remainder_manifold
  late_manifold := G.lateCut.remainder_manifold
  early_orientable := G.early_orientable
  late_orientable := G.late_orientable
  early_connected := hG.early_connected
  late_connected := hG.late_connected
  early_subset := G.early_subset
  late_subset := G.late_subset
  disjoint_faces := G.disjoint_faces
  walls := D.walls ∪ (G.cut.neighborhood.space ∩ G.cut.remainder.space)
  wall := G.wall
  wall_product := G.wall_product
  wall_zero := G.wall_zero
  wall_one := G.wall_one
  wall_early := G.wall_early
  wall_late := G.wall_late
  boundary_cover := G.boundary_cover
  early_bijective := hG.early_bijective
  late_injective := hG.late_injective
  fillings := WalledAnnularCutFillings.actual_fillings G
  late_admissible := Or.inl (late_boundary_nonempty G)

/-- A node stores the actual geometric cut and the actual outer
complements used in its topology proof.  Its successor is defined
from those same records, so no carrier-identification assumption is
left for a caller. -/
structure Node (P : ActualCenteredAnnulusProduct.Data S) where
  geometry : WalledAnnularCutGeometry.Data P (1 / 4) (3 / 4)
  topology : WalledAnnularCutTopology.Data geometry
  invariants : WalledAnnularCutPi1.Invariants geometry

namespace Node

variable (T : Node P)

def child : WalledSurfaceCobordism.Data := successor T.geometry T.invariants

theorem child_carrier : T.child.carrier = T.geometry.cut.remainder := rfl
theorem child_early : T.child.early = T.geometry.earlyCut.remainder := rfl
theorem child_late : T.child.late = T.geometry.lateCut.remainder := rfl
theorem child_wall : T.child.wall = T.geometry.wall := rfl

theorem child_walls : T.child.walls =
    D.walls ∪ (T.geometry.cut.neighborhood.space ∩ T.geometry.cut.remainder.space) := rfl

theorem old_wall_pointwise : EqOn T.child.wall D.wall
    ((boundaryComplex 2 D.early).space ×ˢ I) :=
  T.geometry.old_wall_pointwise

theorem late_boundary_nonempty : (boundaryComplex 2 T.child.late).space.Nonempty :=
  WalledAnnularCut.late_boundary_nonempty T.geometry

theorem late_euler : T.child.lateEuler = D.lateEuler := by
  change (letI : Finite T.geometry.lateCut.remainder.faces :=
      T.geometry.lateCut.finite_remainder.to_subtype
    eulerChar T.geometry.lateCut.remainder) =
      (letI : Finite D.late.faces := D.finite_late.to_subtype;
        eulerChar D.late)
  exact T.geometry.late_euler (by norm_num)

/-- The successor product preserves the whole new wall, which is
exactly the pointwise compatibility needed to reglue the actual
removed band and recover the old product. -/
theorem reglue (h : T.child.HasMarkedProduct) : D.HasMarkedProduct := by
  obtain ⟨q, hq, hq0, hq1, hqw⟩ := h
  exact T.geometry.reglue_marked_product (by norm_num) (by norm_num) (by norm_num)
    hq hq0 hq1 hqw

end Node

/-- From the original actual annulus and its original late detector,
construct the full same-carrier annular-cut node.  No cut faces,
connectivity proofs, group comparisons, fillings, or new wall are
additional inputs. -/
theorem exists_actual_node
    (hf : IsPLHomeomorphOn f Cylinder (f '' Cylinder))
    (P : ActualCenteredAnnulusProduct.Data S)
    (h0 : S.trace0.space ⊆ D.early.space) (h1 : S.trace1.space ⊆ D.late.space)
    (h0b : Disjoint S.trace0.space (boundaryComplex 2 D.early).space)
    (h1b : Disjoint S.trace1.space (boundaryComplex 2 D.late).space)
    (hbd : IsPreconnected (boundaryComplex 2 D.late).space)
    (hdet : ∀ z : WalledAnnularCutTopology.Circle, Function.Injective (FundamentalGroup.map
      (ActualAnnulusDetectorTransfer.originalLateMap C hf) z))
    {z : WalledAnnularCutTopology.Circle} (q : Path z z)
    (hq : fieldLoopHomologyClass (k := ℚ) (q.map
      ((ContinuousMap.inclusion h1).comp
        (ActualAnnulusHomologyTransfer.originalLateTraceMap C hf S)).continuous) ≠ 0) :
    Nonempty (Node P) := by
  obtain ⟨G⟩ := WalledAnnularCutGeometry.exists_actual_geometry D P h0 h1 h0b h1b
    (a := 1 / 4) (b := 3 / 4) (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨T⟩ := WalledAnnularCutTopology.exists_actual_outer_cuts G h0 h1 h0b h1b
  exact ⟨⟨G, T, WalledAnnularCutPi1.actual_invariants G T hf h0 h1 h0b h1b hbd hdet q hq⟩⟩

/-- The consumer used by the macro hierarchy.  Annular cutting
preserves Euler characteristic and creates actual late boundary;
the following proper-arc cut is responsible for strict descent. -/
theorem exists_actual_successor
    (hf : IsPLHomeomorphOn f Cylinder (f '' Cylinder))
    (P : ActualCenteredAnnulusProduct.Data S)
    (h0 : S.trace0.space ⊆ D.early.space) (h1 : S.trace1.space ⊆ D.late.space)
    (h0b : Disjoint S.trace0.space (boundaryComplex 2 D.early).space)
    (h1b : Disjoint S.trace1.space (boundaryComplex 2 D.late).space)
    (hbd : IsPreconnected (boundaryComplex 2 D.late).space)
    (hdet : ∀ z : WalledAnnularCutTopology.Circle, Function.Injective (FundamentalGroup.map
      (ActualAnnulusDetectorTransfer.originalLateMap C hf) z))
    {z : WalledAnnularCutTopology.Circle} (q : Path z z)
    (hq : fieldLoopHomologyClass (k := ℚ) (q.map
      ((ContinuousMap.inclusion h1).comp
        (ActualAnnulusHomologyTransfer.originalLateTraceMap C hf S)).continuous) ≠ 0) :
    ∃ T : WalledSurfaceCobordism.Data,
      (boundaryComplex 2 T.late).space.Nonempty ∧
      T.lateEuler = D.lateEuler ∧ (T.HasMarkedProduct → D.HasMarkedProduct) := by
  obtain ⟨T⟩ := exists_actual_node hf P h0 h1 h0b h1b hbd hdet q hq
  exact ⟨T.child, T.late_boundary_nonempty, T.late_euler, T.reglue⟩

end RauzyN4.WalledAnnularCut
