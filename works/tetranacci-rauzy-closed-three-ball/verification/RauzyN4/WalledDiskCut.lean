import RauzyN4.WalledDiskCutPi1
import RauzyN4.WalledDiskCutGeometry
import RauzyN4.WalledProperArcChoice

/-!
The complete actual spanning-disk cut of a walled cobordism.  The
successor uses exactly the quarter-cut produced from the given actual
marked disk.  Its finite horizontal surfaces, full wall, connectedness,
fundamental groups and sphere fillings are supplied by their actual
geometric constructions.  Cutting increases the late Euler
characteristic by one, and a product of this same successor reglues
to a product preserving the entire original wall.

The existence of the initial marked spanning disk is deliberately
not asserted here.  It is the separate geometric producer consumed
by the hierarchy's unconditional arc step.
-/

noncomputable section
open Set Topology Classical
open scoped ContinuousMap
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear

namespace RauzyN4.WalledDiskCut

open WalledSurfaceCobordism WalledDiskPrism

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000

local instance : DecidableEq E3 := Classical.decEq _

variable {D : WalledSurfaceCobordism.Data} {A : Set E3} {γ : ℝ → E3}
  {B : WalledArcBoundary.Data D A γ} {Q : WalledArcDiskMarking.Data D B}
  {P : WalledDiskPrism.Data Q} {T : WalledDiskQuarterCut.Data P}

/-- All carriers and the entire new wall are the actual data of the
one fixed quarter-cut.  Its invariants are produced internally. -/
def successor (G : WalledDiskCutGeometry.Data T) : WalledSurfaceCobordism.Data where
  carrier := T.cut.remainder
  early := T.earlyCut.remainder
  late := T.lateCut.remainder
  finite_carrier := T.cut.finite_remainder
  finite_early := T.earlyCut.finite_remainder
  finite_late := T.lateCut.finite_remainder
  manifold := T.cut.remainder_manifold
  connected := (WalledDiskCutPi1.actual_invariants T).carrier_connected
  early_manifold := T.earlyCut.manifold
  late_manifold := T.lateCut.manifold
  early_orientable := T.early_orientable
  late_orientable := T.late_orientable
  early_connected := T.earlyCut.connected
  late_connected := T.lateCut.connected
  early_subset := T.early_subset
  late_subset := T.late_subset
  disjoint_faces := T.disjoint_faces
  walls := WalledDiskCutGeometry.walls T
  wall := G.wall
  wall_product := G.wall_product
  wall_zero := G.wall_zero
  wall_one := G.wall_one
  wall_early := G.wall_early
  wall_late := G.wall_late
  boundary_cover := G.boundary_cover
  early_bijective := (WalledDiskCutPi1.actual_invariants T).early_bijective
  late_injective := (WalledDiskCutPi1.actual_invariants T).late_injective
  fillings := WalledDiskCutTopology.Data.fillings T
  late_admissible := Or.inl T.lateCut.boundary_nonempty

namespace Successor

variable (G : WalledDiskCutGeometry.Data T)

theorem carrier : (successor G).carrier = T.cut.remainder := rfl
theorem early : (successor G).early = T.earlyCut.remainder := rfl
theorem late : (successor G).late = T.lateCut.remainder := rfl
theorem wall : (successor G).wall = G.wall := rfl
theorem walls : (successor G).walls = WalledDiskCutGeometry.walls T := rfl

theorem late_boundary_nonempty :
    (boundaryComplex 2 (successor G).late).space.Nonempty :=
  T.lateCut.boundary_nonempty

theorem late_euler : (successor G).lateEuler = D.lateEuler + 1 := by
  change (letI : Finite T.lateCut.remainder.faces := T.lateCut.finite_remainder.to_subtype
    eulerChar T.lateCut.remainder) =
      (letI : Finite D.late.faces := D.finite_late.to_subtype;
        eulerChar D.late) + 1
  exact T.lateCut.euler_increment

theorem old_wall_pointwise : EqOn (successor G).wall D.wall
    (WalledDiskRetainedWall.early P ×ˢ I) := G.old_wall_pointwise

theorem new_wall_pointwise : EqOn (successor G).wall P.longitudinalMap
    (SurfaceProperArcBandCut.seam P.earlyNormal ×ˢ I) := G.new_wall_pointwise

/-- Both retained and removed old-wall strips keep their original
pointwise parameters in the product recovered by regluing. -/
theorem reglue (h : (successor G).HasMarkedProduct) : D.HasMarkedProduct := by
  obtain ⟨q, hq, hq0, hq1, hqw⟩ := h
  exact G.reglue_marked_product hq hq0 hq1 hqw

end Successor

/-- A complete actual cut node retains the original marked disk
and the same prism, quarter-cut, and full wall used in every proof. -/
structure Node (Q : WalledArcDiskMarking.Data D B) where
  prism : WalledDiskPrism.Data Q
  quarter : WalledDiskQuarterCut.Data prism
  geometry : WalledDiskCutGeometry.Data quarter

namespace Node

variable (N : Node Q)

def child : WalledSurfaceCobordism.Data := successor N.geometry

theorem child_carrier : N.child.carrier = N.quarter.cut.remainder := rfl
theorem child_early : N.child.early = N.quarter.earlyCut.remainder := rfl
theorem child_late : N.child.late = N.quarter.lateCut.remainder := rfl

theorem late_boundary_nonempty : (boundaryComplex 2 N.child.late).space.Nonempty :=
  Successor.late_boundary_nonempty N.geometry

theorem late_euler : N.child.lateEuler = D.lateEuler + 1 :=
  Successor.late_euler N.geometry

theorem reglue : N.child.HasMarkedProduct → D.HasMarkedProduct :=
  Successor.reglue N.geometry

end Node

/-- The only initial geometric object is the actual marked disk.
Its bicollar, prism, finite cut faces, whole new wall, group properties,
connectivity, and sphere fillings are all generated internally. -/
theorem exists_actual_node
    (D : WalledSurfaceCobordism.Data) {A : Set E3} {γ : ℝ → E3}
    (B : WalledArcBoundary.Data D A γ) (Q : WalledArcDiskMarking.Data D B)
    (hγ : IsPLHomeomorphOn γ I A) (hAL : A ⊆ D.late.space)
    (hproper : A ∩ (boundaryComplex 2 D.late).space = {γ 0, γ 1})
    (c₀ c₁ : ConnectedComponents (boundaryComplex 2 D.late).space) (hc : c₁ ≠ c₀)
    (hγ₀ : γ 0 ∈ (connectedComponentComplex (boundaryComplex 2 D.late) c₀).space)
    (hγ₁ : γ 1 ∈ (connectedComponentComplex (boundaryComplex 2 D.late) c₁).space) :
    Nonempty (Node Q) := by
  obtain ⟨P⟩ := WalledDiskPrism.exists_actual_prism D B Q hγ hAL hproper
  obtain ⟨T⟩ := WalledDiskQuarterCut.exists_actual_quarter_cut D B Q P c₀ c₁ hc hγ₀ hγ₁
  obtain ⟨G⟩ := WalledDiskCutGeometry.exists_actual_geometry T
  exact ⟨⟨P, T, G⟩⟩

theorem exists_actual_successor
    (D : WalledSurfaceCobordism.Data) {A : Set E3} {γ : ℝ → E3}
    (B : WalledArcBoundary.Data D A γ) (Q : WalledArcDiskMarking.Data D B)
    (hγ : IsPLHomeomorphOn γ I A) (hAL : A ⊆ D.late.space)
    (hproper : A ∩ (boundaryComplex 2 D.late).space = {γ 0, γ 1})
    (c₀ c₁ : ConnectedComponents (boundaryComplex 2 D.late).space) (hc : c₁ ≠ c₀)
    (hγ₀ : γ 0 ∈ (connectedComponentComplex (boundaryComplex 2 D.late) c₀).space)
    (hγ₁ : γ 1 ∈ (connectedComponentComplex (boundaryComplex 2 D.late) c₁).space) :
    ∃ D' : WalledSurfaceCobordism.Data,
      (boundaryComplex 2 D'.late).space.Nonempty ∧
      D'.lateEuler = D.lateEuler + 1 ∧ (D'.HasMarkedProduct → D.HasMarkedProduct) := by
  obtain ⟨N⟩ := exists_actual_node D B Q hγ hAL hproper c₀ c₁ hc hγ₀ hγ₁
  exact ⟨N.child, N.late_boundary_nonempty, N.late_euler, N.reglue⟩

/-- Adapter for the internally chosen late proper arc.  No fresh
boundary components, cut geometry, or group comparisons are requested. -/
theorem exists_actual_successor_of_choice
    (D : WalledSurfaceCobordism.Data) (C : WalledProperArcChoice.Data D)
    (Q : WalledArcDiskMarking.Data D C.boundaryArc) :
    ∃ D' : WalledSurfaceCobordism.Data,
      (boundaryComplex 2 D'.late).space.Nonempty ∧
      D'.lateEuler = D.lateEuler + 1 ∧ (D'.HasMarkedProduct → D.HasMarkedProduct) :=
  exists_actual_successor D C.boundaryArc Q C.embedding C.subset_late C.proper
    C.firstComponent C.lastComponent C.distinct C.zero_component C.one_component

end RauzyN4.WalledDiskCut
