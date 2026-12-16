import RauzyN4.R148ActualSecondMacroCompleteContactAtlas
import RauzyN4.R148ActualClosedSidesSimplyConnected
import RauzyN4.R148ActualCofinalCoreFundamentalGroups
import RauzyN4.ControlledCircleFilling

/-! Actual second-macro WHOLE-CELL factorization into later stopping cores.

AUTHOR CANDIDATE: this source has not been compiled or audited by its author.
The root agent owns native compilation and audit.

One closed positive buffer and one stopping level are chosen for the actual
complete compact 63-cell region, before either new-cell index, every open
cut, every basepoint, and every fundamental-group class.  The map from a
new cell intersected with `interior P0` into each later actual CoreInside
factors through the SAME complete original three-dimensional new cell.
Its middle fundamental group is trivial by the actual closed-cell theorem.

The source cut need not be simply connected, connected, or ambient open.
The disk consequence keeps its complete boundary values and its whole-cell
range.  It does not promise to stay in `interior P0` or in a local epsilon
ball.  These results do not prove old-to-open-macro surjectivity, a latching
NDR for that macro, the full-region zero map, or actual_local_core_maps_zero.
-/

noncomputable section
open Set Topology
open scoped ContinuousMap

namespace RauzyN4.R148ActualSecondMacroCellCoreZero

open OriginalStopping
open R148ActualSecondMacroLiteralCells
open R148ActualSecondMacroWholePredecessorContacts
open R148ActualSecondMacroCompleteContactAtlas
open R148ActualCofinalStoppingCores
open R148ActualCofinalCoreFundamentalGroups
open R148ActualClosedSidesSimplyConnected

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 6000

/-- The literal cut of one actual whole new cell by the SAME open region. -/
def secondNewOpenCell (i : Fin 2) (P0 : Set stablePlane) : Set stablePlane :=
  planeCell (secondNewCell i) ∩ interior P0

theorem second_new_whole_cell_subset_whole_region (i : Fin 2) :
    planeCell (secondNewCell i) ⊆ secondWholePredecessorUnion := by
  intro x hx
  refine Set.mem_iUnion₂.mpr ⟨secondNewCell i, ?_, hx⟩
  change secondNewCell i ∈ secondPredecessorWords ∪ secondNewWords
  exact Finset.mem_union.mpr (Or.inr
    (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩))

/-- The actual whole compact region selects one fixed CLOSED buffer and
one level, uniformly for ALL later levels.  There is no path-dependent input. -/
theorem second_whole_region_uniform_core_buffer :
    ∃ ρ : ℝ, 0 < ρ ∧ ∃ N : ℕ, ∀ r : ℕ, N ≤ r →
      Metric.cthickening ρ secondWholePredecessorUnion ⊆
        interior (stoppingCore r) := by
  obtain ⟨ρ, hρ, N, hN⟩ := compact_positive_buffer_cofinal
    secondWholePredecessorUnion second_whole63_union_isCompact
    second_whole63_union_inside
  exact ⟨ρ, hρ, N, fun r hr => (hN r hr).1⟩

/-- Both SAME complete new cells lie in every sufficiently late core,
with the level selected before the new-cell index. -/
theorem second_new_whole_cells_in_all_later_cores :
    ∃ N : ℕ, ∀ r : ℕ, N ≤ r → ∀ i : Fin 2,
      planeCell (secondNewCell i) ⊆ interior (stoppingCore r) := by
  obtain ⟨ρ, _hρ, N, hN⟩ := second_whole_region_uniform_core_buffer
  refine ⟨N, ?_⟩
  intro r hr i
  exact (second_new_whole_cell_subset_whole_region i).trans
    ((Metric.self_subset_cthickening (δ := ρ)
      secondWholePredecessorUnion).trans (hN r hr))

private theorem based_group_map_comp {X Y Z : Type}
    [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    {x : X} {y : Y} {z : Z} (f : C(X, Y)) (g : C(Y, Z))
    (hf : f x = y) (hg : g y = z) :
    (FundamentalGroup.mapOfEq g hg).comp (FundamentalGroup.mapOfEq f hf) =
      FundamentalGroup.mapOfEq (g.comp f) ((congrArg g hf).trans hg) := by
  subst y
  subst z
  ext p
  simp only [MonoidHom.comp_apply, FundamentalGroup.mapOfEq_apply,
    Path.Homotopic.Quotient.cast_rfl_rfl, Path.Homotopic.Quotient.map_comp]

private theorem based_group_map_congr {X Y : Type}
    [TopologicalSpace X] [TopologicalSpace Y] {x : X} {y : Y}
    (f g : C(X, Y)) (hf : f x = y) (hg : g x = y) (hfg : f = g) :
    FundamentalGroup.mapOfEq f hf = FundamentalGroup.mapOfEq g hg := by
  subst g
  rfl

/-- Literal inclusion factorization through the SAME actual whole new
cell.  The two subset inputs are geometric inclusions only; neither is a
nullhomotopy/zero-map certificate.  All basepoint membership proofs are allowed. -/
theorem second_new_open_cell_core_map_eq_one
    (i : Fin 2) (P0 : Set stablePlane) (r : ℕ)
    (hCell : planeCell (secondNewCell i) ⊆ interior (stoppingCore r))
    (hCut : secondNewOpenCell i P0 ⊆ interior (stoppingCore r))
    (x : stablePlane) (hx : x ∈ secondNewOpenCell i P0)
    (hxCore : x ∈ interior (stoppingCore r))
    (g : FundamentalGroup ↥(secondNewOpenCell i P0) ⟨x, hx⟩) :
    FundamentalGroup.mapOfEq (ContinuousMap.inclusion hCut)
      (show (ContinuousMap.inclusion hCut) (⟨x, hx⟩ : secondNewOpenCell i P0) =
        (⟨x, hxCore⟩ : CoreInside r) from Subtype.ext rfl) g = 1 := by
  let f : C(↥(secondNewOpenCell i P0), ↥(planeCell (secondNewCell i))) :=
    ContinuousMap.inclusion inter_subset_left
  let j : C(↥(planeCell (secondNewCell i)), CoreInside r) :=
    ContinuousMap.inclusion hCell
  have hf : f (⟨x, hx⟩ : secondNewOpenCell i P0) =
      (⟨x, hx.1⟩ : planeCell (secondNewCell i)) := Subtype.ext rfl
  have hj : j (⟨x, hx.1⟩ : planeCell (secondNewCell i)) =
      (⟨x, hxCore⟩ : CoreInside r) := Subtype.ext rfl
  have hk : (ContinuousMap.inclusion hCut) (⟨x, hx⟩ : secondNewOpenCell i P0) =
      (⟨x, hxCore⟩ : CoreInside r) := Subtype.ext rfl
  letI : SimplyConnectedSpace ↥(planeCell (secondNewCell i)) :=
    originalStoppingCell_simplyConnectedSpace (secondNewCell i)
  have hmid : FundamentalGroup.mapOfEq f hf g = 1 := Subsingleton.elim _ _
  have hmaps :
      (FundamentalGroup.mapOfEq j hj).comp (FundamentalGroup.mapOfEq f hf) =
        FundamentalGroup.mapOfEq (ContinuousMap.inclusion hCut) hk := by
    rw [based_group_map_comp]
    apply based_group_map_congr
    apply ContinuousMap.ext
    intro z
    exact Subtype.ext rfl
  rw [← hmaps, MonoidHom.comp_apply, hmid, map_one]

/-- UNCONDITIONAL actual-object zero map.  A fixed whole-region buffer
and level precede every cut, basepoint, and class.  The map is the original
value-preserving inclusion into each later actual core interior. -/
theorem second_new_open_cell_core_maps_zero_uniformly :
    ∃ ρ : ℝ, 0 < ρ ∧ ∃ N : ℕ,
      (∀ r : ℕ, N ≤ r →
        Metric.cthickening ρ secondWholePredecessorUnion ⊆
          interior (stoppingCore r)) ∧
      ∀ r : ℕ, N ≤ r → ∀ i : Fin 2, ∀ P0 : Set stablePlane,
        ∃ hCut : secondNewOpenCell i P0 ⊆ interior (stoppingCore r),
          ∀ x : stablePlane, ∀ hx : x ∈ secondNewOpenCell i P0,
            ∀ hxCore : x ∈ interior (stoppingCore r),
              ∀ g : FundamentalGroup ↥(secondNewOpenCell i P0) ⟨x, hx⟩,
                FundamentalGroup.mapOfEq (ContinuousMap.inclusion hCut)
                  (show (ContinuousMap.inclusion hCut)
                    (⟨x, hx⟩ : secondNewOpenCell i P0) =
                      (⟨x, hxCore⟩ : CoreInside r) from Subtype.ext rfl) g = 1 := by
  obtain ⟨ρ, hρ, N, hN⟩ := second_whole_region_uniform_core_buffer
  refine ⟨ρ, hρ, N, hN, ?_⟩
  intro r hr i P0
  have hCell : planeCell (secondNewCell i) ⊆ interior (stoppingCore r) :=
    (second_new_whole_cell_subset_whole_region i).trans
      ((Metric.self_subset_cthickening (δ := ρ)
        secondWholePredecessorUnion).trans (hN r hr))
  have hCut : secondNewOpenCell i P0 ⊆ interior (stoppingCore r) :=
    inter_subset_left.trans hCell
  refine ⟨hCut, ?_⟩
  intro x hx hxCore g
  exact second_new_open_cell_core_map_eq_one i P0 r hCell hCut x hx hxCore g

/-- Every original circle in a cut of one new cell has an exact disk in
that SAME WHOLE cell.  No NDR and no unknown nullhomotopy is an input. -/
theorem second_new_open_cell_circle_fills_in_whole_cell
    (i : Fin 2) (P0 : Set stablePlane) (f : C(PathDisk.Sphere, stablePlane))
    (hf : range f ⊆ secondNewOpenCell i P0) :
    ∃ F : C(PathDisk.Disk, stablePlane),
      F.comp (ContinuousMap.inclusion Metric.sphere_subset_closedBall) = f ∧
      range F ⊆ planeCell (secondNewCell i) := by
  let fCell : C(PathDisk.Sphere, ↥(planeCell (secondNewCell i))) :=
    ⟨fun z => ⟨f z, (hf ⟨z, rfl⟩).1⟩,
      f.continuous.subtype_mk (fun z => (hf ⟨z, rfl⟩).1)⟩
  letI : SimplyConnectedSpace ↥(planeCell (secondNewCell i)) :=
    originalStoppingCell_simplyConnectedSpace (secondNewCell i)
  have h := SimplyConnectedSpace.paths_homotopic
    (ControlledCircle.spherePath fCell) (Path.refl _)
  let FCell := PathDisk.filling h
  let valMap : C(↥(planeCell (secondNewCell i)), stablePlane) :=
    ⟨Subtype.val, continuous_subtype_val⟩
  refine ⟨valMap.comp FCell, ?_, ?_⟩
  · apply ContinuousMap.ext
    intro z
    obtain ⟨t, rfl⟩ := ControlledCircle.boundaryPoint_surjective z
    change ((PathDisk.filling h)
      (ContinuousMap.inclusion Metric.sphere_subset_closedBall
        (PathDisk.boundaryPoint t))).val = f (PathDisk.boundaryPoint t)
    rw [PathDisk.filling_parameter]
    rfl
  · rintro x ⟨z, rfl⟩
    exact (FCell z).property

/-- The level is selected BEFORE every circle; each same whole-cell disk
lies in ALL later actual CoreInside sets.  Its range may leave `interior P0`. -/
theorem second_new_open_cell_exact_disks_in_all_later_cores :
    ∃ N : ℕ, ∀ i : Fin 2, ∀ P0 : Set stablePlane,
      ∀ f : C(PathDisk.Sphere, stablePlane),
        range f ⊆ secondNewOpenCell i P0 →
          ∃ F : C(PathDisk.Disk, stablePlane),
            F.comp (ContinuousMap.inclusion Metric.sphere_subset_closedBall) = f ∧
            range F ⊆ planeCell (secondNewCell i) ∧
            ∀ r : ℕ, N ≤ r → range F ⊆ interior (stoppingCore r) := by
  obtain ⟨N, hN⟩ := second_new_whole_cells_in_all_later_cores
  refine ⟨N, ?_⟩
  intro i P0 f hf
  obtain ⟨F, hboundary, hwhole⟩ :=
    second_new_open_cell_circle_fills_in_whole_cell i P0 f hf
  exact ⟨F, hboundary, hwhole, fun r hr => hwhole.trans (hN r hr i)⟩

end RauzyN4.R148ActualSecondMacroCellCoreZero
