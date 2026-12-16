import RauzyN4.R148ClosedNDRFundamentalGroupPushout
import RauzyN4.R148ClosedSideFrontierNDR
import RauzyN4.R148BoundaryIrreducibleFrontiers
import RauzyN4.OriginalStoppingCylinders
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Tactic

/-!
UNVERIFIED author candidate.  The literal Euclidean tile and the literal
closure of its Euclidean exterior are simply connected, with no caller
geometric certificate.  Their complete-side road connectivity is built
from CB's actual open-side paths, the full boundary's paths, and CJ's
actual near-frontier path in the whole closed side.  Standard CJ NDR data
is then supplied to CX's genuine original-inclusion pushout.

Whole affine stopping cells are transported only along the existing
actual ambient word homeomorphism.  This proves no frontier-avoiding
filling, open-side simple connectivity, one-sided 1-LC, collar or ball.
-/

noncomputable section
open Set Topology
open scoped ContinuousMap

namespace RauzyN4.R148ActualClosedSidesSimplyConnected

open R148ActualEuclideanBoundarySphere R148ActualSphereCompactification
open R148ActualClosedSideANE R148ClosedSideFrontierNDR
open R148ClosedNDRFundamentalGroupPushout
open DifferentialGeometry.Topology.VanKampen

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
set_option maxRecDepth 6000

/-- The actual original boundary, in its complete literal Euclidean image.
The input is the accepted original homotopy-sphere SC theorem, not H1=0. -/
theorem euclideanBoundary_simplyConnectedSpace :
    SimplyConnectedSpace ↥euclideanBoundary := by
  letI : SimplyConnectedSpace BoundarySpace :=
    R148BoundaryIrreducibleFrontiers.actualBoundary_simplyConnectedSpace
  exact boundaryCoordinatesHomeomorph.symm.toHomotopyEquiv.simplyConnectedSpace

theorem euclideanBoundary_pathConnectedSpace :
    PathConnectedSpace ↥euclideanBoundary := by
  letI : SimplyConnectedSpace ↥euclideanBoundary :=
    euclideanBoundary_simplyConnectedSpace
  infer_instance

/-- The real vector-space contraction supplies ambient SC. -/
theorem space3_simplyConnectedSpace : SimplyConnectedSpace Space3 := by
  infer_instance

/-- This keeps the original stable-plane topology and its actual coordinates. -/
theorem stablePlane_simplyConnectedSpace : SimplyConnectedSpace stablePlane := by
  letI : SimplyConnectedSpace Space3 := space3_simplyConnectedSpace
  exact planeEuclideanHomeomorph.toHomotopyEquiv.simplyConnectedSpace

/-- All times of the point trace are literally in the specified entire K. -/
def frontierNDRPointPath (K : Set Space3) (F : ClosedSideFrontierNDR K) (x : K) :
    Path x (F.homotopy (1, x)) where
  toFun t := F.homotopy (t, x)
  continuous_toFun := F.homotopy.continuous.comp
    (continuous_id.prodMk continuous_const)
  source' := F.starts_at_identity x
  target' := rfl

@[simp] theorem frontierNDRPointPath_apply
    (K : Set Space3) (F : ClosedSideFrontierNDR K) (x : K) (t : unitInterval) :
    frontierNDRPointPath K F x t = F.homotopy (t, x) := rfl

/-- The whole closed side is road connected by actual concatenated paths.
This lemma does not claim that NDR alone makes an arbitrary side road
connected; the open-side decomposition, its paths and frontier density
are explicit.  The actual applications below provide all of them. -/
theorem closedSide_pathConnected_from_openSide
    (K G : Set Space3) (F : ClosedSideFrontierNDR K)
    (hdecomp : G ∪ euclideanBoundary = K) (hG : IsPathConnected G)
    (hSclosure : euclideanBoundary ⊆ closure G)
    [PathConnectedSpace ↥euclideanBoundary] : PathConnectedSpace ↥K := by
  letI : PathConnectedSpace ↥G := isPathConnected_iff_pathConnectedSpace.mp hG
  obtain ⟨s, hs⟩ := actualBoundary_nonempty
  obtain ⟨y, hyG, hsy⟩ :=
    (Metric.mem_closure_iff.mp (hSclosure hs)) F.innerRadius F.innerRadius_pos
  have hGK : G ⊆ K := by
    intro x hx
    rw [← hdecomp]
    exact Or.inl hx
  let toK : C(G, K) :=
    ⟨Set.inclusion hGK, continuous_inclusion hGK⟩
  let boundaryToK : C(euclideanBoundary, K) :=
    ⟨Set.inclusion F.boundary_subset, continuous_inclusion F.boundary_subset⟩
  let yK : K := ⟨y, hGK hyG⟩
  let sK : K := boundaryToK ⟨s, hs⟩
  have hnear : Metric.infDist y euclideanBoundary < F.innerRadius := by
    exact lt_of_le_of_lt (Metric.infDist_le_dist_of_mem hs)
      (by simpa only [dist_comm] using hsy)
  have hcontrol : (F.control yK : ℝ) < 1 := by
    rw [F.control_formula]
    exact lt_of_le_of_lt (min_le_right _ _)
      ((div_lt_one F.innerRadius_pos).mpr hnear)
  let z : euclideanBoundary :=
    ⟨(F.homotopy (1, yK) : Space3), F.ends_in_boundary yK hcontrol⟩
  have hyAnchor : Joined yK sK := by
    exact ⟨(frontierNDRPointPath K F yK).trans
      ((PathConnectedSpace.somePath z ⟨s, hs⟩).map boundaryToK.continuous)⟩
  have each : ∀ x : K, Joined x sK := by
    intro x
    have hx : (x : Space3) ∈ G ∪ euclideanBoundary := by
      rw [hdecomp]
      exact x.property
    rcases hx with hxG | hxS
    · exact ⟨((PathConnectedSpace.somePath (⟨x.val, hxG⟩ : G)
        ⟨y, hyG⟩).map toK.continuous).trans hyAnchor.somePath⟩
    · exact ⟨(PathConnectedSpace.somePath (⟨x.val, hxS⟩ : euclideanBoundary)
        ⟨s, hs⟩).map boundaryToK.continuous⟩
  exact ⟨⟨sK⟩, fun x y => (each x).trans (each y).symm⟩

/-- Every point of the complete compact side is connected by a path in
that side, including every original frontier point. -/
theorem euclideanTile_pathConnectedSpace : PathConnectedSpace ↥euclideanTile := by
  letI : PathConnectedSpace ↥euclideanBoundary := euclideanBoundary_pathConnectedSpace
  exact closedSide_pathConnected_from_openSide euclideanTile euclideanInside
    euclideanTile_frontierNDR euclideanInside_union_boundary
    euclideanInside_isPathConnected boundary_subset_closureInside

/-- The complete NONCOMPACT closed exterior uses its own original CJ
homotopy and CB's genuine whole open exterior paths. -/
theorem closureOutside_pathConnectedSpace :
    PathConnectedSpace ↥(closure euclideanOutside) := by
  letI : PathConnectedSpace ↥euclideanBoundary := euclideanBoundary_pathConnectedSpace
  exact closedSide_pathConnected_from_openSide (closure euclideanOutside) euclideanOutside
    closureOutside_frontierNDR
    (euclideanOutside_union_boundary.trans closureOutside.symm)
    euclideanOutside_isPathConnected boundary_subset_closureOutside

theorem actual_closed_sides_pathConnected :
    IsPathConnected euclideanTile ∧ IsPathConnected (closure euclideanOutside) :=
  ⟨isPathConnected_iff_pathConnectedSpace.mpr euclideanTile_pathConnectedSpace,
    isPathConnected_iff_pathConnectedSpace.mpr closureOutside_pathConnectedSpace⟩

/-- Identity of the WHOLE original closed-cover intersection. -/
theorem actualClosedSides_inter_eq_boundary :
    euclideanTile ∩ closure euclideanOutside = euclideanBoundary := by
  rw [← closureInside]
  exact closures_inter_eq_boundary

theorem actualClosedSides_union_eq_univ :
    euclideanTile ∪ closure euclideanOutside = univ := by
  rw [← closureInside]
  exact closures_union_eq_univ

theorem tile_boundary_iff_mem_closedOutside (x : euclideanTile) :
    (x : Space3) ∈ euclideanBoundary ↔ (x : Space3) ∈ closure euclideanOutside := by
  constructor
  · intro hx
    exact boundary_subset_closureOutside hx
  · intro hx
    rw [← actualClosedSides_inter_eq_boundary]
    exact ⟨x.property, hx⟩

/-- CJ's actual tile-side NDR is converted to CK data with the literal
closed exterior predicate; fixedness is on the entire actual intersection. -/
def actualClosedSidesNDR :
    R148ClosedNDRMayerVietoris.ClosedNDRData euclideanTile (closure euclideanOutside) where
  control := euclideanTile_frontierNDR.control
  deform := euclideanTile_frontierNDR.homotopy
  control_zero_iff := fun x =>
    (euclideanTile_frontierNDR.control_zero_iff x).trans
      (tile_boundary_iff_mem_closedOutside x)
  deform_zero := euclideanTile_frontierNDR.starts_at_identity
  deform_fixed := by
    intro x hx t
    have hxS := (tile_boundary_iff_mem_closedOutside x).mpr hx
    exact euclideanTile_frontierNDR.fixes_whole_boundary t ⟨x.val, hxS⟩
  deform_one := fun x hx =>
    boundary_subset_closureOutside (euclideanTile_frontierNDR.ends_in_boundary x hx)

theorem actualClosedSides_inter_simplyConnectedSpace :
    SimplyConnectedSpace ↥(euclideanTile ∩ closure euclideanOutside) := by
  letI : SimplyConnectedSpace ↥euclideanBoundary := euclideanBoundary_simplyConnectedSpace
  exact (Homeomorph.setCongr actualClosedSides_inter_eq_boundary).toHomotopyEquiv.simplyConnectedSpace

/-- The genuine original inclusion square at ANY actual frontier point.
No path-connectivity or pushout certificate is supplied by its caller. -/
theorem actual_closed_sides_fundamentalGroup_isPushout
    (s : Space3) (hs : s ∈ euclideanBoundary) :
    basedGroupSquareIsPushoutStatement euclideanTile (closure euclideanOutside) s
      (actualClosedSides_inter_eq_boundary.symm ▸ hs) := by
  letI : PathConnectedSpace ↥euclideanTile := euclideanTile_pathConnectedSpace
  letI : PathConnectedSpace ↥(closure euclideanOutside) := closureOutside_pathConnectedSpace
  letI : SimplyConnectedSpace ↥(euclideanTile ∩ closure euclideanOutside) :=
    actualClosedSides_inter_simplyConnectedSpace
  exact closed_ndr_fundamentalGroup_isPushout euclideanTile (closure euclideanOutside)
    actualClosedSidesNDR euclideanTile_isClosed isClosed_closure
    actualClosedSides_union_eq_univ s (actualClosedSides_inter_eq_boundary.symm ▸ hs)

/-- Both ENTIRE actual closed sides are simply connected, unconditionally.
Only the actual accepted CJ standard NDR and CB/CF/CX maps are used. -/
theorem actual_closed_sides_simplyConnected :
    SimplyConnectedSpace ↥euclideanTile ∧
      SimplyConnectedSpace ↥(closure euclideanOutside) := by
  letI : PathConnectedSpace ↥euclideanTile := euclideanTile_pathConnectedSpace
  letI : PathConnectedSpace ↥(closure euclideanOutside) := closureOutside_pathConnectedSpace
  letI : SimplyConnectedSpace ↥(euclideanTile ∩ closure euclideanOutside) :=
    actualClosedSides_inter_simplyConnectedSpace
  letI : SimplyConnectedSpace Space3 := space3_simplyConnectedSpace
  obtain ⟨s, hs⟩ := actualBoundary_nonempty
  exact closed_ndr_sides_simplyConnected euclideanTile (closure euclideanOutside)
    actualClosedSidesNDR euclideanTile_isClosed isClosed_closure
    actualClosedSides_union_eq_univ s (actualClosedSides_inter_eq_boundary.symm ▸ hs)

theorem euclideanTile_simplyConnectedSpace : SimplyConnectedSpace ↥euclideanTile :=
  actual_closed_sides_simplyConnected.1

theorem closureOutside_simplyConnectedSpace :
    SimplyConnectedSpace ↥(closure euclideanOutside) :=
  actual_closed_sides_simplyConnected.2

/-- Every basepoint of each full closed side has the trivial ACTUAL group. -/
theorem actual_closed_sides_fundamentalGroups_trivial
    (a : euclideanTile) (b : closure euclideanOutside) :
    (∀ g : FundamentalGroup ↥euclideanTile a, g = 1) ∧
      (∀ g : FundamentalGroup ↥(closure euclideanOutside) b, g = 1) := by
  letI : SimplyConnectedSpace ↥euclideanTile := euclideanTile_simplyConnectedSpace
  letI : SimplyConnectedSpace ↥(closure euclideanOutside) := closureOutside_simplyConnectedSpace
  exact ⟨fun _ => Subsingleton.elim _ _, fun _ => Subsingleton.elim _ _⟩

/-! Transport to the unchanged original stable-plane closed sides and
the COMPLETE affine/stopping cylinders by actual ambient homeomorphisms. -/

def originalTileEuclideanHomeomorph : ↥(planeTranslate 0) ≃ₜ ↥euclideanTile :=
  planeEuclideanHomeomorph.image (planeTranslate 0)

@[simp] theorem originalTileEuclideanHomeomorph_val (x : planeTranslate 0) :
    (originalTileEuclideanHomeomorph x : Space3) = planeEuclideanHomeomorph x.val := rfl

def originalClosedOutsideEuclideanHomeomorph :
    ↥(closure ((planeTranslate 0)ᶜ)) ≃ₜ ↥(closure euclideanOutside) :=
  (planeEuclideanHomeomorph.image (closure ((planeTranslate 0)ᶜ))).trans
    (Homeomorph.setCongr (planeEuclideanHomeomorph.image_closure ((planeTranslate 0)ᶜ)))

@[simp] theorem originalClosedOutsideEuclideanHomeomorph_val
    (x : closure ((planeTranslate 0)ᶜ)) :
    (originalClosedOutsideEuclideanHomeomorph x : Space3) =
      planeEuclideanHomeomorph x.val := rfl

theorem originalTile_simplyConnectedSpace : SimplyConnectedSpace ↥(planeTranslate 0) := by
  letI : SimplyConnectedSpace ↥euclideanTile := euclideanTile_simplyConnectedSpace
  exact originalTileEuclideanHomeomorph.toHomotopyEquiv.simplyConnectedSpace

theorem originalClosedOutside_simplyConnectedSpace :
    SimplyConnectedSpace ↥(closure ((planeTranslate 0)ᶜ)) := by
  letI : SimplyConnectedSpace ↥(closure euclideanOutside) := closureOutside_simplyConnectedSpace
  exact originalClosedOutsideEuclideanHomeomorph.toHomotopyEquiv.simplyConnectedSpace

/-- The complete parent tile is mapped to the complete word cylinder. -/
def originalTilePlaneCylinderHomeomorph (w : PairWord) :
    ↥(planeTranslate 0) ≃ₜ ↥(planeCylinder w) :=
  ((AffineCylinderInteriors.wordHomeomorph w).image (planeTranslate 0)).trans
    (Homeomorph.setCongr (AffineCylinderInteriors.wordHomeomorph_image_tile w))

@[simp] theorem originalTilePlaneCylinderHomeomorph_val
    (w : PairWord) (x : planeTranslate 0) :
    (originalTilePlaneCylinderHomeomorph w x : stablePlane) =
      AffineCylinderInteriors.wordHomeomorph w x.val := rfl

theorem originalTilePlaneCylinderHomeomorph_r4_value
    (w : PairWord) (x : planeTranslate 0) :
    ((originalTilePlaneCylinderHomeomorph w x : stablePlane) : R4) =
      RauzyN4.affineWord w (x.val : R4) := by
  rw [originalTilePlaneCylinderHomeomorph_val]
  exact AffineCylinderInteriors.wordHomeomorph_val w x.val

theorem planeCylinder_simplyConnectedSpace (w : PairWord) :
    SimplyConnectedSpace ↥(planeCylinder w) := by
  letI : SimplyConnectedSpace ↥(planeTranslate 0) := originalTile_simplyConnectedSpace
  exact (originalTilePlaneCylinderHomeomorph w).symm.toHomotopyEquiv.simplyConnectedSpace

/-- Only actual complete first-return stopping words are used here; their
FULL cylinder identity is the accepted OriginalStopping theorem. -/
def originalTileStoppingCellHomeomorph (blocks : OriginalStopping.Blocks) :
    ↥(planeTranslate 0) ≃ₜ ↥(OriginalStopping.planeCell blocks) :=
  (originalTilePlaneCylinderHomeomorph (OriginalStopping.word blocks)).trans
    (Homeomorph.setCongr (OriginalStopping.planeCell_eq_planeCylinder blocks).symm)

@[simp] theorem originalTileStoppingCellHomeomorph_val
    (blocks : OriginalStopping.Blocks) (x : planeTranslate 0) :
    (originalTileStoppingCellHomeomorph blocks x : stablePlane) =
      AffineCylinderInteriors.wordHomeomorph (OriginalStopping.word blocks) x.val := rfl

theorem originalTileStoppingCellHomeomorph_r4_value
    (blocks : OriginalStopping.Blocks) (x : planeTranslate 0) :
    ((originalTileStoppingCellHomeomorph blocks x : stablePlane) : R4) =
      RauzyN4.affineWord (OriginalStopping.word blocks) (x.val : R4) := by
  rw [originalTileStoppingCellHomeomorph_val]
  exact AffineCylinderInteriors.wordHomeomorph_val (OriginalStopping.word blocks) x.val

theorem originalStoppingCell_simplyConnectedSpace (blocks : OriginalStopping.Blocks) :
    SimplyConnectedSpace ↥(OriginalStopping.planeCell blocks) := by
  letI : SimplyConnectedSpace ↥(planeTranslate 0) := originalTile_simplyConnectedSpace
  exact (originalTileStoppingCellHomeomorph blocks).symm.toHomotopyEquiv.simplyConnectedSpace

end RauzyN4.R148ActualClosedSidesSimplyConnected
