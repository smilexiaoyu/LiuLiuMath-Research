import RauzyN4.R148ReferenceZonotope
import RauzyN4.ColouredPairKernel
import Mathlib.Data.Finset.Max
import RauzyN4.ColouredArcHomeomorphs
import RauzyN4.CommonPointSingletons
import RauzyN4.R148OriginalRootCellDisks
import RauzyN4.R148ActualMacroPredecessorNormalization
import RauzyN4.R148AffineRootMemberBoundary
import RauzyN4.ColouredSubtiles
import RauzyN4.IntegerCarry
import RauzyN4.SeamCircleReplacement
import RauzyN4.SeamCircleSubfamily
import DifferentialGeometry.Topology.PiecewiseLinear.BallStarring
import RauzyN4.BingPlanarInnerDisk
import RauzyN4.BingBoundaryBarrierCapture
import DifferentialGeometry.Topology.PiecewiseLinear.ComplexUnion
import DifferentialGeometry.Topology.PiecewiseLinear.ManifoldWithBoundary
import RauzyN4.BingCleanCollarRepair
import Mathlib.Topology.MetricSpace.Thickening
import RauzyN4.TwoEndpointIntersectionRecognition
import RauzyN4.BingDiskSurfaceGeneralPosition
import RauzyN4.DiskSeamInteriorPosition
import RauzyN4.CoordinateAtlasCrossing
import RauzyN4.BingTerminalPatchEngulfing
import Mathlib.Topology.Compactness.Compact
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Data.Fintype.EquivFin
import DifferentialGeometry.Topology.Connected.ClosedCover
import DifferentialGeometry.Topology.PiecewiseLinear.PLHomeomorphGluing
import DifferentialGeometry.Topology.PiecewiseLinear.DiskCapping
import DifferentialGeometry.Topology.PiecewiseLinear.BallHomotopy
import Mathlib.Topology.Homotopy.Basic
import RauzyN4.BingSeparatingPLRadial
import RauzyN4.TuckerSurgeryCertified
import DifferentialGeometry.Topology.BicollaredComplement
import DifferentialGeometry.Topology.Connected.CompactRegion
import DifferentialGeometry.Topology.PiecewiseLinear.BicollarEmbedding
import DifferentialGeometry.Topology.PiecewiseLinear.BallRegularClosed
import RauzyN4.BingFiniteSeparatingCompressionSaturatedControl
import DifferentialGeometry.Topology.PiecewiseLinear.BallComplement
import DifferentialGeometry.Topology.PiecewiseLinear.CircleParametrization
import RauzyN4.BingClosedSideRepair
import RauzyN4.BingSphereSideFrontier
import DifferentialGeometry.Topology.Connected.FrontierCover
import RauzyN4.BingOriginalMeshGeometry
import Mathlib.Analysis.InnerProductSpace.PiL2
import RauzyN4.OriginalComplementOneULCCertified
import RauzyN4.BingSphereSideCollar
import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Topology.TietzeExtension
import RauzyN4.BingSphereNeighborhoodRetraction
import RauzyN4.BingActualBridgeAndInside
import DifferentialGeometry.External.CanonicalTopology.Topology.Homology.Homotopy
import DifferentialGeometry.External.CanonicalTopology.Topology.Homology.SphereTopHomology
import DifferentialGeometry.Topology.PiecewiseLinear.OneManifoldComponents
import DifferentialGeometry.Topology.PiecewiseLinear.OneManifoldBoundary
import Mathlib.Topology.UniformSpace.CompactConvergence

/- BEGIN R148FirstReturnReferenceSplit -/
section OriginR148FirstReturnReferenceSplit
/-!
A concrete first-return reference split of the existing balanced zonotope.
The four right carriers are images of the four lower cube facets. They cover
Z, are full-dimensional compact convex balls, and have exactly the actual
four first-return tiles' pairwise nonempty incidence.

This is ONE produced finite layer. No iterated parent compatibility, no
higher-contact identification on the actual side, and no mesh limit is
asserted here. In particular no child Rauzy tile is assumed to be a ball.
-/

noncomputable section
open Set Topology

namespace RauzyN4.R148FirstReturnReferenceSplit
open R148Reference

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2000000

/-- The i-th lower facet of the coefficient cube. -/
def lowerFace (i : Fin 4) : Set Coefficients :=
  cube ∩ {t | t i = 0}

/-- A genuinely specified three-dimensional reference carrier. -/
def rightCell (i : Fin 4) : Set R148Reference.E := L '' lowerFace i

theorem L_sub_const (t : Coefficients) (a : ℝ) :
    L (fun j => t j - a) = L t := by
  apply (EuclideanSpace.equiv (Fin 3) ℝ).injective
  funext j
  change (t j.castSucc - a) - (t 3 - a) = t j.castSucc - t 3
  ring

private theorem differences_of_L_eq {t u : Coefficients} (h : L t = L u)
    (j : Fin 4) : t j - t 3 = u j - u 3 := by
  fin_cases j
  · exact congrArg (fun x : R148Reference.E => x 0) h
  · exact congrArg (fun x : R148Reference.E => x 1) h
  · exact congrArg (fun x : R148Reference.E => x 2) h
  · simp

/-- L is injective after fixing any one coefficient to zero. -/
theorem coefficients_eq_of_same_zero {t u : Coefficients} (i : Fin 4)
    (ht : t i = 0) (hu : u i = 0) (h : L t = L u) : t = u := by
  have hi := differences_of_L_eq h i
  rw [ht, hu] at hi
  have hlast : t 3 = u 3 := by linarith
  funext j
  have hj := differences_of_L_eq h j
  linarith

/-- Even different lower facets share the same normalized representative. -/
theorem coefficients_eq_of_lower_faces {t u : Coefficients} {i j : Fin 4}
    (ht : t ∈ lowerFace i) (hu : u ∈ lowerFace j) (h : L t = L u) : t = u := by
  have hi := differences_of_L_eq h i
  have hj := differences_of_L_eq h j
  have hti : t i = 0 := ht.2
  have huj : u j = 0 := hu.2
  have huni : 0 ≤ u i := hu.1.1 i
  have htnj : 0 ≤ t j := ht.1.1 j
  rw [hti] at hi
  rw [huj] at hj
  have hlast : t 3 = u 3 := by linarith
  funext k
  have hk := differences_of_L_eq h k
  linarith

theorem lowerFace_compact (i : Fin 4) : IsCompact (lowerFace i) := by
  apply cube_compact.of_isClosed_subset
  · exact cube_compact.isClosed.inter
      (isClosed_eq (continuous_apply i) continuous_const)
  · exact inter_subset_left

theorem lowerFace_convex (i : Fin 4) : Convex ℝ (lowerFace i) := by
  intro t ht u hu a b ha hb hab
  refine ⟨(convex_Icc (0 : Coefficients) 1) ht.1 hu.1 ha hb hab, ?_⟩
  change a * t i + b * u i = 0
  rw [ht.2, hu.2]
  ring

theorem rightCell_compact (i : Fin 4) : IsCompact (rightCell i) :=
  (lowerFace_compact i).image L_continuous

theorem rightCell_convex (i : Fin 4) : Convex ℝ (rightCell i) :=
  (lowerFace_convex i).linear_image L

theorem rightCell_subset_Z (i : Fin 4) : rightCell i ⊆ Z :=
  image_mono inter_subset_left

theorem zero_mem_rightCell (i : Fin 4) : (0 : R148Reference.E) ∈ rightCell i := by
  refine ⟨0, ⟨?_, rfl⟩, ?_⟩
  · exact ⟨le_rfl, by intro j; norm_num⟩
  · exact L.map_zero

/-- Subtracting the least coefficient gives an actual cover of all of Z. -/
theorem rightCell_cover : (⋃ i : Fin 4, rightCell i) = Z := by
  apply Subset.antisymm (iUnion_subset rightCell_subset_Z)
  rintro x ⟨t, ht, rfl⟩
  obtain ⟨i, _, hmin⟩ := Finset.exists_min_image (Finset.univ : Finset (Fin 4)) t
    Finset.univ_nonempty
  let u : Coefficients := fun j => t j - t i
  have hu : u ∈ lowerFace i := by
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · intro j
      exact sub_nonneg.mpr (hmin j (Finset.mem_univ j))
    · intro j
      have hi : 0 ≤ t i := ht.1 i
      have hj : t j ≤ 1 := ht.2 j
      change t j - t i ≤ 1
      linarith
    · exact sub_self _
  exact mem_iUnion.mpr ⟨i, u, hu, L_sub_const t (t i)⟩

/-- The whole shared reference face, not just one chosen common point. -/
theorem rightCell_inter (i j : Fin 4) :
    rightCell i ∩ rightCell j = L '' (lowerFace i ∩ lowerFace j) := by
  apply Subset.antisymm
  · rintro x ⟨⟨t, ht, htx⟩, ⟨u, hu, hux⟩⟩
    have htu : t = u := coefficients_eq_of_lower_faces ht hu (htx.trans hux.symm)
    exact ⟨t, ⟨ht, htu.symm ▸ hu⟩, htx⟩
  · rintro x ⟨t, ⟨hi, hj⟩, rfl⟩
    exact ⟨⟨t, hi, rfl⟩, ⟨t, hj, rfl⟩⟩

/-- An explicit continuous section of L into the i-th coefficient hyperplane. -/
def baseCoefficients (x : R148Reference.E) : Coefficients :=
  Fin.snoc (fun j : Fin 3 => x j) 0

def faceSection (i : Fin 4) (x : R148Reference.E) : Coefficients :=
  fun j => baseCoefficients x j - baseCoefficients x i

theorem baseCoefficients_continuous : Continuous baseCoefficients := by
  apply continuous_pi
  intro j
  fin_cases j <;> simp only [baseCoefficients, Fin.snoc_castSucc, Fin.snoc_last] <;> fun_prop

theorem faceSection_continuous (i : Fin 4) : Continuous (faceSection i) := by
  apply continuous_pi
  intro j
  exact ((continuous_apply j).comp baseCoefficients_continuous).sub
    ((continuous_apply i).comp baseCoefficients_continuous)

theorem faceSection_zero (i : Fin 4) (x : R148Reference.E) : faceSection i x i = 0 :=
  sub_self _

theorem L_baseCoefficients (x : R148Reference.E) : L (baseCoefficients x) = x := by
  apply (EuclideanSpace.equiv (Fin 3) ℝ).injective
  funext j
  change baseCoefficients x j.castSucc - baseCoefficients x (Fin.last 3) = x j
  simp only [baseCoefficients, Fin.snoc_castSucc, Fin.snoc_last, sub_zero]

theorem L_faceSection (i : Fin 4) (x : R148Reference.E) : L (faceSection i x) = x :=
  (L_sub_const (baseCoefficients x) (baseCoefficients x i)).trans (L_baseCoefficients x)

theorem faceSection_L {t : Coefficients} (i : Fin 4) (ht : t i = 0) :
    faceSection i (L t) = t :=
  coefficients_eq_of_same_zero i (faceSection_zero i (L t)) ht (L_faceSection i (L t))

/-- The explicit carriers have ambient interior, so they are three-dimensional. -/
theorem rightCell_interior_nonempty (i : Fin 4) : (interior (rightCell i)).Nonempty := by
  classical
  let c : Coefficients := fun j => if j = i then 0 else 1 / 2
  let x : R148Reference.E := L c
  let O : Set R148Reference.E := ⋂ j : Fin 4,
    if j = i then univ else {y | 0 < faceSection i y j ∧ faceSection i y j < 1}
  have hc : c i = 0 := by simp [c]
  have hsec : faceSection i x = c := faceSection_L i hc
  have hO : IsOpen O := by
    apply isOpen_iInter_of_finite
    intro j
    split_ifs
    · exact isOpen_univ
    · exact (isOpen_lt continuous_const
        ((continuous_apply j).comp (faceSection_continuous i))).inter
        (isOpen_lt ((continuous_apply j).comp (faceSection_continuous i)) continuous_const)
  have hx : x ∈ O := by
    apply mem_iInter.mpr
    intro j
    by_cases hji : j = i
    · simp only [if_pos hji, mem_univ]
    · simp only [if_neg hji, mem_setOf_eq, hsec, c, hji, if_false]
      norm_num
  have hsub : O ⊆ rightCell i := by
    intro y hy
    refine ⟨faceSection i y, ⟨⟨?_, ?_⟩, faceSection_zero i y⟩, L_faceSection i y⟩
    · intro j
      by_cases hji : j = i
      · subst j
        change (0 : ℝ) ≤ faceSection i y i
        simp only [faceSection_zero, le_refl]
      · have hj := mem_iInter.mp hy j
        simp only [if_neg hji, mem_setOf_eq] at hj
        exact hj.1.le
    · intro j
      by_cases hji : j = i
      · subst j
        rw [faceSection_zero]
        norm_num
      · have hj := mem_iInter.mp hy j
        simp only [if_neg hji, mem_setOf_eq] at hj
        exact hj.2.le
  exact ⟨x, (interior_maximal hsub hO) hx⟩

/-- Genuine reference three-balls, independently of all original tile ball claims. -/
theorem rightCell_closedBall (i : Fin 4) :
    Nonempty (↥(rightCell i) ≃ₜ ↥(Metric.closedBall (0 : R148Reference.E) 1)) := by
  obtain ⟨h, _, hc, _⟩ := exists_homeomorph_image_interior_closure_frontier_eq_unitBall
    (rightCell_convex i) (rightCell_interior_nonempty i) (rightCell_compact i).isBounded
  have he : h '' rightCell i = Metric.closedBall (0 : R148Reference.E) 1 := by
    simpa only [(rightCell_compact i).isClosed.closure_eq] using hc
  exact ⟨(h.image (rightCell i)).trans (Homeomorph.setCongr he)⟩

/-- Actual original first-return contacts, certified by the live carry kernel. -/
theorem actual_firstReturn_pair_nonempty (i j : Coloured.Colour) :
    (Coloured.tile i ∩ Coloured.tile j).Nonempty := by
  have hr : Coloured.Kernel.rank (i, 18, j) = 0 := by
    fin_cases i <;> fin_cases j <;> rfl
  have hz : Coloured.Kernel.carryVector 18 = (0 : Z4) := by decide
  have h := (Coloured.Kernel.pair_nonempty_iff_rank_zero (i, 18, j)).mpr hr
  simpa only [Coloured.Kernel.state, hz, Coloured.pairSet, proj_zero, sub_zero,
    Set.inter_def] using h

/-- Both directions of first-layer pair incidence are proved, not hypothesized. -/
theorem firstReturn_pair_incidence (i j : Fin 4) :
    (Coloured.tile i ∩ Coloured.tile j).Nonempty ↔
      (rightCell i ∩ rightCell j).Nonempty := by
  constructor
  · intro _
    exact ⟨0, zero_mem_rightCell i, zero_mem_rightCell j⟩
  · intro _
    exact actual_firstReturn_pair_nonempty i j

/-- A complete concrete first layer on both actual and reference bodies. -/
theorem firstReturn_reference_layer :
    (⋃ i : Fin 4, Coloured.tile i) = originalTile ∧
    (⋃ i : Fin 4, rightCell i) = Z ∧
    (∀ i, IsCompact (Coloured.tile i) ∧ IsCompact (rightCell i) ∧
      (Coloured.tile i).Nonempty ∧ (rightCell i).Nonempty) ∧
    (∀ i, Convex ℝ (rightCell i) ∧ (interior (rightCell i)).Nonempty) ∧
    (∀ i j, (Coloured.tile i ∩ Coloured.tile j).Nonempty ↔
      (rightCell i ∩ rightCell j).Nonempty) := by
  refine ⟨Coloured.tiles_cover, rightCell_cover, ?_, ?_, firstReturn_pair_incidence⟩
  · intro i
    exact ⟨Coloured.tile_compact i, rightCell_compact i, Coloured.tile_nonempty i,
      ⟨0, zero_mem_rightCell i⟩⟩
  · intro i
    exact ⟨rightCell_convex i, rightCell_interior_nonempty i⟩

end RauzyN4.R148FirstReturnReferenceSplit
end
end OriginR148FirstReturnReferenceSplit
/- END R148FirstReturnReferenceSplit -/


/- BEGIN R148FirstReturnHigherContacts -/
section OriginR148FirstReturnHigherContacts
/-!
Exact higher contacts of the four COMPLETE original first-return tiles.
The four triple intersections are actual interval carriers, and any two
meet exactly at the single quadruple point. The endpoint data is checked
against the original finite certificates, not inferred from pair cliques.

The reference multiple contacts are also computed from their coefficient
carriers. No two-dimensional pair contact is asserted to be a disk here.
-/

noncomputable section
open Set Topology

namespace RauzyN4.R148FirstReturnHigherContacts
open Coloured Coloured.Common
open R148Reference R148FirstReturnReferenceSplit

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000

/-- The triple omitting colour i. -/
def triple (i : Fin 4) : Set R4 := {x | ∀ j : Fin 4, j ≠ i → x ∈ tile j}

def quadruple : Set R4 := {x | ∀ i : Fin 4, x ∈ tile i}

def tripleColours : Fin 4 → List Colour := ![[1,2,3],[0,2,3],[0,1,3],[0,1,2]]
def tripleState : Fin 4 → Data.StateId := ![126,63,55,54]
def tripleArc : Fin 4 → ArcData.ArcId := ![34,5,1,0]

theorem tripleColours_mem (i j : Fin 4) : j ∈ tripleColours i ↔ j ≠ i := by
  fin_cases i <;> fin_cases j <;> decide

theorem triple_config (i : Fin 4) :
    Data.config (tripleState i) = (tripleColours i).map (fun j => (j, (0 : Z4))) := by
  fin_cases i <;> decide

theorem triple_arc_state (i : Fin 4) : ArcData.arcId (tripleArc i) = tripleState i := by
  fin_cases i <;> decide

/-- This identifies the whole infinite-address intersection. -/
theorem triple_eq_contact (i : Fin 4) : triple i = contact (tripleState i) := by
  ext x
  change (∀ j : Fin 4, j ≠ i → x ∈ tile j) ↔
    x ∈ stablePlane ∧ ∀ p ∈ Data.config (tripleState i), x - proj p.2 ∈ tile p.1
  rw [triple_config]
  constructor
  · intro hx
    obtain ⟨j, hj⟩ := exists_ne i
    refine ⟨originalTile_subset_plane (tile_subset j (hx j hj)), ?_⟩
    intro p hp
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hp
    simpa only [proj_zero, sub_zero] using hx j ((tripleColours_mem i j).mp hj)
  · intro hx j hji
    have hp : (j, (0 : Z4)) ∈ (tripleColours i).map (fun k => (k, (0 : Z4))) :=
      List.mem_map.mpr ⟨j, (tripleColours_mem i j).mpr hji, rfl⟩
    simpa only [proj_zero, sub_zero] using hx.2 (j, (0 : Z4)) hp

theorem triple_eq_arc (i : Fin 4) : triple i = ArcGeometry.originalArc (tripleArc i) := by
  rw [ArcGeometry.originalArc, triple_arc_state, triple_eq_contact]

/-- The original arc homeomorphism, with its original endpoints retained. -/
def tripleHomeomorph (i : Fin 4) : Set.Icc (0 : ℝ) 1 ≃ₜ ↥(triple i) :=
  (ArcGeometry.originalArcHomeomorph (tripleArc i)).trans
    (Homeomorph.setCongr (triple_eq_arc i).symm)

theorem quadruple_eq_contact : quadruple = contact 210 := by
  have hc : Data.config 210 = [(0, (0 : Z4)), (1, 0), (2, 0), (3, 0)] := by decide
  ext x
  change (∀ i : Fin 4, x ∈ tile i) ↔
    x ∈ stablePlane ∧ ∀ p ∈ Data.config 210, x - proj p.2 ∈ tile p.1
  rw [hc]
  constructor
  · intro hx
    refine ⟨originalTile_subset_plane (tile_subset 0 (hx 0)), ?_⟩
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl <;>
      simpa only [proj_zero, sub_zero] using hx _
  · intro hx i
    have hp : (i, (0 : Z4)) ∈ [(0, (0 : Z4)), (1, 0), (2, 0), (3, 0)] := by
      fin_cases i <;> simp
    simpa only [proj_zero, sub_zero] using hx.2 (i, (0 : Z4)) hp

def centralNumerator : Z4 := ![-1,-1,-1,-1]
def centralPoint : R4 := Kernel.rationalPoint centralNumerator

/-- Fourfold nonemptiness and uniqueness, certified by the common-point graph. -/
theorem quadruple_singleton : quadruple = {centralPoint} := by
  rw [quadruple_eq_contact]
  have hs : (210 : Data.StateId) ∈ Data.singletonIds := by decide
  have hn : Data.pointNum 210 = centralNumerator := by decide
  simpa only [contactPoint, hn, centralPoint] using contact_singleton hs

def centralSlot : Fin 4 → Fin 2 := ![1,1,0,1]
def outerSlot : Fin 4 → Fin 2 := ![0,0,1,0]
def outerNumerator : Fin 4 → Z4 :=
  ![![-2,-2,-2,-2], ![-5,-2,-2,-2], ![5,2,2,-1], ![-2,-2,-2,1]]
def outerPoint (i : Fin 4) : R4 := Kernel.rationalPoint (outerNumerator i)

theorem tripleHomeomorph_central (i : Fin 4) :
    (tripleHomeomorph i (VariableZipper.endParam (centralSlot i)) : R4) = centralPoint := by
  change (ArcGeometry.originalArcHomeomorph (tripleArc i)
    (VariableZipper.endParam (centralSlot i)) : R4) = centralPoint
  rw [ArcGeometry.originalArcHomeomorph_endpoints]
  have hn : ArcData.endpoint (tripleArc i) (centralSlot i) = centralNumerator := by
    fin_cases i <;> decide
  exact congrArg Kernel.rationalPoint hn

theorem tripleHomeomorph_outer (i : Fin 4) :
    (tripleHomeomorph i (VariableZipper.endParam (outerSlot i)) : R4) = outerPoint i := by
  change (ArcGeometry.originalArcHomeomorph (tripleArc i)
    (VariableZipper.endParam (outerSlot i)) : R4) = outerPoint i
  rw [ArcGeometry.originalArcHomeomorph_endpoints]
  have hn : ArcData.endpoint (tripleArc i) (outerSlot i) = outerNumerator i := by
    fin_cases i <;> decide
  exact congrArg Kernel.rationalPoint hn

theorem outerPoint_injective : Function.Injective outerPoint := by
  intro i j hij
  have hnum : outerNumerator i = outerNumerator j := certified_rationalPoint_injective hij
  have hinj : Function.Injective outerNumerator := by decide
  exact hinj hnum

theorem outerPoint_ne_central (i : Fin 4) : outerPoint i ≠ centralPoint := by
  intro he
  have hnum : outerNumerator i = centralNumerator := certified_rationalPoint_injective he
  have hn : outerNumerator i ≠ centralNumerator := by fin_cases i <;> decide
  exact hn hnum

/-- Different complete triple arcs have exactly their common endpoint. -/
theorem triple_inter (i j : Fin 4) (hij : i ≠ j) :
    triple i ∩ triple j = {centralPoint} := by
  rw [← quadruple_singleton]
  ext x
  constructor
  · rintro ⟨hi, hj⟩ k
    by_cases hk : k = i
    · subst k
      exact hj i hij
    · exact hi k hk
  · intro hx
    exact ⟨fun k _ => hx k, fun k _ => hx k⟩

/-- A reference multiple face is the image of the corresponding zero coordinates. -/
theorem reference_multiple_contact (J : Finset (Fin 4)) (hJ : J.Nonempty) :
    (⋂ j ∈ J, rightCell j) = L '' (cube ∩ {t | ∀ j ∈ J, t j = 0}) := by
  classical
  obtain ⟨j₀, hj₀⟩ := hJ
  ext x
  constructor
  · intro hx
    obtain ⟨t, ht, htx⟩ := mem_iInter.mp (mem_iInter.mp hx j₀) hj₀
    refine ⟨t, ⟨ht.1, ?_⟩, htx⟩
    intro j hj
    obtain ⟨u, hu, hux⟩ := mem_iInter.mp (mem_iInter.mp hx j) hj
    have htu : t = u := coefficients_eq_of_lower_faces ht hu (htx.trans hux.symm)
    exact htu.symm ▸ hu.2
  · rintro ⟨t, ⟨ht, hz⟩, rfl⟩
    apply mem_iInter.mpr
    intro j
    apply mem_iInter.mpr
    intro hj
    exact ⟨t, ⟨ht, hz j hj⟩, rfl⟩

/-- The reference fourfold intersection is also exactly one point. -/
theorem reference_quadruple_singleton : (⋂ i : Fin 4, rightCell i) = {0} := by
  classical
  have he : (⋂ i : Fin 4, rightCell i) =
      L '' (cube ∩ {t | ∀ j : Fin 4, t j = 0}) := by
    simpa using reference_multiple_contact Finset.univ Finset.univ_nonempty
  rw [he]
  ext x
  constructor
  · rintro ⟨t, ⟨_, ht⟩, htx⟩
    have ht0 : t = 0 := funext ht
    change x = 0
    simpa only [ht0, L.map_zero] using htx.symm
  · intro hx
    have hx0 : x = 0 := hx
    subst x
    refine ⟨0, ⟨?_, fun _ => rfl⟩, L.map_zero⟩
    exact ⟨le_rfl, by intro j; norm_num⟩

end RauzyN4.R148FirstReturnHigherContacts
end
end OriginR148FirstReturnHigherContacts
/- END R148FirstReturnHigherContacts -/


/- BEGIN R148FirstReturnPairRootPatches -/
section OriginR148FirstReturnPairRootPatches
/-!
Whole first-return pair carriers reduced to explicit finite root patches.
All finite recurrence choices are checked on the original tables. Three
adjacent-colour contacts are already given actual closed-disk maps here.
The other contacts are reduced to unions of two or three specified affine
root disks; the final boundary-arc gluing is not silently assumed.
-/

noncomputable section
open Set Topology

namespace RauzyN4.R148FirstReturnPairRootPatches
open Coloured Coloured.Common
open R148AffineRootMemberBoundary R148OriginalRootCellDisks

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 5000000
set_option maxRecDepth 20000

def pairLeft : Fin 6 → Colour := ![0,0,0,1,1,2]
def pairRight : Fin 6 → Colour := ![1,2,3,2,3,3]
def pairParent : Fin 6 → OccurrenceData.ParentId := ![0,1,2,16,17,28]
def pairCarrier (k : Fin 6) : Set R4 := tile (pairLeft k) ∩ tile (pairRight k)

theorem pair_parent_config (k : Fin 6) :
    Data.config (OccurrenceData.parentId (pairParent k)) =
      [(pairLeft k, (0 : Z4)), (pairRight k, 0)] := by
  fin_cases k <;> decide

theorem pairCarrier_eq_parent (k : Fin 6) : pairCarrier k = Parents.K (pairParent k) := by
  ext x
  change (x ∈ tile (pairLeft k) ∧ x ∈ tile (pairRight k)) ↔
    x ∈ stablePlane ∧ ∀ p ∈ Data.config (OccurrenceData.parentId (pairParent k)),
      x - proj p.2 ∈ tile p.1
  rw [pair_parent_config]
  constructor
  · rintro ⟨hl, hr⟩
    refine ⟨originalTile_subset_plane (tile_subset _ hl), ?_⟩
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · simpa only [proj_zero, sub_zero] using hl
    · simpa only [proj_zero, sub_zero] using hr
  · intro hx
    exact ⟨by simpa only [proj_zero, sub_zero] using hx.2 (pairLeft k, 0) (by simp),
      by simpa only [proj_zero, sub_zero] using hx.2 (pairRight k, 0) (by simp)⟩

private theorem branch_zero : branchAffine (0 : Z4) = H := by
  funext x
  simp only [branchAffine, proj_zero, zero_add]

private theorem parent_single (p t : OccurrenceData.ParentId) (l : Z4)
    (ht : ∀ j : Fin 5, ParentData.childParent p j = t)
    (hl : ∀ j : Fin 5, Parents.label p j = l) :
    Parents.K p = branchAffine l '' Parents.K t := by
  have hh := Parents.singleChild_image p t ht (fun j => (hl j).trans (hl 0).symm)
  rwa [hl 0] at hh

/-- Finite data used below has no geometric premise. -/
def singleSource : Fin 10 → OccurrenceData.ParentId := ![0,16,28,4,18,17,9,21,29,19]
def singleTarget : Fin 10 → OccurrenceData.ParentId := ![3,0,16,8,6,1,15,13,19,10]
def singleLabel : Fin 10 → Z4 := ![0,shift0,shift0,0,shift0,shift0,0,shift0,shift0,shift0]

theorem single_child_image (k : Fin 10) :
    Parents.K (singleSource k) =
      branchAffine (singleLabel k) '' Parents.K (singleTarget k) := by
  apply parent_single
  · fin_cases k <;> decide
  · fin_cases k <;> decide

def childChoices (p : OccurrenceData.ParentId) : Finset (Z4 × OccurrenceData.ParentId) :=
  Finset.univ.image (fun j : Fin 5 => (Parents.label p j, ParentData.childParent p j))

theorem parent_choice_cover (p : OccurrenceData.ParentId) :
    Parents.K p = ⋃ q ∈ childChoices p, branchAffine q.1 '' Parents.K q.2 := by
  rw [Parents.K_equation]
  apply Subset.antisymm
  · intro x hx
    obtain ⟨j, hj⟩ := mem_iUnion.mp hx
    refine mem_iUnion₂.mpr ⟨(Parents.label p j, ParentData.childParent p j), ?_, hj⟩
    exact Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩
  · intro x hx
    obtain ⟨q, hq, hxq⟩ := mem_iUnion₂.mp hx
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hq
    exact mem_iUnion.mpr ⟨j, hxq⟩

theorem parent1_two_children :
    Parents.K 1 = H '' Parents.K 4 ∪ H '' Parents.K 18 := by
  rw [parent_choice_cover]
  have hc : childChoices 1 = {(0,4),(0,18)} := by decide
  rw [hc]
  simp [branch_zero]

theorem parent2_two_children :
    Parents.K 2 = H '' Parents.K 5 ∪ H '' Parents.K 29 := by
  rw [parent_choice_cover]
  have hc : childChoices 2 = {(0,5),(0,29)} := by decide
  rw [hc]
  simp [branch_zero]

theorem parent5_two_children :
    Parents.K 5 = H '' Parents.K 9 ∪ H '' Parents.K 21 := by
  rw [parent_choice_cover]
  have hc : childChoices 5 = {(0,9),(0,21)} := by decide
  rw [hc]
  simp [branch_zero]

theorem parent6_root7 : Parents.K 6 = H '' rootContact 7 := by
  have h := Parents.directCore_image 0
  change Parents.K 6 = H '' coreSet 1 at h
  rwa [show coreSet 1 = rootContact 7 from Noncut.baseCore_eq_root 1] at h

theorem parent8_root8 : Parents.K 8 = H '' rootContact 8 := by
  have h := Parents.zeroColourPair_as_coreImage 8 3 (by decide)
  rwa [show coreSet 3 = rootContact 8 from Noncut.baseCore_eq_root 2] at h

theorem parent10_root9 : Parents.K 10 = H '' rootContact 9 := by
  have h := Parents.directCore_image 1
  change Parents.K 10 = H '' coreSet 4 at h
  rwa [show coreSet 4 = rootContact 9 from Noncut.baseCore_eq_root 3] at h

theorem parent13_root10 : Parents.K 13 = H '' rootContact 10 := by
  have h := Parents.directCore_image 2
  change Parents.K 13 = H '' coreSet 7 at h
  rwa [show coreSet 7 = rootContact 10 from Noncut.baseCore_eq_root 4] at h

theorem parent15_root11 : Parents.K 15 = H '' rootContact 11 := by
  have h := Parents.directCore_image 3
  change Parents.K 15 = H '' coreSet 9 at h
  rwa [show coreSet 9 = rootContact 11 from Noncut.baseCore_eq_root 5] at h

def adjacentSlot : Fin 3 → Fin 6 := ![0,3,5]
def adjacentWord : Fin 3 → List Z4 := ![[0,0],[shift0,0,0],[shift0,shift0,0,0]]

/-- Three full first-return contacts are literal affine root-six images. -/
theorem adjacent_pair_root_image (k : Fin 3) :
    pairCarrier (adjacentSlot k) = R148AffineRootMemberBoundary.affineWord (adjacentWord k) '' rootContact 6 := by
  have h0 : Parents.K 0 = H '' (H '' rootContact 6) := by
    have h := single_child_image 0
    change Parents.K 0 = branchAffine 0 '' Parents.K 3 at h
    rw [branch_zero, R148ActualMacroPredecessorNormalization.K3_eq_whole_root6_image] at h
    exact h
  have h16 : Parents.K 16 = branchAffine shift0 '' Parents.K 0 := single_child_image 1
  have h28 : Parents.K 28 = branchAffine shift0 '' Parents.K 16 := single_child_image 2
  fin_cases k
  · rw [pairCarrier_eq_parent]
    change Parents.K 0 = R148AffineRootMemberBoundary.affineWord [0,0] '' rootContact 6
    rw [h0]
    simp only [R148AffineRootMemberBoundary.affineWord, branch_zero, image_image, Function.id_comp]
  · rw [pairCarrier_eq_parent]
    change Parents.K 16 = R148AffineRootMemberBoundary.affineWord [shift0,0,0] '' rootContact 6
    rw [h16, h0]
    simp only [R148AffineRootMemberBoundary.affineWord, branch_zero, image_image, Function.id_comp]
  · rw [pairCarrier_eq_parent]
    change Parents.K 28 = R148AffineRootMemberBoundary.affineWord [shift0,shift0,0,0] '' rootContact 6
    rw [h28, h16, h0]
    simp only [R148AffineRootMemberBoundary.affineWord, branch_zero, image_image, Function.id_comp]

/-- Actual closed-disk parameters for 01,12,23; no new disk input. -/
def adjacentPairDiskHomeomorph (k : Fin 3) :
    ↥(Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) ≃ₜ
      ↥(pairCarrier (adjacentSlot k)) :=
  (rootClosedDiskHomeomorph 6).trans
    ((compactImageHomeomorph (rootContact_isCompact 6)
      (R148AffineRootMemberBoundary.affineWord (adjacentWord k)) (R148AffineRootMemberBoundary.affineWord_continuous _)
      ((R148AffineRootMemberBoundary.affineWord_injOn _).mono (rootContact_subset_plane 6))).trans
      (Homeomorph.setCongr (adjacent_pair_root_image k).symm))

/-- The complete 02 contact has exactly these two complete original disk pieces. -/
theorem parent1_two_root_images :
    Parents.K 1 =
      R148AffineRootMemberBoundary.affineWord [0,0,0] '' rootContact 8 ∪
      R148AffineRootMemberBoundary.affineWord [0,shift0,0] '' rootContact 7 := by
  have h4 : Parents.K 4 = H '' Parents.K 8 := by
    have h := single_child_image 3
    change Parents.K 4 = branchAffine 0 '' Parents.K 8 at h
    rwa [branch_zero] at h
  have h18 : Parents.K 18 = branchAffine shift0 '' Parents.K 6 := single_child_image 4
  rw [parent1_two_children, h4, h18, parent8_root8, parent6_root7]
  simp only [R148AffineRootMemberBoundary.affineWord, branch_zero, image_image, Function.id_comp]

/-- The complete 03 contact has exactly these three complete original disk pieces. -/
theorem parent2_three_root_images :
    Parents.K 2 =
      R148AffineRootMemberBoundary.affineWord [0,0,0,0] '' rootContact 11 ∪
      (R148AffineRootMemberBoundary.affineWord [0,0,shift0,0] '' rootContact 10 ∪
        R148AffineRootMemberBoundary.affineWord [0,shift0,shift0,0] '' rootContact 9) := by
  have h9 : Parents.K 9 = H '' Parents.K 15 := by
    have h := single_child_image 6
    change Parents.K 9 = branchAffine 0 '' Parents.K 15 at h
    rwa [branch_zero] at h
  have h21 : Parents.K 21 = branchAffine shift0 '' Parents.K 13 := single_child_image 7
  have h29 : Parents.K 29 = branchAffine shift0 '' Parents.K 19 := single_child_image 8
  have h19 : Parents.K 19 = branchAffine shift0 '' Parents.K 10 := single_child_image 9
  rw [parent2_two_children, parent5_two_children, h9, h21, h29, h19,
    parent15_root11, parent13_root10, parent10_root9]
  simp only [image_union, R148AffineRootMemberBoundary.affineWord, branch_zero, image_image, Function.id_comp, union_assoc]

/-- The last non-adjacent colour contact is an affine copy of the complete 02 contact. -/
theorem parent17_image_parent1 : Parents.K 17 = branchAffine shift0 '' Parents.K 1 :=
  single_child_image 5

def shift (q : Z4) (A : Set R4) : Set R4 := vectorTranslate (proj q) '' A

theorem shift_union (q : Z4) (A B : Set R4) :
    shift q (A ∪ B) = shift q A ∪ shift q B := image_union _ _ _

theorem shift_shift (p q : Z4) (A : Set R4) :
    shift p (shift q A) = shift (p + q) A := by
  unfold shift
  rw [image_image]
  congr 1
  funext x
  change proj p + (proj q + x) = proj (p + q) + x
  rw [proj_add, add_assoc]

theorem opposite_root_shift (p n : Fin 12) (hn : rootAt n = -rootAt p) :
    shift (rootAt p) (rootContact n) = rootContact p := by
  have hpA : IsA3 (rootAt p) :=
    (eighteen_a3_ne_zero (twelveRoots_subset_eighteen (rootAt_mem p))).1
  have hnA : IsA3 (rootAt n) :=
    (eighteen_a3_ne_zero (twelveRoots_subset_eighteen (rootAt_mem n))).1
  change vectorTranslate (proj (rootAt p)) ''
    (originalTile ∩ translatedTile (rootAt n)) = originalTile ∩ translatedTile (rootAt p)
  rw [← shiftedSet_of_A3 hnA, ← shiftedSet_of_A3 hpA, hn]
  exact pair_negative_image _

/-- The two normalized disk pieces lie on ONE original boundary translate. -/
theorem two_root_patch_shift :
    shift (rootAt 8) (rootContact 3 ∪ rootContact 4) =
      rootContact 8 ∪ shift (rootAt 6) (rootContact 7) := by
  rw [shift_union, opposite_root_shift 8 3 (by decide)]
  congr 1
  have ha : rootAt 6 + rootAt 7 = rootAt 8 := by decide
  calc
    shift (rootAt 8) (rootContact 4) =
        shift (rootAt 6) (shift (rootAt 7) (rootContact 4)) := by rw [shift_shift, ha]
    _ = shift (rootAt 6) (rootContact 7) := by
      rw [opposite_root_shift 7 4 (by decide)]

/-- The three normalized disk pieces lie on ONE original boundary translate. -/
theorem three_root_patch_shift :
    shift (rootAt 11) (rootContact 0 ∪ (rootContact 1 ∪ rootContact 2)) =
      rootContact 11 ∪ (shift (rootAt 6) (rootContact 10) ∪
        shift (rootAt 8) (rootContact 9)) := by
  rw [shift_union, shift_union, opposite_root_shift 11 0 (by decide)]
  have h1 : shift (rootAt 11) (rootContact 1) = shift (rootAt 6) (rootContact 10) := by
    have ha : rootAt 6 + rootAt 10 = rootAt 11 := by decide
    calc
      shift (rootAt 11) (rootContact 1) =
          shift (rootAt 6) (shift (rootAt 10) (rootContact 1)) := by rw [shift_shift, ha]
      _ = shift (rootAt 6) (rootContact 10) := by rw [opposite_root_shift 10 1 (by decide)]
  have h2 : shift (rootAt 11) (rootContact 2) = shift (rootAt 8) (rootContact 9) := by
    have ha : rootAt 8 + rootAt 9 = rootAt 11 := by decide
    calc
      shift (rootAt 11) (rootContact 2) =
          shift (rootAt 8) (shift (rootAt 9) (rootContact 2)) := by rw [shift_shift, ha]
      _ = shift (rootAt 8) (rootContact 9) := by rw [opposite_root_shift 9 2 (by decide)]
  rw [h1, h2]

private theorem H_twice_root6 : H (H (proj (rootAt 6))) = proj shift0 := by
  rw [← proj_integerM, ← proj_integerM]
  apply congrArg proj
  decide

private theorem H_thrice_root8 :
    H (H (H (proj (rootAt 8)))) = proj shift0 + H (proj shift0) := by
  rw [← proj_integerM, ← proj_integerM, ← proj_integerM, ← proj_integerM, ← proj_add]
  apply congrArg proj
  decide

theorem word000_shift6 (A : Set R4) :
    R148AffineRootMemberBoundary.affineWord [0,0,0] '' shift (rootAt 6) A = R148AffineRootMemberBoundary.affineWord [0,shift0,0] '' A := by
  unfold shift
  rw [image_image]
  congr 1
  funext x
  have hh := congrArg H H_twice_root6
  change R148AffineRootMemberBoundary.affineWord [0,0,0] (proj (rootAt 6) + x) = R148AffineRootMemberBoundary.affineWord [0,shift0,0] x
  simp only [R148AffineRootMemberBoundary.affineWord, branchAffine, proj_zero, zero_add, H_add]
  rw [hh]

theorem word0000_shift6 (A : Set R4) :
    R148AffineRootMemberBoundary.affineWord [0,0,0,0] '' shift (rootAt 6) A = R148AffineRootMemberBoundary.affineWord [0,0,shift0,0] '' A := by
  unfold shift
  rw [image_image]
  congr 1
  funext x
  have hh := congrArg (fun y => H (H y)) H_twice_root6
  change R148AffineRootMemberBoundary.affineWord [0,0,0,0] (proj (rootAt 6) + x) = R148AffineRootMemberBoundary.affineWord [0,0,shift0,0] x
  simp only [R148AffineRootMemberBoundary.affineWord, branchAffine, proj_zero, zero_add, H_add]
  rw [hh]

theorem word0000_shift8 (A : Set R4) :
    R148AffineRootMemberBoundary.affineWord [0,0,0,0] '' shift (rootAt 8) A = R148AffineRootMemberBoundary.affineWord [0,shift0,shift0,0] '' A := by
  unfold shift
  rw [image_image]
  congr 1
  funext x
  have hh := congrArg H H_thrice_root8
  rw [H_add] at hh
  change R148AffineRootMemberBoundary.affineWord [0,0,0,0] (proj (rootAt 8) + x) = R148AffineRootMemberBoundary.affineWord [0,shift0,shift0,0] x
  simp only [R148AffineRootMemberBoundary.affineWord, branchAffine, proj_zero, zero_add, H_add]
  rw [hh]
  abel

/-- The entire 02 carrier is an affine image of two specified ORIGINAL boundary faces. -/
theorem parent1_same_boundary_patch :
    Parents.K 1 = R148AffineRootMemberBoundary.affineWord [0,0,0] ''
      shift (rootAt 8) (rootContact 3 ∪ rootContact 4) := by
  rw [two_root_patch_shift, image_union, word000_shift6]
  exact parent1_two_root_images

/-- The entire 03 carrier is an affine image of three specified ORIGINAL boundary faces. -/
theorem parent2_same_boundary_patch :
    Parents.K 2 = R148AffineRootMemberBoundary.affineWord [0,0,0,0] ''
      shift (rootAt 11) (rootContact 0 ∪ (rootContact 1 ∪ rootContact 2)) := by
  rw [three_root_patch_shift, image_union, image_union, word0000_shift6, word0000_shift8]
  exact parent2_three_root_images

end RauzyN4.R148FirstReturnPairRootPatches
end
end OriginR148FirstReturnPairRootPatches
/- END R148FirstReturnPairRootPatches -/


/- BEGIN R148DualFacetIncidenceObstruction -/
section OriginR148DualFacetIncidenceObstruction
/-!
A concrete obstruction to using the unmodified unit-cubical dual patches
as address-preserving right covers. This does not contradict the original
three-ball target or the four first-return reference split.

The two first-stage cubical facets below have a whole common edge, while
the corresponding complete original coloured carriers are disjoint.
Moreover, their prescribed next dual patches are disjoint. Consequently
no function, hence no PL homeomorphism, can realize this substitution while
sending both entire old facets into their prescribed new patches.
-/

noncomputable section
open Set Topology

namespace RauzyN4.R148DualFacetIncidenceObstruction
open Coloured

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 3000000

def jump : Z4 := ![0,0,0,1]
def nextJump : Z4 := ![0,0,1,-1]

/-- Literal unit cubical facets in four-dimensional lattice coordinates. -/
def facet (q : Z4) (i : Fin 4) : Set R4 :=
  {x | (∀ j : Fin 4, (q j : ℝ) ≤ x j ∧ x j ≤ (q j : ℝ) + 1) ∧ x i = (q i : ℝ)}

def projectedFacet (q : Z4) (i : Fin 4) : Set R4 := P '' facet q i

theorem shared_reference_point :
    proj jump ∈ projectedFacet 0 1 ∩ projectedFacet jump 0 := by
  constructor
  · refine ⟨latticeVec jump, ?_, rfl⟩
    constructor
    · intro j
      fin_cases j <;> norm_num [latticeVec, jump]
    · norm_num [latticeVec, jump]
  · refine ⟨latticeVec jump, ?_, rfl⟩
    constructor
    · intro j
      constructor
      · exact le_rfl
      · dsimp only [latticeVec]
        linarith
    · rfl

/-- The actual carry kernel rejects this complete infinite-tail overlap. -/
theorem actual_carriers_disjoint :
    tile 1 ∩ {x : R4 | x - proj jump ∈ tile 0} = ∅ := by
  have hz : Kernel.carryVector 19 = jump := by decide
  have hr : 0 < Kernel.rank (1,19,0) := by decide
  have h := Kernel.pair_empty_of_rank_pos (1,19,0) hr
  simpa only [Kernel.state, hz, Coloured.pairSet, Set.inter_def, Set.mem_setOf_eq] using h

/-- The first naive dual-facet cover already has an extra incidence. -/
theorem actual_reference_incidence_mismatch :
    ¬ ((tile 1 ∩ {x : R4 | x - proj jump ∈ tile 0}).Nonempty ↔
      (projectedFacet 0 1 ∩ projectedFacet jump 0).Nonempty) := by
  intro h
  have hn := h.mpr ⟨proj jump, shared_reference_point⟩
  rw [actual_carriers_disjoint] at hn
  exact not_nonempty_empty hn

private theorem separated_projection
    {u v : R4} (hu0 : u 0 = 0) (hv0 : 0 ≤ v 0)
    (hu3 : 1 ≤ u 3) (hv3 : v 3 ≤ 0) : P u ≠ P v := by
  intro he
  have h0 := congrArg (fun x : R4 => x 0) he
  have h3 := congrArg (fun x : R4 => x 3) he
  change u 0 - total u * b = v 0 - total v * b at h0
  change u 3 - total u * b^4 = v 3 - total v * b^4 at h3
  have ht : total u ≤ total v := by
    apply le_of_not_gt
    intro hh
    have hm := mul_lt_mul_of_pos_right hh b_pos
    rw [hu0] at h0
    linarith
  have hm := mul_le_mul_of_nonneg_right ht (pow_nonneg b_pos.le 4)
  linarith

/-- The prescribed next dual patches are physically disjoint AFTER projection. -/
theorem successor_patches_disjoint :
    Disjoint (projectedFacet jump 0) (⋃ i : Fin 4, projectedFacet nextJump i) := by
  apply disjoint_left.mpr
  intro x hx hy
  obtain ⟨u, hu, hux⟩ := hx
  obtain ⟨i, v, hv, hvx⟩ := mem_iUnion.mp hy
  have hu0 : u 0 = 0 := by simpa [jump] using hu.2
  have hu3 : 1 ≤ u 3 := by simpa [jump] using (hu.1 3).1
  have hv0 : 0 ≤ v 0 := by simpa [nextJump] using (hv.1 0).1
  have hv3 : v 3 ≤ 0 := by simpa [nextJump] using (hv.1 3).2
  exact separated_projection hu0 hv0 hu3 hv3 (hux.trans hvx.symm)

/-- These are the exact original seven-edge child labels, not invented successors. -/
theorem first_facet_children :
    ∀ e : Fin 7, edgeSource e = 1 →
      edgeTarget e = 0 ∧ carryNext 0 (edgeDigit e) false = jump := by decide

theorem second_facet_children :
    (∀ e : Fin 7, edgeSource e = 0 → carryNext jump (edgeDigit e) false = nextJump) ∧
    (∀ i : Fin 4, ∃ e : Fin 7, edgeSource e = 0 ∧ edgeTarget e = i) := by decide

/-- Even a noninjective function cannot preserve the two whole source addresses. -/
theorem no_address_preserving_dual_map :
    ¬ ∃ f : R4 → R4,
      MapsTo f (projectedFacet 0 1) (projectedFacet jump 0) ∧
      MapsTo f (projectedFacet jump 0) (⋃ i : Fin 4, projectedFacet nextJump i) := by
  rintro ⟨f, hA, hB⟩
  exact disjoint_left.mp successor_patches_disjoint
    (hA shared_reference_point.1) (hB shared_reference_point.2)

end RauzyN4.R148DualFacetIncidenceObstruction
end
end OriginR148DualFacetIncidenceObstruction
/- END R148DualFacetIncidenceObstruction -/


/- BEGIN R148SteppedSurfaceProjection -/
section OriginR148SteppedSurfaceProjection
/-!
The actual seven-edge dual rule stays on one embedded stepped surface.

This file pays projection injectivity for every generated finite macro
carrier. It does not assert a macro substitution homeomorphism or a mesh
estimate. The finite regular-frame certificates are separate data.
-/

noncomputable section

open Set

namespace RauzyN4.R148SteppedSurfaceProjection

open RauzyN4.Coloured

set_option maxHeartbeats 4000000

def weight : Fin 4 → ℝ := ![1, b + b ^ 2 + b ^ 3, b + b ^ 2, b]

def height (z : Z4) : ℝ := expansion (latticeVec z)

def ValidFacet (z : Z4) (i : Fin 4) : Prop :=
  0 ≤ height z ∧ height z < weight i

def facet (z : Z4) (i : Fin 4) : Set R4 :=
  {x | (∀ k, (z k : ℝ) ≤ x k ∧ x k ≤ (z k : ℝ) + 1) ∧ x i = (z i : ℝ)}

def surface : Set R4 :=
  {x | ∃ z i, ValidFacet z i ∧ x ∈ facet z i}

theorem weight_pos (i : Fin 4) : 0 < weight i := by
  have hb : 0 < b := b_pos
  fin_cases i <;> norm_num [weight] <;> positivity

theorem height_eq_sum (z : Z4) :
    height z = ∑ i : Fin 4, weight i * (z i : ℝ) := by
  simp [height, expansion, latticeVec, weight, Fin.sum_univ_succ]
  <;> ring

theorem height_zero : height 0 = 0 := by
  simp [height, expansion, latticeVec]

theorem valid_zero (i : Fin 4) : ValidFacet 0 i := by
  exact ⟨by rw [height_zero],
    by rw [height_zero]; exact weight_pos i⟩

private theorem height_gap {z w : Z4} (j : Fin 4)
    (hzw : ∀ k, z k ≤ w k) (hj : z j + 1 ≤ w j) :
    height z + weight j ≤ height w := by
  have hnonneg (k : Fin 4) :
      0 ≤ weight k * ((w k : ℝ) - (z k : ℝ)) := by
    apply mul_nonneg (weight_pos k).le
    have hk : (z k : ℝ) ≤ (w k : ℝ) := by exact_mod_cast hzw k
    linarith
  have hjcast : (z j : ℝ) + 1 ≤ (w j : ℝ) := by exact_mod_cast hj
  have hterm : weight j ≤ weight j * ((w j : ℝ) - (z j : ℝ)) := by
    nlinarith [weight_pos j]
  have hsum : weight j * ((w j : ℝ) - (z j : ℝ)) ≤
      ∑ k : Fin 4, weight k * ((w k : ℝ) - (z k : ℝ)) := by
    exact Finset.single_le_sum (fun k _ => hnonneg k) (Finset.mem_univ j)
  have heq : (∑ k : Fin 4, weight k * ((w k : ℝ) - (z k : ℝ))) =
      height w - height z := by
    rw [height_eq_sum, height_eq_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro k hk
    ring
  linarith

theorem facet_not_strictly_below {z w : Z4} {i j : Fin 4}
    (hz : ValidFacet z i) (hw : ValidFacet w j)
    {x y : R4} (hx : x ∈ facet z i) (hy : y ∈ facet w j) :
    ¬ ∀ k, x k < y k := by
  intro hxy
  have hzw (k : Fin 4) : z k ≤ w k := by
    have hk : (z k : ℝ) < (w k : ℝ) + 1 :=
      (hx.1 k).1.trans_lt ((hxy k).trans_le (hy.1 k).2)
    have hkz : z k < w k + 1 := by exact_mod_cast hk
    omega
  have hj : z j + 1 ≤ w j := by
    have hjr : (z j : ℝ) < (w j : ℝ) := by
      rw [← hy.2]
      exact (hx.1 j).1.trans_lt (hxy j)
    have hjz : z j < w j := by exact_mod_cast hjr
    omega
  have hgap := height_gap j hzw hj
  have hnonneg := hz.1
  have hupper := hw.2
  linarith

theorem surface_not_strictly_below {x y : R4}
    (hx : x ∈ surface) (hy : y ∈ surface) :
    ¬ ∀ k, x k < y k := by
  obtain ⟨z, i, hz, hx⟩ := hx
  obtain ⟨w, j, hw, hy⟩ := hy
  exact facet_not_strictly_below hz hw hx hy

private theorem perron_pos_coordinate (i : Fin 4) : 0 < perron i := by
  have hb : 0 < b := b_pos
  fin_cases i <;> norm_num [perron] <;> positivity

/-- The literal original projection creates no accidental intersection
on this entire stepped surface. -/
theorem projection_injOn_surface : Set.InjOn P surface := by
  intro x hx y hy he
  have hcoord (k : Fin 4) :
      x k - y k = (total x - total y) * perron k := by
    have hk := congrFun he k
    simp only [P, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hk
    nlinarith
  rcases lt_trichotomy (total x) (total y) with hlt | heq | hgt
  · exfalso
    apply surface_not_strictly_below hx hy
    intro k
    have hk := hcoord k
    nlinarith [perron_pos_coordinate k]
  · funext k
    have hk := hcoord k
    rw [heq, sub_self, zero_mul] at hk
    linarith
  · exfalso
    apply surface_not_strictly_below hy hx
    intro k
    have hk := hcoord k
    nlinarith [perron_pos_coordinate k]

def step (z : Z4) (e : Fin 7) : Z4 :=
  carryNext z (edgeDigit e) false

theorem height_step (z : Z4) (e : Fin 7) :
    height (step z e) = b * (height z + if edgeDigit e then 1 else 0) := by
  unfold height step
  rw [carryNext_expansion]
  simp

theorem edge_weight_upper (e : Fin 7) :
    b * (weight (edgeSource e) + if edgeDigit e then 1 else 0) ≤
      weight (edgeTarget e) := by
  fin_cases e <;>
    norm_num [weight, edgeSource, edgeTarget, edgeDigit,
      Matrix.cons_val_two, Matrix.cons_val_three] <;>
    nlinarith [b_quartic, b_pos, b_lt_one, sq_nonneg b, pow_pos b_pos 3]

/-- Every actual outgoing edge preserves the same strict PF strip. -/
theorem step_valid (z : Z4) (e : Fin 7)
    (hz : ValidFacet z (edgeSource e)) :
    ValidFacet (step z e) (edgeTarget e) := by
  change 0 ≤ height (step z e) ∧ height (step z e) < weight (edgeTarget e)
  rw [height_step]
  have hd : (0 : ℝ) ≤ if edgeDigit e then 1 else 0 := by split <;> norm_num
  constructor
  · exact mul_nonneg b_pos.le (add_nonneg hz.1 hd)
  · calc
      b * (height z + if edgeDigit e then 1 else 0) <
          b * (weight (edgeSource e) + if edgeDigit e then 1 else 0) :=
        mul_lt_mul_of_pos_left (by linarith [hz.2]) b_pos
      _ ≤ weight (edgeTarget e) := edge_weight_upper e

/-- Literal finite iteration of the original seven dual edges. -/
inductive Descendant (s : Z4 × Fin 4) : ℕ → (Z4 × Fin 4) → Prop
  | start : Descendant s 0 s
  | next {n : ℕ} {t : Z4 × Fin 4} (h : Descendant s n t)
      (e : Fin 7) (hsource : edgeSource e = t.2) :
      Descendant s (n + 1) (step t.1 e, edgeTarget e)

theorem descendant_valid {s t : Z4 × Fin 4} {n : ℕ}
    (hs : ValidFacet s.1 s.2) (h : Descendant s n t) : ValidFacet t.1 t.2 := by
  induction h with
  | start => exact hs
  | next h e he ih =>
      apply step_valid
      simpa only [he] using ih

def generatedCarrier (n : ℕ) (i : Fin 4) : Set R4 :=
  {x | ∃ z j, Descendant (0, i) n (z, j) ∧ x ∈ facet z j}

theorem generatedCarrier_subset_surface (n : ℕ) (i : Fin 4) :
    generatedCarrier n i ⊆ surface := by
  rintro x ⟨z, j, h, hx⟩
  exact ⟨z, j, descendant_valid (valid_zero i) h, hx⟩

/-- Actual all-stage PL macro carriers have an injective projection;
there is no separate general-position or embedding hypothesis. -/
theorem projection_injOn_generatedCarrier (n : ℕ) (i : Fin 4) :
    Set.InjOn P (generatedCarrier n i) :=
  projection_injOn_surface.mono (generatedCarrier_subset_surface n i)

theorem projection_inter_of_subsets {A B : Set R4}
    (hA : A ⊆ surface) (hB : B ⊆ surface) :
    (P '' A) ∩ (P '' B) = P '' (A ∩ B) := by
  ext x
  constructor
  · rintro ⟨⟨a, ha, rfl⟩, b, hb, hba⟩
    have hba' : b = a := projection_injOn_surface (hB hb) (hA ha) hba
    refine ⟨a, ⟨ha, ?_⟩, rfl⟩
    simpa only [hba'] using hb
  · rintro ⟨a, ⟨ha, hb⟩, rfl⟩
    exact ⟨⟨a, ha, rfl⟩, ⟨a, hb, rfl⟩⟩

theorem generated_projection_inter (n m : ℕ) (i j : Fin 4) :
    (P '' generatedCarrier n i) ∩ (P '' generatedCarrier m j) =
      P '' (generatedCarrier n i ∩ generatedCarrier m j) :=
  projection_inter_of_subsets (generatedCarrier_subset_surface n i)
    (generatedCarrier_subset_surface m j)

end RauzyN4.R148SteppedSurfaceProjection
end
end OriginR148SteppedSurfaceProjection
/- END R148SteppedSurfaceProjection -/


/- BEGIN BingFiniteDiskCircleElimination -/
section OriginBingFiniteDiskCircleElimination
/-!
Finite intersection-circle elimination against a fixed proper PL disk.

The inputs below are the two actual proper embedded disks and their finite
normal intersection-circle family.  No replacement disk, clean cap, next
state, disjoint output, or decrease certificate is an input.  The fixed
disk pays every innermost-circle filling by the planar Jordan theorem.
The paid geometric replacement builds its own clean parallel cap; actual
circle cardinality then terminates the finite iteration.

This is a generic geometric producer, not yet an original-object cap batch.
In particular it does not construct a common proper ambient manifold from
arbitrary disks attached to a retained surface, or perform the initial
relative general-position perturbation.  Those interfaces remain explicit.
This candidate has not been compiled by its author; root is the sole
compiler and Mac writer.
-/

noncomputable section
open Set Topology Classical Filter
open scoped Manifold
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear

namespace RauzyN4.BingFiniteDiskCircleElimination

open AnnularDoubleModel SeamPatchOpenRegion CopySetTopology

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6500000

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]

private theorem circle_filling_in_fixed_disk
    (F : Geometry.SimplicialComplex ℝ E) [Finite F.faces]
    (hF : IsPLBall 2 F.space) {J : Set E}
    (hJ : IsPLSphere 1 J) (hJF : J ⊆ F.space)
    (hJbd : Disjoint J (boundaryComplex 2 F).space) :
    ∃ (R : Set E) (r : (Fin 3 → ℝ) → E),
      IsPLHomeomorphOn r (stdSimplex ℝ (Fin 3)) R ∧ R ⊆ F.space ∧
      r '' stdSimplexBoundary 2 = J ∧ Disjoint R (boundaryComplex 2 F).space := by
  classical
  obtain ⟨b, hb⟩ := hF
  have hboundary : b '' stdSimplexBoundary 2 = (boundaryComplex 2 F).space :=
    hb.image_stdSimplexBoundary_eq_boundaryComplex F rfl
  have hJb : Disjoint J (b '' stdSimplexBoundary 2) := by
    rwa [hboundary]
  obtain ⟨A, R, r, -, hr, hcover, hmeet, hrim, hbdA⟩ :=
    BingPlanarInnerDisk.exists_disk_complement_of_circle hb hJ hJF hJb
  refine ⟨R, r, hr, subset_union_right.trans hcover.subset, hrim,
    disjoint_left.mpr ?_⟩
  intro x hxR hxBd
  have hxJ : x ∈ J := hmeet.subset ⟨hbdA (hboundary.symm.subset hxBd), hxR⟩
  exact disjoint_left.mp hJbd hxJ hxBd

/-- The clean patch is constructed internally from the finite actual
circle family, with no returning-arc or externally supplied seed disk. -/
theorem exists_clean_patch_of_circle_family
    (F : Geometry.SimplicialComplex ℝ E) [Finite F.faces]
    (hF : IsPLBall 2 F.space) {Q : Set E} {C : Set (Set E)}
    (hC : C.Finite) (hne : C.Nonempty)
    (hcircle : ∀ J ∈ C, IsPLSphere 1 J)
    (hdis : C.PairwiseDisjoint id)
    (hinterior : ∀ J ∈ C, Disjoint J (boundaryComplex 2 F).space)
    (hintersection : Q ∩ F.space = ⋃₀ C) :
    Nonempty (SeamCleanDiskPatch.Data F Q C) := by
  classical
  have hCF : ∀ J ∈ C, J ⊆ F.space := by
    intro J hJC x hx
    exact (hintersection.symm.subset (mem_sUnion.mpr ⟨J, hJC, hx⟩)).2
  have hseed : ∃ J ∈ C, ∃ (R : Set E) (r : (Fin 3 → ℝ) → E),
      IsPLHomeomorphOn r (stdSimplex ℝ (Fin 3)) R ∧ R ⊆ F.space ∧
      r '' stdSimplexBoundary 2 = J ∧ Disjoint R (boundaryComplex 2 F).space := by
    obtain ⟨J, hJC⟩ := hne
    obtain ⟨R, r, hr, hRF, hrim, hRbd⟩ :=
      circle_filling_in_fixed_disk F hF (hcircle J hJC) (hCF J hJC) (hinterior J hJC)
    exact ⟨J, hJC, R, r, hr, hRF, hrim, hRbd⟩
  obtain ⟨J, hJC, R, r, hr, hRint, hRrim, hRcircles⟩ :=
    SurfaceInnermostCircleDisk.exists_actual_innermost_disk F
      hF.isCombinatorialManifoldWithBoundary hC hcircle hCF hdis hseed
  have hRQ : R ∩ Q = J := by
    apply Subset.antisymm
    · rintro x ⟨hxR, hxQ⟩
      exact hRcircles.subset ⟨hintersection.subset ⟨hxQ, (hRint hxR).1⟩, hxR⟩
    · intro x hxJ
      have hx := hRcircles.symm.subset hxJ
      exact ⟨hx.2, (hintersection.symm.subset hx.1).1⟩
  let Rest := ⋃ L ∈ C \ {J}, L
  have hRest : IsClosed Rest :=
    (hC.subset (sdiff_subset : C \ {J} ⊆ C)).isClosed_biUnion
      (fun L hL => (hcircle L hL.1).isPolyhedron.isClosed)
  have hRavoid : R ⊆ Restᶜ := by
    intro x hxR hxRest
    obtain ⟨L, hL, hxL⟩ := mem_iUnion₂.mp hxRest
    have hxJ := hRcircles.subset ⟨mem_sUnion.mpr ⟨L, hL.1, hxL⟩, hxR⟩
    have hLJ : L ≠ J := hL.2
    exact disjoint_left.mp (hdis hL.1 hJC hLJ) hxL hxJ
  obtain ⟨M, P, f, hMfin, hPfin, hM, hP, hf, hMF, hMO, hRM, hRpre, hnhds⟩ :=
    SurfaceSmallDiskNeighborhood.exists_actual_planar_neighborhood F
      hF.isCombinatorialManifoldWithBoundary (show IsPLBall 2 R from ⟨r, hr⟩)
      hRint hRest.isOpen_compl hRavoid
  have hMQ : M.space ∩ Q = J := by
    apply Subset.antisymm
    · rintro x ⟨hxM, hxQ⟩
      obtain ⟨L, hLC, hxL⟩ := mem_sUnion.mp
        (hintersection.subset ⟨hxQ, (hMF hxM).1⟩)
      by_cases hLJ : L = J
      · exact hLJ ▸ hxL
      · exact False.elim (hMO hxM (mem_iUnion₂.mpr ⟨L, ⟨hLC, hLJ⟩, hxL⟩))
    · intro x hxJ
      have hx := hRQ.symm.subset hxJ
      exact ⟨hRM hx.1, hx.2⟩
  exact ⟨{
    circle := J
    circle_mem := hJC
    disk := R
    parameter := r
    disk_product := hr
    disk_interior := hRint
    rim := hRrim
    disk_clean := hRQ
    neighborhood := M
    plane := P
    map := f
    finite_neighborhood := hMfin
    finite_plane := hPfin
    neighborhood_ball := hM
    plane_ball := hP
    product := hf
    neighborhood_interior := hMF
    disk_subset := hRM
    preimage_interior := hRpre
    neighborhood_clean := hMQ
    neighborhood_germ := hnhds }⟩

private theorem strict_circle_subfamily
    {D A : Set E} {C : Set (Set E)}
    (hC : C.Finite) (hcover : D = ⋃₀ C)
    (hconnected : ∀ J ∈ C, IsConnected J)
    (hsub : A ⊆ D) (hclopen : IsClopen (((↑) : D → E) ⁻¹' A))
    {J : Set E} (hJC : J ∈ C) (hdeleted : Disjoint A J) :
    ∃ C' : Set (Set E), C'.Finite ∧ C' ⊂ C ∧ C'.ncard < C.ncard ∧ A = ⋃₀ C' := by
  classical
  let C' : Set (Set E) := {L | L ∈ C ∧ L ⊆ A}
  have hC'C : C' ⊆ C := fun _ h => h.1
  have hC' : C'.Finite := hC.subset hC'C
  have hJout : J ∉ C' := by
    intro hJ
    obtain ⟨x, hx⟩ := (hconnected J hJC).nonempty
    exact disjoint_left.mp hdeleted (hJ.2 hx) hx
  have hstrict : C' ⊂ C := ssubset_iff_subset_ne.mpr ⟨hC'C, by
    intro heq
    exact hJout (heq.symm ▸ hJC)⟩
  refine ⟨C', hC', hstrict, Set.ncard_lt_ncard hstrict hC, ?_⟩
  apply Subset.antisymm
  · intro x hxA
    obtain ⟨L, hLC, hxL⟩ := mem_sUnion.mp (hcover.subset (hsub hxA))
    have hLD : L ⊆ D := fun z hz => hcover.symm.subset (mem_sUnion.mpr ⟨L, hLC, hz⟩)
    have hLA : L ⊆ A := SeamCircleSubfamily.subset_of_connected_meets_clopen
      hLD (hconnected L hLC).isPreconnected hclopen ⟨x, hxL, hxA⟩
    exact mem_sUnion.mpr ⟨L, ⟨hLC, hLA⟩, hxL⟩
  · rintro x ⟨L, hLC', hxL⟩
    exact hLC'.2 hxL

/-- Raw crossings in the actual closed double, using precisely the paid
replacement's chart interface. -/
def HasCircleCrossings
    (N F : Geometry.SimplicialComplex ℝ E) [Finite N.faces]
    (hN : IsCombinatorialManifoldWithBoundary 3 N)
    (Q : Set E) (C : Set (Set E)) : Prop :=
  letI := combinatorialChartedSpace (double 3 N)
    (isCombinatorialManifold_double_succ_succ N hN)
  ∀ J ∈ C, ∀ y ∈ copySet N J,
    ∃ e ∈ atlas (EuclideanSpace ℝ (Fin 3)) (double 3 N).space,
      y ∈ e.source ∧ HasPLCrossingAt (e '' (copySet N Q ∩ e.source))
        (e '' (copySet N F.space ∩ e.source)) (e y)

/-- A finite intersection state, consisting only of actual existing
disks, raw circles and crossings. No surgery result is stored here. -/
structure CircleState
    (N F : Geometry.SimplicialComplex ℝ E) [Finite N.faces]
    (hN : IsCombinatorialManifoldWithBoundary 3 N) where
  disk : Set E
  parameter : (Fin 3 → ℝ) → E
  product : IsPLHomeomorphOn parameter (stdSimplex ℝ (Fin 3)) disk
  subset : disk ⊆ N.space
  proper : disk ∩ (boundaryComplex 3 N).space = parameter '' stdSimplexBoundary 2
  circles : Set (Set E)
  finite_circles : circles.Finite
  circles_sphere : ∀ J ∈ circles, IsPLSphere 1 J
  circles_disjoint : circles.PairwiseDisjoint id
  circles_interior : ∀ J ∈ circles, Disjoint J (boundaryComplex 2 F).space
  intersection : disk ∩ F.space = ⋃₀ circles
  crossings : HasCircleCrossings N F hN disk circles

namespace CircleState

variable (N F : Geometry.SimplicialComplex ℝ E) [Finite N.faces] [Finite F.faces]
  (hN : IsCombinatorialManifoldWithBoundary 3 N) (hF : IsPLBall 2 F.space)
  (hFN : F.space ⊆ N.space)
  (hFproper : F.space ∩ (boundaryComplex 3 N).space = (boundaryComplex 2 F).space)

include hF hFN hFproper

theorem exists_step (S : CircleState N F hN) (hne : S.circles.Nonempty) :
    ∃ T : CircleState N F hN, T.circles ⊂ S.circles ∧
      T.circles.ncard < S.circles.ncard ∧
      EqOn T.parameter S.parameter (stdSimplexBoundary 2) := by
  classical
  letI := combinatorialChartedSpace (double 3 N)
    (isCombinatorialManifold_double_succ_succ N hN)
  obtain ⟨P⟩ := exists_clean_patch_of_circle_family F hF S.finite_circles hne
    S.circles_sphere S.circles_disjoint S.circles_interior S.intersection
  obtain ⟨Q, q, hq, hQN, hfix, hproper, hsub, hclopen, hdeleted, hgerm⟩ :=
    SeamCircleReplacement.exists_actual_replacement N F hN hFN hFproper
      S.product S.subset S.proper P (S.crossings P.circle P.circle_mem)
  obtain ⟨C', hC'fin, hC'strict, hC'card, hinter⟩ :=
    strict_circle_subfamily S.finite_circles S.intersection
      (fun J hJ => (S.circles_sphere J hJ).isConnected)
      hsub hclopen P.circle_mem hdeleted
  have hC'sub : C' ⊆ S.circles := hC'strict.subset
  have hnewCross : HasCircleCrossings N F hN Q C' := by
    intro J hJC y hy
    obtain ⟨e, he, hye, hc⟩ := S.crossings J (hC'sub hJC) y hy
    have hJQ : J ⊆ Q ∩ F.space := fun x hx =>
      hinter.symm.subset (mem_sUnion.mpr ⟨J, hJC, hx⟩)
    have hyNew := copySet_mono N hJQ hy
    have hg := chart_image_germ e hye (hgerm y hyNew)
    refine ⟨e, he, hye, hc.congr ?_ (Filter.Eventually.of_forall (fun _ => Iff.rfl))⟩
    filter_upwards [hg] with z hz
    exact hz.symm
  let T : CircleState N F hN := {
    disk := Q
    parameter := q
    product := hq
    subset := hQN
    proper := hproper.trans hfix.image_eq.symm
    circles := C'
    finite_circles := hC'fin
    circles_sphere := fun J hJ => S.circles_sphere J (hC'sub hJ)
    circles_disjoint := fun J hJ L hL hJL =>
      S.circles_disjoint (hC'sub hJ) (hC'sub hL) hJL
    circles_interior := fun J hJ => S.circles_interior J (hC'sub hJ)
    intersection := hinter
    crossings := hnewCross }
  exact ⟨T, hC'strict, hC'card, hfix⟩

theorem exists_circle_free (S : CircleState N F hN) :
    ∃ T : CircleState N F hN, T.circles = ∅ ∧
      EqOn T.parameter S.parameter (stdSimplexBoundary 2) := by
  classical
  have go : ∀ n : ℕ, ∀ S : CircleState N F hN, S.circles.ncard = n →
      ∃ T : CircleState N F hN, T.circles = ∅ ∧
        EqOn T.parameter S.parameter (stdSimplexBoundary 2) := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro S hSn
      by_cases hS : S.circles = ∅
      · exact ⟨S, hS, fun _ _ => rfl⟩
      · obtain ⟨T, -, hcard, hfix⟩ := exists_step N F hN hF hFN hFproper S
          (Set.nonempty_iff_ne_empty.mpr hS)
        have hcard' : T.circles.ncard < n := by simpa only [hSn] using hcard
        obtain ⟨U, hU, hUfix⟩ := ih T.circles.ncard hcard' T rfl
        exact ⟨U, hU, fun x hx => (hUfix hx).trans (hfix hx)⟩
  exact go S.circles.ncard S rfl

end CircleState

/-- All finitely many actual normal intersection circles are removed.
The output is a real embedded disk, in the same ambient manifold, with the
entire original boundary parameter fixed, and disjoint from the fixed disk.
There is no hypothesis asking for a clean cap or a disjoint repaired disk. -/
theorem exists_disjoint_disk_of_finite_normal_circles
    (N F : Geometry.SimplicialComplex ℝ E) [Finite N.faces] [Finite F.faces]
    (hN : IsCombinatorialManifoldWithBoundary 3 N) (hF : IsPLBall 2 F.space)
    (hFN : F.space ⊆ N.space)
    (hFproper : F.space ∩ (boundaryComplex 3 N).space = (boundaryComplex 2 F).space)
    {Q : Set E} {b : (Fin 3 → ℝ) → E}
    (hb : IsPLHomeomorphOn b (stdSimplex ℝ (Fin 3)) Q) (hQN : Q ⊆ N.space)
    (hQproper : Q ∩ (boundaryComplex 3 N).space = b '' stdSimplexBoundary 2)
    {C : Set (Set E)} (hC : C.Finite)
    (hcircle : ∀ J ∈ C, IsPLSphere 1 J) (hdis : C.PairwiseDisjoint id)
    (hinterior : ∀ J ∈ C, Disjoint J (boundaryComplex 2 F).space)
    (hintersection : Q ∩ F.space = ⋃₀ C)
    (hcross : HasCircleCrossings N F hN Q C) :
    ∃ (Q' : Set E) (r : (Fin 3 → ℝ) → E),
      IsPLHomeomorphOn r (stdSimplex ℝ (Fin 3)) Q' ∧ Q' ⊆ N.space ∧
      EqOn r b (stdSimplexBoundary 2) ∧
      Q' ∩ (boundaryComplex 3 N).space = b '' stdSimplexBoundary 2 ∧
      Disjoint Q' F.space := by
  let S : CircleState N F hN := {
    disk := Q
    parameter := b
    product := hb
    subset := hQN
    proper := hQproper
    circles := C
    finite_circles := hC
    circles_sphere := hcircle
    circles_disjoint := hdis
    circles_interior := hinterior
    intersection := hintersection
    crossings := hcross }
  obtain ⟨T, hT, hfix⟩ := CircleState.exists_circle_free N F hN hF hFN hFproper S
  refine ⟨T.disk, T.parameter, T.product, T.subset, hfix,
    T.proper.trans hfix.image_eq, disjoint_iff_inter_eq_empty.mpr ?_⟩
  simpa only [hT, sUnion_empty] using T.intersection

end RauzyN4.BingFiniteDiskCircleElimination
end
end OriginBingFiniteDiskCircleElimination
/- END BingFiniteDiskCircleElimination -/


/- BEGIN BingCommonProperBarrierNeighborhood -/
section OriginBingCommonProperBarrierNeighborhood
/-!
A common proper ambient neighborhood for a whole compact family of fillings.

This strengthens the paid boundary-barrier capture by retaining the actual
relative-neighborhood conclusion of its construction.  Points of C outside
the barrier are in the ambient interior of the new manifold.  Thus each
existing disk in C whose exact barrier contact is its rim is proper in the
same newly constructed finite three-manifold.

No containing manifold, properness certificate for its boundary, collar,
disk replacement or final disjoint disk family is assumed.  The barrier B
itself is still an explicit geometric input.

The construction is adapted from the pinned
RauzyN4.BingBoundaryBarrierCapture.exists_manifold_neighborhood_of_boundary_barrier
(source SHA 29b2986434a61db834e585c72946827b31ee2784c2075e5e523ff3f5ccc938b1).
Root is the sole compiler; this local candidate
has not been compiled by its author.
-/

noncomputable section
open Set Topology Classical
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear

namespace RauzyN4.BingCommonProperBarrierNeighborhood

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2600000

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]

theorem exists_common_proper_neighborhood
    (hdim : Module.finrank ℝ E = 3)
    (B : Geometry.SimplicialComplex ℝ E) [Finite B.faces]
    (hB : IsCombinatorialManifoldWithBoundary 3 B)
    {C U : Set E} (hC : IsCompact C) (hU : IsOpen U) (hCU : C ⊆ U)
    (hcontact : C ∩ B.space ⊆ (boundaryComplex 3 B).space) :
    ∃ (K : Geometry.SimplicialComplex ℝ E) (hKfin : K.faces.Finite),
      letI := hKfin.to_subtype
      IsCombinatorialManifoldWithBoundary 3 K ∧ IsOrientable 3 K ∧
      K.space ⊆ U ∧ C ⊆ K.space ∧
      K.space ∩ B.space ⊆ (boundaryComplex 3 K).space ∧
      C \ B.space ⊆ interior K.space ∧
      C ∩ (boundaryComplex 3 K).space = C ∩ B.space := by
  obtain ⟨M, hMfin, hM, hCM, -⟩ :=
    exists_isCombinatorialManifoldWithBoundary_neighborhood hdim
      (hC.union (isPolyhedron_space B).isCompact) isOpen_univ (subset_univ _)
  letI : Finite M.faces := hMfin.to_subtype
  have hBint : B.space ⊆ interior M.space := subset_union_right.trans hCM
  have hBM : B.space ⊆ M.space := hBint.trans interior_subset
  have hBdis : Disjoint B.space (boundaryComplex 3 M).space := by
    apply disjoint_left.mpr
    intro x hxB hxBd
    apply disjoint_left.mp disjoint_interior_frontier (hBint hxB)
    rwa [frontier_space_eq_boundaryComplex_space_of_finrank hdim M hM]
  obtain ⟨T, hT, hTfin, hTB⟩ :=
    exists_isSubdivision_restrict_isSubdivision M B hBM
  letI : Finite T.faces := hTfin.to_subtype
  let A := restrict T B.space
  letI : Finite A.faces := (restrict_faces_finite T B.space).to_subtype
  have hTm : IsCombinatorialManifoldWithBoundary 3 T := hM.of_isSubdivision hT
  have hAspace : A.space = B.space := hTB.space_eq
  have hAm : IsCombinatorialManifoldWithBoundary 3 A := hB.of_isSubdivision hTB
  have hAT : A.faces ⊆ T.faces := restrict_faces_subset T B.space
  have hAdis : Disjoint A.space (boundaryComplex 3 T).space := by
    rw [hAspace, boundaryComplex_space_of_isSubdivision M T hM hT]
    exact hBdis
  have hemptyTrace : IsCombinatorialManifoldWithBoundary 2
      (restrict A (boundaryComplex 3 T).space) := by
    intro v hv
    have hvA : v ∈ A.space := A.convexHull_subset_space hv.1 (by simp)
    have hvBd : v ∈ (boundaryComplex 3 T).space := hv.2 (by simp)
    exact (disjoint_left.mp hAdis hvA hvBd).elim
  let R := subcomplexGeneratedBy T A.facesᶜ
  letI : Finite R.faces := (subcomplexGeneratedBy_faces_finite T A.facesᶜ).to_subtype
  have hRm : IsCombinatorialManifoldWithBoundary 3 R :=
    hTm.complement T A hAm hAT hemptyTrace
  have hRspace : R.space = closure (M.space \ B.space) := by
    dsimp only [R]
    rw [← closure_space_sdiff_space_eq_subcomplexGeneratedBy T T A
      Subset.rfl hAT, hT.space_eq, hAspace]
  have hBbdR : (boundaryComplex 3 B).space ⊆ (boundaryComplex 3 R).space := by
    intro x hxB
    change x ∈ (boundaryComplex 3 (subcomplexGeneratedBy T A.facesᶜ)).space
    rw [boundaryComplex_complement_space T A hTm hAm hAT hRm]
    apply Or.inr
    apply subset_closure
    refine ⟨?_, ?_⟩
    · rw [boundaryComplex_space_of_isSubdivision B A hB hTB]
      exact hxB
    · intro hxT
      apply disjoint_left.mp hAdis ?_ hxT
      rw [hAspace]
      exact boundaryComplex_space_subset 3 B hxB
  have hCR : C ⊆ R.space := by
    intro x hxC
    by_cases hxB : x ∈ B.space
    · exact boundaryComplex_space_subset 3 R (hBbdR (hcontact ⟨hxC, hxB⟩))
    · rw [hRspace]
      exact subset_closure ⟨interior_subset (hCM (Or.inl hxC)), hxB⟩
  have hRtrace : R.space ∩ B.space ⊆ (boundaryComplex 3 R).space := by
    intro x hx
    exact inter_space_complement_subset_boundaryComplex M B R hM hB hBM hRm hRspace
      ⟨hx.2, hx.1⟩
  obtain ⟨T', K, hT', hT'fin, hKT', hKm, hKU, hKnhds⟩ :=
    hRm.exists_isSubdivision_neighborhood hC hCR hU hCU
  have hKfin : K.faces.Finite := hT'fin.subset hKT'
  letI : Finite K.faces := hKfin.to_subtype
  have hKR : K.space ⊆ R.space := hT'.space_eq ▸ space_mono_of_faces_subset hKT'
  have hCK : C ⊆ K.space := fun x hx =>
    mem_of_mem_nhdsWithin (hCR hx) (hKnhds x hx)
  have hmon : K.space ∩ (boundaryComplex 3 R).space ⊆ (boundaryComplex 3 K).space :=
    inter_boundaryComplex_space_subset_of_subset R K hRm hKm hKR
  have hKB : K.space ∩ B.space ⊆ (boundaryComplex 3 K).space := by
    intro x hx
    exact hmon ⟨hx.1, hRtrace ⟨hKR hx.1, hx.2⟩⟩
  have hCint : C \ B.space ⊆ interior K.space := by
    rintro x ⟨hxC, hxB⟩
    have hsub : interior M.space \ B.space ⊆ R.space := by
      intro y hy
      rw [hRspace]
      exact subset_closure ⟨interior_subset hy.1, hy.2⟩
    have hRn : R.space ∈ 𝓝 x := Filter.mem_of_superset
      ((isOpen_interior.sdiff (isPolyhedron_space B).isClosed).mem_nhds
        ⟨hCM (Or.inl hxC), hxB⟩) hsub
    have hn := hKnhds x hxC
    rw [nhdsWithin_eq_nhds.mpr hRn] at hn
    exact mem_interior_iff_mem_nhds.mpr hn
  have hCboundary : C ∩ (boundaryComplex 3 K).space = C ∩ B.space := by
    apply Subset.antisymm
    · rintro x ⟨hxC, hxBd⟩
      refine ⟨hxC, ?_⟩
      by_contra hxB
      have hxFr : x ∈ frontier K.space := by
        rwa [frontier_space_eq_boundaryComplex_space_of_finrank hdim K hKm]
      exact disjoint_left.mp disjoint_interior_frontier (hCint ⟨hxC, hxB⟩) hxFr
    · rintro x ⟨hxC, hxB⟩
      exact ⟨hxC, hKB ⟨hCK hxC, hxB⟩⟩
  obtain ⟨V, -, hVcard, hKV⟩ := exists_affineIndependent_openSimplex_superset 3 hdim
    (isPolyhedron_space K).isCompact.isBounded
  have hKo : IsOrientable 3 K := isOrientable_of_space_subset_convexHull K hKm V hVcard
    (hKV.trans (openSimplex_subset_convexHull V))
  exact ⟨K, hKfin, hKm, hKo, hKU, hCK, hKB, hCint, hCboundary⟩

/-- Exact properness of every existing filling follows for the same K.
No separate neighborhood is chosen for individual family members. -/
theorem family_proper_of_common_trace
    {ι : Type*} (K B : Geometry.SimplicialComplex ℝ E)
    {C : Set E} (D J : ι → Set E)
    (hDC : ∀ i, D i ⊆ C)
    (htrace : C ∩ (boundaryComplex 3 K).space = C ∩ B.space)
    (hDB : ∀ i, D i ∩ B.space = J i) :
    ∀ i, D i ∩ (boundaryComplex 3 K).space = J i := by
  intro i
  rw [← hDB i]
  apply Subset.antisymm
  · rintro x ⟨hxD, hxBd⟩
    exact ⟨hxD, (htrace.subset ⟨hDC i hxD, hxBd⟩).2⟩
  · rintro x ⟨hxD, hxB⟩
    exact ⟨hxD, (htrace.symm.subset ⟨hDC i hxD, hxB⟩).2⟩

end RauzyN4.BingCommonProperBarrierNeighborhood
end
end OriginBingCommonProperBarrierNeighborhood
/- END BingCommonProperBarrierNeighborhood -/


/- BEGIN BingFiniteDisjointManifoldUnion -/
section OriginBingFiniteDisjointManifoldUnion
/-! Finite disjoint unions preserve the actual manifold and boundary sets.
This elementary construction is shared by rim-tube barriers and disk forests.
No geometric gluing certificate is an input. -/

noncomputable section
open Set Topology Classical
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear

namespace RauzyN4.BingFiniteDisjointManifoldUnion

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2000000

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]

/- The current vendor's ManifoldDisjointUnion module is not in the accepted
object baseline. These short union proofs are reproduced here over the
accepted ComplexUnion and ManifoldWithBoundary objects instead of importing
that vendor module or silently refreshing its dependency closure. -/

private theorem not_mem_faces_of_disjoint_space
    {K L : Geometry.SimplicialComplex ℝ E} (hdis : Disjoint K.space L.space)
    {s : Finset E} (hs : s ∈ K.faces) : s ∉ L.faces := by
  intro ht
  obtain ⟨v, hv⟩ := K.nonempty_of_mem_faces hs
  exact disjoint_left.mp hdis (K.subset_space hs hv) (L.subset_space ht hv)

private theorem manifold_binary_union {n : ℕ}
    (K L : Geometry.SimplicialComplex ℝ E)
    (h : ∀ s ∈ K.faces, ∀ t ∈ L.faces,
      convexHull ℝ (s : Set E) ∩ convexHull ℝ (t : Set E) ⊆
        convexHull ℝ ((s : Set E) ∩ (t : Set E)))
    (hK : IsCombinatorialManifoldWithBoundary n K)
    (hL : IsCombinatorialManifoldWithBoundary n L)
    (hdis : Disjoint K.space L.space) :
    IsCombinatorialManifoldWithBoundary n (unionComplex K L h) := by
  classical
  cases n with
  | zero =>
    intro v hv
    rcases hv with hv | hv
    · rw [geometricLink_unionComplex_of_notMem_right K L h (Finset.singleton_nonempty v)
        (not_mem_faces_of_disjoint_space hdis hv)]
      exact hK v hv
    · rw [geometricLink_unionComplex_of_notMem_left K L h (Finset.singleton_nonempty v)
        (not_mem_faces_of_disjoint_space hdis.symm hv)]
      exact hL v hv
  | succ n =>
    intro v hv
    rcases hv with hv | hv
    · rw [geometricLink_unionComplex_of_notMem_right K L h (Finset.singleton_nonempty v)
        (not_mem_faces_of_disjoint_space hdis hv)]
      exact hK v hv
    · rw [geometricLink_unionComplex_of_notMem_left K L h (Finset.singleton_nonempty v)
        (not_mem_faces_of_disjoint_space hdis.symm hv)]
      exact hL v hv

private theorem boundary_faces_binary_union
    (n : ℕ) (K L : Geometry.SimplicialComplex ℝ E)
    (h : ∀ s ∈ K.faces, ∀ t ∈ L.faces,
      convexHull ℝ (s : Set E) ∩ convexHull ℝ (t : Set E) ⊆
        convexHull ℝ ((s : Set E) ∩ (t : Set E)))
    (hdis : Disjoint K.space L.space) :
    (boundaryComplex n (unionComplex K L h)).faces =
      (boundaryComplex n K).faces ∪ (boundaryComplex n L).faces := by
  classical
  ext s
  constructor
  · rintro ⟨hs, t, ht | ht, hst, hcard, hball⟩
    · have hsK := K.down_closed ht hst ((unionComplex K L h).nonempty_of_mem_faces hs)
      rw [geometricLink_unionComplex_of_notMem_right K L h (K.nonempty_of_mem_faces ht)
        (not_mem_faces_of_disjoint_space hdis ht)] at hball
      exact Or.inl ⟨hsK, t, ht, hst, hcard, hball⟩
    · have hsL := L.down_closed ht hst ((unionComplex K L h).nonempty_of_mem_faces hs)
      rw [geometricLink_unionComplex_of_notMem_left K L h (L.nonempty_of_mem_faces ht)
        (not_mem_faces_of_disjoint_space hdis.symm ht)] at hball
      exact Or.inr ⟨hsL, t, ht, hst, hcard, hball⟩
  · rintro (⟨hs, t, ht, hst, hcard, hball⟩ | ⟨hs, t, ht, hst, hcard, hball⟩)
    · refine ⟨Or.inl hs, t, Or.inl ht, hst, hcard, ?_⟩
      rwa [geometricLink_unionComplex_of_notMem_right K L h (K.nonempty_of_mem_faces ht)
        (not_mem_faces_of_disjoint_space hdis ht)]
    · refine ⟨Or.inr hs, t, Or.inr ht, hst, hcard, ?_⟩
      rwa [geometricLink_unionComplex_of_notMem_left K L h (L.nonempty_of_mem_faces ht)
        (not_mem_faces_of_disjoint_space hdis.symm ht)]

private theorem boundary_space_binary_union
    (n : ℕ) (K L : Geometry.SimplicialComplex ℝ E)
    (h : ∀ s ∈ K.faces, ∀ t ∈ L.faces,
      convexHull ℝ (s : Set E) ∩ convexHull ℝ (t : Set E) ⊆
        convexHull ℝ ((s : Set E) ∩ (t : Set E)))
    (hdis : Disjoint K.space L.space) :
    (boundaryComplex n (unionComplex K L h)).space =
      (boundaryComplex n K).space ∪ (boundaryComplex n L).space := by
  classical
  ext x
  simp only [Geometry.SimplicialComplex.mem_space_iff,
    boundary_faces_binary_union n K L h hdis, mem_union]
  constructor
  · rintro ⟨s, hs | hs, hxs⟩
    · exact Or.inl ⟨s, hs, hxs⟩
    · exact Or.inr ⟨s, hs, hxs⟩
  · rintro (⟨s, hs, hxs⟩ | ⟨s, hs, hxs⟩)
    · exact ⟨s, Or.inl hs, hxs⟩
    · exact ⟨s, Or.inr hs, hxs⟩

private theorem exists_binary_union {n : ℕ}
    (K L : Geometry.SimplicialComplex ℝ E) [Finite K.faces] [Finite L.faces]
    (hK : IsCombinatorialManifoldWithBoundary n K)
    (hL : IsCombinatorialManifoldWithBoundary n L)
    (hdis : Disjoint K.space L.space) :
    ∃ R : Geometry.SimplicialComplex ℝ E, R.faces.Finite ∧
      IsCombinatorialManifoldWithBoundary n R ∧ R.space = K.space ∪ L.space ∧
      (boundaryComplex n R).space =
        (boundaryComplex n K).space ∪ (boundaryComplex n L).space := by
  classical
  have h : ∀ s ∈ K.faces, ∀ t ∈ L.faces,
      convexHull ℝ (s : Set E) ∩ convexHull ℝ (t : Set E) ⊆
        convexHull ℝ ((s : Set E) ∩ (t : Set E)) := by
    intro s hs t ht x hx
    exact (disjoint_left.mp hdis (K.convexHull_subset_space hs hx.1)
      (L.convexHull_subset_space ht hx.2)).elim
  exact ⟨unionComplex K L h, Set.toFinite _, manifold_binary_union K L h hK hL hdis,
    unionComplex_space K L h, boundary_space_binary_union n K L h hdis⟩

private theorem exists_finset_union {ι : Type*} (n : ℕ) (s : Finset ι)
    (K : ι → Geometry.SimplicialComplex ℝ E) [∀ i, Finite (K i).faces]
    (hK : ∀ i ∈ s, IsCombinatorialManifoldWithBoundary n (K i))
    (hdis : (s : Set ι).Pairwise fun i j => Disjoint (K i).space (K j).space) :
    ∃ R : Geometry.SimplicialComplex ℝ E, R.faces.Finite ∧
      IsCombinatorialManifoldWithBoundary n R ∧
      R.space = ⋃ i ∈ s, (K i).space ∧
      (boundaryComplex n R).space = ⋃ i ∈ s, (boundaryComplex n (K i)).space := by
  classical
  revert hK hdis
  induction s using Finset.induction_on with
  | empty =>
    intro _ _
    let R : Geometry.SimplicialComplex ℝ E := ⊥
    have hRf : R.faces.Finite := (show (∅ : Set (Finset E)).Finite from finite_empty)
    have hRs : R.space = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro x hx
      obtain ⟨s, hs, -⟩ := R.mem_space_iff.mp hx
      exact Set.notMem_empty s hs
    have hRm : IsCombinatorialManifoldWithBoundary n R := by
      cases n <;> intro v hv <;> exact (Set.notMem_empty _ hv).elim
    have hRb : (boundaryComplex n R).space = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro x hx
      have := boundaryComplex_space_subset n R hx
      rwa [hRs] at this
    exact ⟨R, hRf, hRm, by simpa using hRs, by simpa using hRb⟩
  | @insert i s hi ih =>
    intro hK hdis
    obtain ⟨R, hRf, hRm, hRs, hRb⟩ := ih
      (fun j hj => hK j (Finset.mem_insert_of_mem hj))
      (fun j hj k hk hne => hdis (Finset.mem_insert_of_mem hj)
        (Finset.mem_insert_of_mem hk) hne)
    letI : Finite R.faces := hRf.to_subtype
    have hKiR : Disjoint (K i).space R.space := by
      apply disjoint_left.mpr
      intro x hxi hxR
      obtain ⟨j, hjs, hxj⟩ := mem_iUnion₂.mp (hRs.subset hxR)
      have hij : i ≠ j := fun heq => hi (heq.symm ▸ hjs)
      exact disjoint_left.mp (hdis (Finset.mem_insert_self i s)
        (Finset.mem_insert_of_mem hjs) hij) hxi hxj
    obtain ⟨T, hTf, hTm, hTs, hTb⟩ := exists_binary_union
      (K i) R (hK i (Finset.mem_insert_self i s)) hRm hKiR
    refine ⟨T, hTf, hTm, ?_, ?_⟩
    · simpa only [hRs, Finset.set_biUnion_insert] using hTs
    · simpa only [hRb, Finset.set_biUnion_insert] using hTb

/-- Construct one finite manifold with exactly the union space and the union
of the original boundaries. In particular this applies to disjoint finite
rim tubes in dimension three and disjoint embedded disk forests in dimension two. -/
theorem exists_finite_disjoint_manifold_union {ι : Type*} [Fintype ι]
    (n : ℕ) (K : ι → Geometry.SimplicialComplex ℝ E)
    [∀ i, Finite (K i).faces]
    (hK : ∀ i, IsCombinatorialManifoldWithBoundary n (K i))
    (hdis : Pairwise fun i j => Disjoint (K i).space (K j).space) :
    ∃ R : Geometry.SimplicialComplex ℝ E, R.faces.Finite ∧
      IsCombinatorialManifoldWithBoundary n R ∧ R.space = ⋃ i, (K i).space ∧
      (boundaryComplex n R).space = ⋃ i, (boundaryComplex n (K i)).space := by
  classical
  obtain ⟨R, hRf, hRm, hRs, hRb⟩ := exists_finset_union n Finset.univ K
    (fun i _ => hK i) (fun i _ j _ hij => hdis hij)
  exact ⟨R, hRf, hRm, by simpa using hRs, by simpa using hRb⟩

end RauzyN4.BingFiniteDisjointManifoldUnion
end
end OriginBingFiniteDisjointManifoldUnion
/- END BingFiniteDisjointManifoldUnion -/


/- BEGIN BingFiniteDiskForestElimination -/
section OriginBingFiniteDiskForestElimination
/-!
Finite intersection-circle elimination against a fixed proper PL disk forest.

The inputs below are the two actual proper embedded disks and their finite
normal intersection-circle family.  No replacement disk, clean cap, next
state, disjoint output, or decrease certificate is an input.  A finite disjoint disk presentation pays every innermost-circle filling
by the planar Jordan theorem; no disk filling kernel is an external input
to the final family theorem.
The paid geometric replacement builds its own clean parallel cap; actual
circle cardinality then terminates the finite iteration.

This is a generic geometric producer, not yet an original-object cap batch.
In particular it does not construct a common proper ambient manifold from
arbitrary disks attached to a retained surface, or perform the initial
relative general-position perturbation.  Those interfaces remain explicit.
This candidate has not been compiled by its author; root is the sole
compiler and Mac writer.
-/

noncomputable section
open Set Topology Classical Filter
open scoped Manifold
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear

namespace RauzyN4.BingFiniteDiskForestElimination

open AnnularDoubleModel SeamPatchOpenRegion CopySetTopology

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6500000

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]

private theorem circle_filling_in_fixed_disk
    (F : Geometry.SimplicialComplex ℝ E) [Finite F.faces]
    (hF : IsPLBall 2 F.space) {J : Set E}
    (hJ : IsPLSphere 1 J) (hJF : J ⊆ F.space)
    (hJbd : Disjoint J (boundaryComplex 2 F).space) :
    ∃ (R : Set E) (r : (Fin 3 → ℝ) → E),
      IsPLHomeomorphOn r (stdSimplex ℝ (Fin 3)) R ∧ R ⊆ F.space ∧
      r '' stdSimplexBoundary 2 = J ∧ Disjoint R (boundaryComplex 2 F).space := by
  classical
  obtain ⟨b, hb⟩ := hF
  have hboundary : b '' stdSimplexBoundary 2 = (boundaryComplex 2 F).space :=
    hb.image_stdSimplexBoundary_eq_boundaryComplex F rfl
  have hJb : Disjoint J (b '' stdSimplexBoundary 2) := by
    rwa [hboundary]
  obtain ⟨A, R, r, -, hr, hcover, hmeet, hrim, hbdA⟩ :=
    BingPlanarInnerDisk.exists_disk_complement_of_circle hb hJ hJF hJb
  refine ⟨R, r, hr, subset_union_right.trans hcover.subset, hrim,
    disjoint_left.mpr ?_⟩
  intro x hxR hxBd
  have hxJ : x ∈ J := hmeet.subset ⟨hbdA (hboundary.symm.subset hxBd), hxR⟩
  exact disjoint_left.mp hJbd hxJ hxBd

/-- The clean patch is constructed internally from the finite actual
circle family, with no returning-arc or externally supplied seed disk. -/
theorem exists_clean_patch_of_circle_family
    (F : Geometry.SimplicialComplex ℝ E) [Finite F.faces]
    (hF : IsCombinatorialManifoldWithBoundary 2 F)
    (hFill : ∀ J : Set E, IsPLSphere 1 J → J ⊆ F.space →
      Disjoint J (boundaryComplex 2 F).space →
      ∃ (R : Set E) (r : (Fin 3 → ℝ) → E),
        IsPLHomeomorphOn r (stdSimplex ℝ (Fin 3)) R ∧ R ⊆ F.space ∧
        r '' stdSimplexBoundary 2 = J ∧ Disjoint R (boundaryComplex 2 F).space)
    {Q : Set E} {C : Set (Set E)}
    (hC : C.Finite) (hne : C.Nonempty)
    (hcircle : ∀ J ∈ C, IsPLSphere 1 J)
    (hdis : C.PairwiseDisjoint id)
    (hinterior : ∀ J ∈ C, Disjoint J (boundaryComplex 2 F).space)
    (hintersection : Q ∩ F.space = ⋃₀ C) :
    Nonempty (SeamCleanDiskPatch.Data F Q C) := by
  classical
  have hCF : ∀ J ∈ C, J ⊆ F.space := by
    intro J hJC x hx
    exact (hintersection.symm.subset (mem_sUnion.mpr ⟨J, hJC, hx⟩)).2
  have hseed : ∃ J ∈ C, ∃ (R : Set E) (r : (Fin 3 → ℝ) → E),
      IsPLHomeomorphOn r (stdSimplex ℝ (Fin 3)) R ∧ R ⊆ F.space ∧
      r '' stdSimplexBoundary 2 = J ∧ Disjoint R (boundaryComplex 2 F).space := by
    obtain ⟨J, hJC⟩ := hne
    obtain ⟨R, r, hr, hRF, hrim, hRbd⟩ :=
      hFill J (hcircle J hJC) (hCF J hJC) (hinterior J hJC)
    exact ⟨J, hJC, R, r, hr, hRF, hrim, hRbd⟩
  obtain ⟨J, hJC, R, r, hr, hRint, hRrim, hRcircles⟩ :=
    SurfaceInnermostCircleDisk.exists_actual_innermost_disk F
      hF hC hcircle hCF hdis hseed
  have hRQ : R ∩ Q = J := by
    apply Subset.antisymm
    · rintro x ⟨hxR, hxQ⟩
      exact hRcircles.subset ⟨hintersection.subset ⟨hxQ, (hRint hxR).1⟩, hxR⟩
    · intro x hxJ
      have hx := hRcircles.symm.subset hxJ
      exact ⟨hx.2, (hintersection.symm.subset hx.1).1⟩
  let Rest := ⋃ L ∈ C \ {J}, L
  have hRest : IsClosed Rest :=
    (hC.subset (sdiff_subset : C \ {J} ⊆ C)).isClosed_biUnion
      (fun L hL => (hcircle L hL.1).isPolyhedron.isClosed)
  have hRavoid : R ⊆ Restᶜ := by
    intro x hxR hxRest
    obtain ⟨L, hL, hxL⟩ := mem_iUnion₂.mp hxRest
    have hxJ := hRcircles.subset ⟨mem_sUnion.mpr ⟨L, hL.1, hxL⟩, hxR⟩
    have hLJ : L ≠ J := hL.2
    exact disjoint_left.mp (hdis hL.1 hJC hLJ) hxL hxJ
  obtain ⟨M, P, f, hMfin, hPfin, hM, hP, hf, hMF, hMO, hRM, hRpre, hnhds⟩ :=
    SurfaceSmallDiskNeighborhood.exists_actual_planar_neighborhood F
      hF (show IsPLBall 2 R from ⟨r, hr⟩)
      hRint hRest.isOpen_compl hRavoid
  have hMQ : M.space ∩ Q = J := by
    apply Subset.antisymm
    · rintro x ⟨hxM, hxQ⟩
      obtain ⟨L, hLC, hxL⟩ := mem_sUnion.mp
        (hintersection.subset ⟨hxQ, (hMF hxM).1⟩)
      by_cases hLJ : L = J
      · exact hLJ ▸ hxL
      · exact False.elim (hMO hxM (mem_iUnion₂.mpr ⟨L, ⟨hLC, hLJ⟩, hxL⟩))
    · intro x hxJ
      have hx := hRQ.symm.subset hxJ
      exact ⟨hRM hx.1, hx.2⟩
  exact ⟨{
    circle := J
    circle_mem := hJC
    disk := R
    parameter := r
    disk_product := hr
    disk_interior := hRint
    rim := hRrim
    disk_clean := hRQ
    neighborhood := M
    plane := P
    map := f
    finite_neighborhood := hMfin
    finite_plane := hPfin
    neighborhood_ball := hM
    plane_ball := hP
    product := hf
    neighborhood_interior := hMF
    disk_subset := hRM
    preimage_interior := hRpre
    neighborhood_clean := hMQ
    neighborhood_germ := hnhds }⟩

private theorem strict_circle_subfamily
    {D A : Set E} {C : Set (Set E)}
    (hC : C.Finite) (hcover : D = ⋃₀ C)
    (hconnected : ∀ J ∈ C, IsConnected J)
    (hsub : A ⊆ D) (hclopen : IsClopen (((↑) : D → E) ⁻¹' A))
    {J : Set E} (hJC : J ∈ C) (hdeleted : Disjoint A J) :
    ∃ C' : Set (Set E), C'.Finite ∧ C' ⊂ C ∧ C'.ncard < C.ncard ∧ A = ⋃₀ C' := by
  classical
  let C' : Set (Set E) := {L | L ∈ C ∧ L ⊆ A}
  have hC'C : C' ⊆ C := fun _ h => h.1
  have hC' : C'.Finite := hC.subset hC'C
  have hJout : J ∉ C' := by
    intro hJ
    obtain ⟨x, hx⟩ := (hconnected J hJC).nonempty
    exact disjoint_left.mp hdeleted (hJ.2 hx) hx
  have hstrict : C' ⊂ C := ssubset_iff_subset_ne.mpr ⟨hC'C, by
    intro heq
    exact hJout (heq.symm ▸ hJC)⟩
  refine ⟨C', hC', hstrict, Set.ncard_lt_ncard hstrict hC, ?_⟩
  apply Subset.antisymm
  · intro x hxA
    obtain ⟨L, hLC, hxL⟩ := mem_sUnion.mp (hcover.subset (hsub hxA))
    have hLD : L ⊆ D := fun z hz => hcover.symm.subset (mem_sUnion.mpr ⟨L, hLC, hz⟩)
    have hLA : L ⊆ A := SeamCircleSubfamily.subset_of_connected_meets_clopen
      hLD (hconnected L hLC).isPreconnected hclopen ⟨x, hxL, hxA⟩
    exact mem_sUnion.mpr ⟨L, ⟨hLC, hLA⟩, hxL⟩
  · rintro x ⟨L, hLC', hxL⟩
    exact hLC'.2 hxL

/-- Raw crossings in the actual closed double, using precisely the paid
replacement's chart interface. -/
def HasCircleCrossings
    (N F : Geometry.SimplicialComplex ℝ E) [Finite N.faces]
    (hN : IsCombinatorialManifoldWithBoundary 3 N)
    (Q : Set E) (C : Set (Set E)) : Prop :=
  letI := combinatorialChartedSpace (double 3 N)
    (isCombinatorialManifold_double_succ_succ N hN)
  ∀ J ∈ C, ∀ y ∈ copySet N J,
    ∃ e ∈ atlas (EuclideanSpace ℝ (Fin 3)) (double 3 N).space,
      y ∈ e.source ∧ HasPLCrossingAt (e '' (copySet N Q ∩ e.source))
        (e '' (copySet N F.space ∩ e.source)) (e y)

/-- A finite intersection state, consisting only of actual existing
disks, raw circles and crossings. No surgery result is stored here. -/
structure CircleState
    (N F : Geometry.SimplicialComplex ℝ E) [Finite N.faces]
    (hN : IsCombinatorialManifoldWithBoundary 3 N) where
  disk : Set E
  parameter : (Fin 3 → ℝ) → E
  product : IsPLHomeomorphOn parameter (stdSimplex ℝ (Fin 3)) disk
  subset : disk ⊆ N.space
  proper : disk ∩ (boundaryComplex 3 N).space = parameter '' stdSimplexBoundary 2
  circles : Set (Set E)
  finite_circles : circles.Finite
  circles_sphere : ∀ J ∈ circles, IsPLSphere 1 J
  circles_disjoint : circles.PairwiseDisjoint id
  circles_interior : ∀ J ∈ circles, Disjoint J (boundaryComplex 2 F).space
  intersection : disk ∩ F.space = ⋃₀ circles
  crossings : HasCircleCrossings N F hN disk circles

namespace CircleState

variable (N F : Geometry.SimplicialComplex ℝ E) [Finite N.faces] [Finite F.faces]
  (hN : IsCombinatorialManifoldWithBoundary 3 N)
  (hF : IsCombinatorialManifoldWithBoundary 2 F)
  (hFill : ∀ J : Set E, IsPLSphere 1 J → J ⊆ F.space →
    Disjoint J (boundaryComplex 2 F).space →
    ∃ (R : Set E) (r : (Fin 3 → ℝ) → E),
      IsPLHomeomorphOn r (stdSimplex ℝ (Fin 3)) R ∧ R ⊆ F.space ∧
      r '' stdSimplexBoundary 2 = J ∧ Disjoint R (boundaryComplex 2 F).space)
  (hFN : F.space ⊆ N.space)
  (hFproper : F.space ∩ (boundaryComplex 3 N).space = (boundaryComplex 2 F).space)

include hF hFill hFN hFproper

theorem exists_step (S : CircleState N F hN) (hne : S.circles.Nonempty) :
    ∃ T : CircleState N F hN, T.circles ⊂ S.circles ∧
      T.circles.ncard < S.circles.ncard ∧
      EqOn T.parameter S.parameter (stdSimplexBoundary 2) := by
  classical
  letI := combinatorialChartedSpace (double 3 N)
    (isCombinatorialManifold_double_succ_succ N hN)
  obtain ⟨P⟩ := exists_clean_patch_of_circle_family F hF hFill S.finite_circles hne
    S.circles_sphere S.circles_disjoint S.circles_interior S.intersection
  obtain ⟨Q, q, hq, hQN, hfix, hproper, hsub, hclopen, hdeleted, hgerm⟩ :=
    SeamCircleReplacement.exists_actual_replacement N F hN hFN hFproper
      S.product S.subset S.proper P (S.crossings P.circle P.circle_mem)
  obtain ⟨C', hC'fin, hC'strict, hC'card, hinter⟩ :=
    strict_circle_subfamily S.finite_circles S.intersection
      (fun J hJ => (S.circles_sphere J hJ).isConnected)
      hsub hclopen P.circle_mem hdeleted
  have hC'sub : C' ⊆ S.circles := hC'strict.subset
  have hnewCross : HasCircleCrossings N F hN Q C' := by
    intro J hJC y hy
    obtain ⟨e, he, hye, hc⟩ := S.crossings J (hC'sub hJC) y hy
    have hJQ : J ⊆ Q ∩ F.space := fun x hx =>
      hinter.symm.subset (mem_sUnion.mpr ⟨J, hJC, hx⟩)
    have hyNew := copySet_mono N hJQ hy
    have hg := chart_image_germ e hye (hgerm y hyNew)
    refine ⟨e, he, hye, hc.congr ?_ (Filter.Eventually.of_forall (fun _ => Iff.rfl))⟩
    filter_upwards [hg] with z hz
    exact hz.symm
  let T : CircleState N F hN := {
    disk := Q
    parameter := q
    product := hq
    subset := hQN
    proper := hproper.trans hfix.image_eq.symm
    circles := C'
    finite_circles := hC'fin
    circles_sphere := fun J hJ => S.circles_sphere J (hC'sub hJ)
    circles_disjoint := fun J hJ L hL hJL =>
      S.circles_disjoint (hC'sub hJ) (hC'sub hL) hJL
    circles_interior := fun J hJ => S.circles_interior J (hC'sub hJ)
    intersection := hinter
    crossings := hnewCross }
  exact ⟨T, hC'strict, hC'card, hfix⟩

theorem exists_circle_free (S : CircleState N F hN) :
    ∃ T : CircleState N F hN, T.circles = ∅ ∧
      EqOn T.parameter S.parameter (stdSimplexBoundary 2) := by
  classical
  have go : ∀ n : ℕ, ∀ S : CircleState N F hN, S.circles.ncard = n →
      ∃ T : CircleState N F hN, T.circles = ∅ ∧
        EqOn T.parameter S.parameter (stdSimplexBoundary 2) := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro S hSn
      by_cases hS : S.circles = ∅
      · exact ⟨S, hS, fun _ _ => rfl⟩
      · obtain ⟨T, -, hcard, hfix⟩ := exists_step N F hN hF hFill hFN hFproper S
          (Set.nonempty_iff_ne_empty.mpr hS)
        have hcard' : T.circles.ncard < n := by simpa only [hSn] using hcard
        obtain ⟨U, hU, hUfix⟩ := ih T.circles.ncard hcard' T rfl
        exact ⟨U, hU, fun x hx => (hUfix hx).trans (hfix hx)⟩
  exact go S.circles.ncard S rfl

end CircleState

/-- All finitely many actual normal intersection circles are removed.
The output is a real embedded disk, in the same ambient manifold, with the
entire original boundary parameter fixed, and disjoint from the fixed disk.
There is no hypothesis asking for a clean cap or a disjoint repaired disk. -/
private theorem exists_disjoint_disk_of_finite_normal_circles
    (N F : Geometry.SimplicialComplex ℝ E) [Finite N.faces] [Finite F.faces]
    (hN : IsCombinatorialManifoldWithBoundary 3 N)
  (hF : IsCombinatorialManifoldWithBoundary 2 F)
  (hFill : ∀ J : Set E, IsPLSphere 1 J → J ⊆ F.space →
    Disjoint J (boundaryComplex 2 F).space →
    ∃ (R : Set E) (r : (Fin 3 → ℝ) → E),
      IsPLHomeomorphOn r (stdSimplex ℝ (Fin 3)) R ∧ R ⊆ F.space ∧
      r '' stdSimplexBoundary 2 = J ∧ Disjoint R (boundaryComplex 2 F).space)
    (hFN : F.space ⊆ N.space)
    (hFproper : F.space ∩ (boundaryComplex 3 N).space = (boundaryComplex 2 F).space)
    {Q : Set E} {b : (Fin 3 → ℝ) → E}
    (hb : IsPLHomeomorphOn b (stdSimplex ℝ (Fin 3)) Q) (hQN : Q ⊆ N.space)
    (hQproper : Q ∩ (boundaryComplex 3 N).space = b '' stdSimplexBoundary 2)
    {C : Set (Set E)} (hC : C.Finite)
    (hcircle : ∀ J ∈ C, IsPLSphere 1 J) (hdis : C.PairwiseDisjoint id)
    (hinterior : ∀ J ∈ C, Disjoint J (boundaryComplex 2 F).space)
    (hintersection : Q ∩ F.space = ⋃₀ C)
    (hcross : HasCircleCrossings N F hN Q C) :
    ∃ (Q' : Set E) (r : (Fin 3 → ℝ) → E),
      IsPLHomeomorphOn r (stdSimplex ℝ (Fin 3)) Q' ∧ Q' ⊆ N.space ∧
      EqOn r b (stdSimplexBoundary 2) ∧
      Q' ∩ (boundaryComplex 3 N).space = b '' stdSimplexBoundary 2 ∧
      Disjoint Q' F.space := by
  let S : CircleState N F hN := {
    disk := Q
    parameter := b
    product := hb
    subset := hQN
    proper := hQproper
    circles := C
    finite_circles := hC
    circles_sphere := hcircle
    circles_disjoint := hdis
    circles_interior := hinterior
    intersection := hintersection
    crossings := hcross }
  obtain ⟨T, hT, hfix⟩ := CircleState.exists_circle_free N F hN hF hFill hFN hFproper S
  refine ⟨T.disk, T.parameter, T.product, T.subset, hfix,
    T.proper.trans hfix.image_eq, disjoint_iff_inter_eq_empty.mpr ?_⟩
  simpa only [hT, sUnion_empty] using T.intersection

/-- A connected circle in a finite disjoint closed family lies in one actual
member. This supplies the component choice used by the planar disk theorem. -/
private theorem connected_subset_one_member {ι : Type*} [Fintype ι]
    (P : ι → Set E) (hclosed : ∀ i, IsClosed (P i))
    (hdis : Pairwise fun i j => Disjoint (P i) (P j))
    {J : Set E} (hJ : IsConnected J) (hJP : J ⊆ ⋃ i, P i) :
    ∃ i, J ⊆ P i := by
  classical
  obtain ⟨x, hxJ⟩ := hJ.nonempty
  obtain ⟨i, hxi⟩ := mem_iUnion.mp (hJP hxJ)
  let Rest : Set E := ⋃ j ∈ {j : ι | j ≠ i}, P j
  have hRest : IsClosed Rest :=
    (Set.toFinite {j : ι | j ≠ i}).isClosed_biUnion (fun j _ => hclosed j)
  have hcompl :
      (((↑) : (⋃ i, P i) → E) ⁻¹' P i)ᶜ =
        ((↑) : (⋃ i, P i) → E) ⁻¹' Rest := by
    ext y
    constructor
    · intro hy
      obtain ⟨j, hyj⟩ := mem_iUnion.mp y.property
      have hji : j ≠ i := by
        intro hji
        exact hy (hji ▸ hyj)
      exact mem_iUnion₂.mpr ⟨j, hji, hyj⟩
    · intro hy hyi
      obtain ⟨j, hji, hyj⟩ := mem_iUnion₂.mp hy
      exact disjoint_left.mp (hdis hji) hyj hyi
  have hclopen : IsClopen (((↑) : (⋃ i, P i) → E) ⁻¹' P i) := by
    refine ⟨(hclosed i).preimage continuous_subtype_val, ?_⟩
    rw [← isClosed_compl_iff, hcompl]
    exact hRest.preimage continuous_subtype_val
  exact ⟨i, SeamCircleSubfamily.subset_of_connected_meets_clopen hJP
    hJ.isPreconnected hclopen ⟨x, hxJ, hxi⟩⟩

/-- Raw chart crossings with a set-valued forest; triangulating that forest
is part of the producer below and is not an extra geometric premise. -/
def HasSetCircleCrossings
    (N : Geometry.SimplicialComplex ℝ E) [Finite N.faces]
    (hN : IsCombinatorialManifoldWithBoundary 3 N)
    (Q P : Set E) (C : Set (Set E)) : Prop :=
  letI := combinatorialChartedSpace (double 3 N)
    (isCombinatorialManifold_double_succ_succ N hN)
  ∀ J ∈ C, ∀ y ∈ copySet N J,
    ∃ e ∈ atlas (EuclideanSpace ℝ (Fin 3)) (double 3 N).space,
      y ∈ e.source ∧ HasPLCrossingAt (e '' (copySet N Q ∩ e.source))
        (e '' (copySet N P ∩ e.source)) (e y)

/-- Remove all actual finite normal circles against a fixed finite disjoint
disk forest at once. Every circle-filling disk is produced internally in one
of the actual fixed disks, and no old disk is changed. The entire new-disk
boundary parameter is preserved. There is no filling-kernel or already
disjoint replacement premise. -/
theorem exists_disjoint_disk_of_finite_normal_circles_against_forest
    {ι : Type*} [Fintype ι]
    (N : Geometry.SimplicialComplex ℝ E) [Finite N.faces]
    (hN : IsCombinatorialManifoldWithBoundary 3 N)
    (D : ι → Geometry.SimplicialComplex ℝ E) [∀ i, Finite (D i).faces]
    (hD : ∀ i, IsPLBall 2 (D i).space)
    (hDdis : Pairwise fun i j => Disjoint (D i).space (D j).space)
    (hDN : ∀ i, (D i).space ⊆ N.space)
    (hDproper : ∀ i, (D i).space ∩ (boundaryComplex 3 N).space =
      (boundaryComplex 2 (D i)).space)
    {Q : Set E} {b : (Fin 3 → ℝ) → E}
    (hb : IsPLHomeomorphOn b (stdSimplex ℝ (Fin 3)) Q)
    (hQN : Q ⊆ N.space)
    (hQproper : Q ∩ (boundaryComplex 3 N).space = b '' stdSimplexBoundary 2)
    (hboundary : Disjoint (b '' stdSimplexBoundary 2)
      (⋃ i, (boundaryComplex 2 (D i)).space))
    {C : Set (Set E)} (hC : C.Finite)
    (hcircle : ∀ J ∈ C, IsPLSphere 1 J)
    (hdis : C.PairwiseDisjoint id)
    (hintersection : Q ∩ (⋃ i, (D i).space) = ⋃₀ C)
    (hcross : HasSetCircleCrossings N hN Q (⋃ i, (D i).space) C) :
    ∃ (Q' : Set E) (r : (Fin 3 → ℝ) → E),
      IsPLHomeomorphOn r (stdSimplex ℝ (Fin 3)) Q' ∧ Q' ⊆ N.space ∧
      EqOn r b (stdSimplexBoundary 2) ∧
      Q' ∩ (boundaryComplex 3 N).space = b '' stdSimplexBoundary 2 ∧
      ∀ i, Disjoint Q' (D i).space := by
  classical
  obtain ⟨F, hFfin, hF, hFspace, hFboundary⟩ :=
    BingFiniteDisjointManifoldUnion.exists_finite_disjoint_manifold_union 2 D
      (fun i => (hD i).isCombinatorialManifoldWithBoundary) hDdis
  letI : Finite F.faces := hFfin.to_subtype
  have hFN : F.space ⊆ N.space := by
    intro x hx
    obtain ⟨i, hxi⟩ := mem_iUnion.mp (hFspace.subset hx)
    exact hDN i hxi
  have hFproper : F.space ∩ (boundaryComplex 3 N).space =
      (boundaryComplex 2 F).space := by
    apply Subset.antisymm
    · rintro x ⟨hxF, hxN⟩
      obtain ⟨i, hxi⟩ := mem_iUnion.mp (hFspace.subset hxF)
      exact hFboundary.symm.subset (mem_iUnion.mpr ⟨i, (hDproper i).subset ⟨hxi, hxN⟩⟩)
    · intro x hx
      obtain ⟨i, hxi⟩ := mem_iUnion.mp (hFboundary.subset hx)
      have hi := (hDproper i).symm.subset hxi
      exact ⟨hFspace.symm.subset (mem_iUnion.mpr ⟨i, hi.1⟩), hi.2⟩
  have hFill : ∀ J : Set E, IsPLSphere 1 J → J ⊆ F.space →
      Disjoint J (boundaryComplex 2 F).space →
      ∃ (R : Set E) (r : (Fin 3 → ℝ) → E),
        IsPLHomeomorphOn r (stdSimplex ℝ (Fin 3)) R ∧ R ⊆ F.space ∧
        r '' stdSimplexBoundary 2 = J ∧ Disjoint R (boundaryComplex 2 F).space := by
    intro J hJ hJF hJbd
    obtain ⟨i, hJi⟩ := connected_subset_one_member (fun i => (D i).space)
      (fun i => (isPolyhedron_space (D i)).isClosed) hDdis hJ.isConnected
      (hJF.trans hFspace.subset)
    have hJbi : Disjoint J (boundaryComplex 2 (D i)).space :=
      hJbd.mono_right (fun x hx => hFboundary.symm.subset (mem_iUnion.mpr ⟨i, hx⟩))
    obtain ⟨R, r, hr, hRi, hrim, hRbi⟩ :=
      circle_filling_in_fixed_disk (D i) (hD i) hJ hJi hJbi
    refine ⟨R, r, hr, fun x hx => hFspace.symm.subset (mem_iUnion.mpr ⟨i, hRi hx⟩),
      hrim, disjoint_left.mpr ?_⟩
    intro x hxR hxBd
    obtain ⟨j, hxj⟩ := mem_iUnion.mp (hFboundary.subset hxBd)
    by_cases hji : j = i
    · exact disjoint_left.mp hRbi hxR (hji ▸ hxj)
    · exact disjoint_left.mp (hDdis hji) (boundaryComplex_space_subset 2 (D j) hxj)
        (hRi hxR)
  have hInt : Q ∩ F.space = ⋃₀ C := by simpa only [hFspace] using hintersection
  have hInterior : ∀ J ∈ C, Disjoint J (boundaryComplex 2 F).space := by
    intro J hJC
    apply disjoint_left.mpr
    intro x hxJ hxBd
    have hxQ := (hInt.symm.subset (mem_sUnion.mpr ⟨J, hJC, hxJ⟩)).1
    have hxN := (hFproper.symm.subset hxBd).2
    exact disjoint_left.mp hboundary (hQproper.subset ⟨hxQ, hxN⟩)
      (hFboundary.subset hxBd)
  have hCross : HasCircleCrossings N F hN Q C := by
    unfold HasCircleCrossings
    rw [hFspace]
    exact hcross
  obtain ⟨Q', r, hr, hrN, hfix, hproper, havoid⟩ :=
    exists_disjoint_disk_of_finite_normal_circles N F hN hF hFill hFN hFproper
      hb hQN hQproper hC hcircle hdis hInterior hInt hCross
  exact ⟨Q', r, hr, hrN, hfix, hproper, fun i => havoid.mono_right
    (fun x hx => hFspace.symm.subset (mem_iUnion.mpr ⟨i, hx⟩))⟩

end RauzyN4.BingFiniteDiskForestElimination
end
end OriginBingFiniteDiskForestElimination
/- END BingFiniteDiskForestElimination -/


/- BEGIN BingFiniteCapCoreNeighborhood -/
section OriginBingFiniteCapCoreNeighborhood
/-!
Construct one proper ambient manifold for a whole finite cap family.

The given embedded disks may intersect each other arbitrarily. Their entire
rims are pairwise disjoint, and every disk meets the fixed closed retained
set exactly in its own rim. From these actual inputs the proof constructs
pairwise disjoint thin rim tubes, unchanged annular bands, actual inner PL
disks, and one common finite three-manifold in the complement of the retained
set. Every inner disk is proper in that same manifold.

The tubes, collars and common proper manifold are outputs. This file does
not assume their existence. Removing the intersection circles between the
resulting cores is the separate finite forest producer. The final theorem
in this file glues any such repaired cores back to the actual unchanged
annuli, preserving the original complete boundary parameters.

Local candidate only; root is the sole Mac writer and compiler.
-/

noncomputable section
open Set Topology Classical Metric
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear

namespace RauzyN4.BingFiniteCapCoreNeighborhood

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]

/-- Finite clean rim windows are produced by pairwise compact separation;
the complete other disks, not just their rims, are avoided. -/
private theorem exists_clean_disjoint_rim_windows {ι : Type*} [Fintype ι]
    (S : ι → Geometry.SimplicialComplex ℝ E) [∀ i, Finite (S i).faces]
    (hS : ∀ i, IsPLBall 2 (S i).space) {R U : Set E}
    (hU : IsOpen U) (hSU : ∀ i, (S i).space ⊆ U)
    (htrace : ∀ i, (S i).space ∩ R = (boundaryComplex 2 (S i)).space)
    (hdis : Pairwise fun i j => Disjoint (boundaryComplex 2 (S i)).space
      (boundaryComplex 2 (S j)).space) :
    ∃ V : ι → Set E, (∀ i, IsOpen (V i)) ∧
      (∀ i, (boundaryComplex 2 (S i)).space ⊆ V i) ∧
      (∀ i, V i ⊆ U) ∧ (Pairwise fun i j => Disjoint (V i) (V j)) ∧
      ∀ i j, i ≠ j → Disjoint (V i) (S j).space := by
  classical
  let C : ι → Set E := fun i => (boundaryComplex 2 (S i)).space
  have hCcompact : ∀ i, IsCompact (C i) := fun i =>
    (isPLSphere_boundaryComplex_space_of_isPLBall (S i) (hS i)).isPolyhedron.isCompact
  have hCiSj : ∀ i j, i ≠ j → Disjoint (C i) (S j).space := by
    intro i j hij
    apply disjoint_left.mpr
    intro x hxi hxj
    have hxR := ((htrace i).symm.subset hxi).2
    exact disjoint_left.mp (hdis hij) hxi ((htrace j).subset ⟨hxj, hxR⟩)
  have hsep : ∀ i j, ∃ δ : ℝ, 0 < δ ∧
      (i ≠ j → Disjoint (thickening δ (C i)) (thickening δ (C j))) := by
    intro i j
    by_cases hij : i = j
    · exact ⟨1, zero_lt_one, fun hne => (hne hij).elim⟩
    · obtain ⟨δ, hδ, hδdis⟩ := (hdis hij).exists_thickenings (hCcompact i)
        (hCcompact j).isClosed
      exact ⟨δ, hδ, fun _ => hδdis⟩
  choose δ hδ hδdis using hsep
  let Bad : ι → Set E := fun i => ⋃ j ∈ {j : ι | j ≠ i}, (S j).space
  have hBad : ∀ i, IsClosed (Bad i) := fun i =>
    (Set.toFinite {j : ι | j ≠ i}).isClosed_biUnion
      (fun j _ => (isPolyhedron_space (S j)).isClosed)
  let V : ι → Set E := fun i => (U ∩ (Bad i)ᶜ) ∩
    ⋂ j, thickening (δ i j) (C i) ∩ thickening (δ j i) (C i)
  have hV : ∀ i, IsOpen (V i) := fun i =>
    (hU.inter (hBad i).isOpen_compl).inter
      (isOpen_iInter_of_finite fun j => isOpen_thickening.inter isOpen_thickening)
  have hCV : ∀ i, C i ⊆ V i := by
    intro i x hxi
    refine ⟨⟨hSU i (boundaryComplex_space_subset 2 (S i) hxi), ?_⟩, ?_⟩
    · intro hxb
      obtain ⟨j, hji, hxj⟩ := mem_iUnion₂.mp hxb
      exact disjoint_left.mp (hCiSj i j hji.symm) hxi hxj
    · exact mem_iInter.mpr fun j =>
        ⟨self_subset_thickening (hδ i j) _ hxi, self_subset_thickening (hδ j i) _ hxi⟩
  have hVdis : Pairwise fun i j => Disjoint (V i) (V j) := by
    intro i j hij
    apply disjoint_left.mpr
    intro x hxi hxj
    exact disjoint_left.mp (hδdis i j hij)
      (mem_iInter.mp hxi.2 j).1 (mem_iInter.mp hxj.2 i).2
  refine ⟨V, hV, hCV, fun _ _ hx => hx.1.1, hVdis, ?_⟩
  intro i j hij
  exact disjoint_left.mpr fun x hxi hxj =>
    hxi.1.2 (mem_iUnion₂.mpr ⟨j, hij.symm, hxj⟩)

/-- Actual geometric output of the thin-tube and inner-disk constructors. -/
structure TubeCore (S : Geometry.SimplicialComplex ℝ E) (V : Set E) where
  tube : Geometry.SimplicialComplex ℝ E
  band : Geometry.SimplicialComplex ℝ E
  tube_finite : tube.faces.Finite
  band_finite : band.faces.Finite
  tube_manifold : IsCombinatorialManifoldWithBoundary 3 tube
  band_manifold : IsCombinatorialManifoldWithBoundary 2 band
  tube_subset : tube.space ⊆ V
  band_trace : tube.space ∩ S.space = band.space
  old_rim_interior : (boundaryComplex 2 S).space ⊆ interior tube.space
  inner_rim : Set E
  inner_circle : IsPLSphere 1 inner_rim
  rims_disjoint : Disjoint (boundaryComplex 2 S).space inner_rim
  band_boundary : (boundaryComplex 2 band).space =
    (boundaryComplex 2 S).space ∪ inner_rim
  band_proper : band.space ∩ (boundaryComplex 3 tube).space = inner_rim
  annulus_parameter : (Fin 3 → ℝ) × ℝ → E
  annulus_product : IsPLHomeomorphOn annulus_parameter
    (stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1) band.space
  core : Set E
  parameter : (Fin 3 → ℝ) → E
  product : IsPLHomeomorphOn parameter (stdSimplex ℝ (Fin 3)) core
  core_subset : core ⊆ S.space
  rim : parameter '' stdSimplexBoundary 2 = inner_rim
  core_trace : core ∩ tube.space = inner_rim
  core_avoid_old_rim : Disjoint core (boundaryComplex 2 S).space

theorem exists_tube_core (hdim : Module.finrank ℝ E = 3)
    (S : Geometry.SimplicialComplex ℝ E) [Finite S.faces]
    (hS : IsPLBall 2 S.space) {V : Set E} (hV : IsOpen V)
    (hCV : (boundaryComplex 2 S).space ⊆ V) : Nonempty (TubeCore S V) := by
  classical
  obtain ⟨N, Q, J, hNfin, hQfin, hN, hQ, hNV, htrace, hCint,
      hJ, hCJ, hQbd, hQbdN, -, phi, hphi⟩ :=
    BingDiskBoundaryTube.exists_actual_disk_boundary_tube hdim S hS hV hCV
  letI : Finite N.faces := hNfin.to_subtype
  letI : Finite Q.faces := hQfin.to_subtype
  have hQN : Q.space ⊆ N.space := htrace.symm.subset.trans inter_subset_left
  have hQS : Q.space ⊆ S.space := htrace.symm.subset.trans inter_subset_right
  have hstd : IsPLSphere 1 (stdSimplexBoundary 2) := by
    simpa only [simplexBoundary_stdVertices_space] using isPLSphere_simplexBoundary_std 1
  have hQconn : IsPreconnected Q.space := by
    rw [← hphi.image_eq]
    exact ((hstd.isConnected.prod (isConnected_Icc (show (0 : ℝ) ≤ 1 from zero_le_one))).image
      phi hphi.isPiecewiseAffineOn.continuousOn).isPreconnected
  obtain ⟨D, r, hr, hDS, hrJ, hDQ, hDC⟩ :=
    BingInnerDiskSelection.exists_inner_disk_of_boundary_band S Q hS hQ hQconn hQS
      hJ hQbd hCJ.symm
  have hDN : D ∩ N.space = J := by
    rw [← hDQ]
    apply Subset.antisymm
    · rintro x ⟨hxD, hxN⟩
      exact ⟨hxD, htrace.subset ⟨hxN, hDS hxD⟩⟩
    · rintro x ⟨hxD, hxQ⟩
      exact ⟨hxD, hQN hxQ⟩
  exact ⟨{
    tube := N, band := Q, tube_finite := hNfin, band_finite := hQfin
    tube_manifold := hN, band_manifold := hQ, tube_subset := hNV
    band_trace := htrace, old_rim_interior := hCint
    inner_rim := J, inner_circle := hJ, rims_disjoint := hCJ
    band_boundary := hQbd, band_proper := hQbdN
    annulus_parameter := phi, annulus_product := hphi
    core := D, parameter := r, product := hr, core_subset := hDS
    rim := hrJ, core_trace := hDN, core_avoid_old_rim := hDC }⟩

/-- All geometric fields below are constructed by the next theorem from the
original disks and their clean rims. No such data are an external premise. -/
structure CommonCoreFamily {ι : Type*}
    (S : ι → Geometry.SimplicialComplex ℝ E) (R U : Set E) where
  windows : ι → Set E
  windows_open : ∀ i, IsOpen (windows i)
  windows_subset : ∀ i, windows i ⊆ U
  windows_disjoint : Pairwise fun i j => Disjoint (windows i) (windows j)
  piece : ∀ i, TubeCore (S i) (windows i)
  barrier : Geometry.SimplicialComplex ℝ E
  barrier_finite : barrier.faces.Finite
  barrier_manifold : IsCombinatorialManifoldWithBoundary 3 barrier
  barrier_space : barrier.space = ⋃ i, (piece i).tube.space
  core_barrier_trace : ∀ i, (piece i).core ∩ barrier.space = (piece i).inner_rim
  ambient : Geometry.SimplicialComplex ℝ E
  ambient_finite : ambient.faces.Finite
  ambient_manifold : IsCombinatorialManifoldWithBoundary 3 ambient
  ambient_subset : ambient.space ⊆ U \ R
  ambient_barrier_trace : ambient.space ∩ barrier.space ⊆
    (boundaryComplex 3 ambient).space
  core_subset : ∀ i, (piece i).core ⊆ ambient.space
  core_proper : ∀ i, (piece i).core ∩ (boundaryComplex 3 ambient).space =
    (piece i).inner_rim
  inner_rims_disjoint : Pairwise fun i j =>
    Disjoint (piece i).inner_rim (piece j).inner_rim
  bands_disjoint : Pairwise fun i j => Disjoint (piece i).band.space (piece j).band.space
  band_retained_trace : ∀ i, (piece i).band.space ∩ R = (boundaryComplex 2 (S i)).space

/-- Whole-family properness from actual clean embedded caps. The disks need
not be pairwise disjoint and their containing open support may be identical. -/
theorem exists_common_proper_core_family {ι : Type*} [Fintype ι]
    (hdim : Module.finrank ℝ E = 3)
    (S : ι → Geometry.SimplicialComplex ℝ E) [∀ i, Finite (S i).faces]
    (hS : ∀ i, IsPLBall 2 (S i).space) {R U : Set E}
    (hR : IsClosed R) (hU : IsOpen U) (hSU : ∀ i, (S i).space ⊆ U)
    (htrace : ∀ i, (S i).space ∩ R = (boundaryComplex 2 (S i)).space)
    (hdis : Pairwise fun i j => Disjoint (boundaryComplex 2 (S i)).space
      (boundaryComplex 2 (S j)).space) :
    Nonempty (CommonCoreFamily S R U) := by
  classical
  obtain ⟨V, hV, hCV, hVU, hVdis, hVother⟩ :=
    exists_clean_disjoint_rim_windows S hS hU hSU htrace hdis
  have hT : ∀ i, Nonempty (TubeCore (S i) (V i)) :=
    fun i => exists_tube_core hdim (S i) (hS i) (hV i) (hCV i)
  let T : ∀ i, TubeCore (S i) (V i) := fun i => Classical.choice (hT i)
  letI : ∀ i, Finite (T i).tube.faces := fun i => (T i).tube_finite.to_subtype
  letI : ∀ i, Finite (T i).band.faces := fun i => (T i).band_finite.to_subtype
  have hTubeDis : Pairwise fun i j => Disjoint (T i).tube.space (T j).tube.space :=
    fun i j hij => (hVdis hij).mono (T i).tube_subset (T j).tube_subset
  obtain ⟨B, hBfin, hB, hBspace, hBboundary⟩ :=
    BingFiniteDisjointManifoldUnion.exists_finite_disjoint_manifold_union 3
      (fun i => (T i).tube) (fun i => (T i).tube_manifold) hTubeDis
  letI : Finite B.faces := hBfin.to_subtype
  have hCoreB : ∀ i, (T i).core ∩ B.space = (T i).inner_rim := by
    intro i
    apply Subset.antisymm
    · rintro x ⟨hxC, hxB⟩
      obtain ⟨j, hxj⟩ := mem_iUnion.mp (hBspace.subset hxB)
      by_cases hji : j = i
      · exact (T i).core_trace.subset ⟨hxC, hji ▸ hxj⟩
      · exact (disjoint_left.mp (hVother j i hji) ((T j).tube_subset hxj)
          ((T i).core_subset hxC)).elim
    · intro x hxJ
      have hx := (T i).core_trace.symm.subset hxJ
      exact ⟨hx.1, hBspace.symm.subset (mem_iUnion.mpr ⟨i, hx.2⟩)⟩
  let C : Set E := ⋃ i, (T i).core
  have hCcompact : IsCompact C := isCompact_iUnion fun i =>
    (show IsPLBall 2 (T i).core from ⟨(T i).parameter, (T i).product⟩).isPolyhedron.isCompact
  have hCoreC : ∀ i, (T i).core ⊆ C := fun i _ hx => mem_iUnion.mpr ⟨i, hx⟩
  have hCU : C ⊆ U \ R := by
    intro x hx
    obtain ⟨i, hxi⟩ := mem_iUnion.mp hx
    refine ⟨hSU i ((T i).core_subset hxi), ?_⟩
    intro hxR
    exact disjoint_left.mp (T i).core_avoid_old_rim hxi
      ((htrace i).subset ⟨(T i).core_subset hxi, hxR⟩)
  have hcontact : C ∩ B.space ⊆ (boundaryComplex 3 B).space := by
    rintro x ⟨hxC, hxB⟩
    obtain ⟨i, hxi⟩ := mem_iUnion.mp hxC
    have hxJ := (hCoreB i).subset ⟨hxi, hxB⟩
    have hxBd := ((T i).band_proper.symm.subset hxJ).2
    exact hBboundary.symm.subset (mem_iUnion.mpr ⟨i, hxBd⟩)
  obtain ⟨N, hNfin, hN, -, hNU, hCN, hNB, -, hCbd⟩ :=
    BingCommonProperBarrierNeighborhood.exists_common_proper_neighborhood hdim B hB
      hCcompact (hU.sdiff hR) hCU hcontact
  letI : Finite N.faces := hNfin.to_subtype
  have hproper : ∀ i, (T i).core ∩ (boundaryComplex 3 N).space = (T i).inner_rim :=
    BingCommonProperBarrierNeighborhood.family_proper_of_common_trace N B
      (fun i => (T i).core) (fun i => (T i).inner_rim) hCoreC hCbd hCoreB
  have hJtube : ∀ i, (T i).inner_rim ⊆ (T i).tube.space :=
    fun i => (T i).core_trace.symm.subset.trans inter_subset_right
  have hBandTube : ∀ i, (T i).band.space ⊆ (T i).tube.space :=
    fun i => (T i).band_trace.symm.subset.trans inter_subset_left
  have hBandR : ∀ i, (T i).band.space ∩ R = (boundaryComplex 2 (S i)).space := by
    intro i
    apply Subset.antisymm
    · rintro x ⟨hxBand, hxR⟩
      exact (htrace i).subset ⟨((T i).band_trace.symm.subset hxBand).2, hxR⟩
    · intro x hx
      have hxS := ((htrace i).symm.subset hx).1
      exact ⟨(T i).band_trace.subset ⟨interior_subset ((T i).old_rim_interior hx), hxS⟩,
        ((htrace i).symm.subset hx).2⟩
  exact ⟨{
    windows := V, windows_open := hV, windows_subset := hVU, windows_disjoint := hVdis
    piece := T, barrier := B, barrier_finite := hBfin, barrier_manifold := hB
    barrier_space := hBspace, core_barrier_trace := hCoreB
    ambient := N, ambient_finite := hNfin, ambient_manifold := hN
    ambient_subset := hNU, ambient_barrier_trace := hNB
    core_subset := fun i => (hCoreC i).trans hCN, core_proper := hproper
    inner_rims_disjoint := fun i j hij => (hTubeDis hij).mono (hJtube i) (hJtube j)
    bands_disjoint := fun i j hij => (hTubeDis hij).mono (hBandTube i) (hBandTube j)
    band_retained_trace := hBandR }⟩

/-- Glue simultaneously repaired proper cores back to the actual old bands.
The resulting complete disks are pairwise disjoint, meet the retained set
exactly on their respective old rims, and have the prescribed pointwise
boundary parameters. Only the already repaired cores are inputs here; their
common collars and the obstruction-free attachment geometry were produced
by `exists_common_proper_core_family` above. -/
theorem CommonCoreFamily.reassemble
    {ι : Type*} (S : ι → Geometry.SimplicialComplex ℝ E)
    {R U : Set E} (D : CommonCoreFamily S R U)
    (gamma : ι → (Fin 3 → ℝ) → E)
    (hgamma : ∀ i, IsPLHomeomorphOn (gamma i) (stdSimplexBoundary 2)
      (boundaryComplex 2 (S i)).space)
    (Q : ι → Set E) (r : ι → (Fin 3 → ℝ) → E)
    (hr : ∀ i, IsPLHomeomorphOn (r i) (stdSimplex ℝ (Fin 3)) (Q i))
    (hQN : ∀ i, Q i ⊆ D.ambient.space)
    (hproper : ∀ i, Q i ∩ (boundaryComplex 3 D.ambient).space =
      r i '' stdSimplexBoundary 2)
    (hfix : ∀ i, EqOn (r i) (D.piece i).parameter (stdSimplexBoundary 2))
    (hdis : Pairwise fun i j => Disjoint (Q i) (Q j)) :
    ∃ (F : ι → Set E) (p : ι → (Fin 3 → ℝ) → E),
      (∀ i, IsPLHomeomorphOn (p i) (stdSimplex ℝ (Fin 3)) (F i)) ∧
      (∀ i, F i ⊆ U) ∧ (∀ i, EqOn (p i) (gamma i) (stdSimplexBoundary 2)) ∧
      (∀ i, F i ∩ R = (boundaryComplex 2 (S i)).space) ∧
      (Pairwise fun i j => Disjoint (F i) (F j)) ∧
      ∀ i, F i = Q i ∪ (D.piece i).band.space := by
  classical
  letI : ∀ i, Finite (D.piece i).band.faces :=
    fun i => (D.piece i).band_finite.to_subtype
  have hrim : ∀ i, r i '' stdSimplexBoundary 2 = (D.piece i).inner_rim :=
    fun i => (hfix i).image_eq.trans (D.piece i).rim
  have hBandB : ∀ i, (D.piece i).band.space ⊆ D.barrier.space := by
    intro i x hx
    exact D.barrier_space.symm.subset (mem_iUnion.mpr
      ⟨i, ((D.piece i).band_trace.symm.subset hx).1⟩)
  have hJBand : ∀ i, (D.piece i).inner_rim ⊆ (D.piece i).band.space :=
    fun i => (D.piece i).band_proper.symm.subset.trans inter_subset_left
  have hQB : ∀ i, Q i ∩ D.barrier.space = (D.piece i).inner_rim := by
    intro i
    apply Subset.antisymm
    · rintro x ⟨hxQ, hxB⟩
      exact (hrim i).subset ((hproper i).subset
        ⟨hxQ, D.ambient_barrier_trace ⟨hQN i hxQ, hxB⟩⟩)
    · intro x hxJ
      obtain ⟨t, ht, htx⟩ := (hrim i).symm.subset hxJ
      exact ⟨htx ▸ (hr i).bijOn.mapsTo ht.1, hBandB i (hJBand i hxJ)⟩
  have hBandQ : ∀ i, (D.piece i).band.space ∩ Q i = (D.piece i).inner_rim := by
    intro i
    apply Subset.antisymm
    · rintro x ⟨hxBand, hxQ⟩
      exact (hQB i).subset ⟨hxQ, hBandB i hxBand⟩
    · intro x hxJ
      exact ⟨hJBand i hxJ, ((hQB i).symm.subset hxJ).1⟩
  have hcap : ∀ i, ∃ p : (Fin 3 → ℝ) → E,
      IsPLHomeomorphOn p (stdSimplex ℝ (Fin 3)) (Q i ∪ (D.piece i).band.space) ∧
      EqOn p (gamma i) (stdSimplexBoundary 2) := by
    intro i
    obtain ⟨q, hq, hqC⟩ := BingCleanCollarRepair.exists_disk_union_of_annulus_boundary
      (D.piece i).band (D.piece i).annulus_product (D.piece i).inner_circle
      (D.piece i).rims_disjoint (D.piece i).band_boundary (hr i) (hrim i) (hBandQ i)
    exact MarkedBoundaryDiskAttachment.reparametrize_disk_boundary hq (hgamma i) hqC
  choose p hp hpfix using hcap
  let F : ι → Set E := fun i => Q i ∪ (D.piece i).band.space
  have hFU : ∀ i, F i ⊆ U := by
    intro i x hx
    rcases hx with hxQ | hxBand
    · exact (D.ambient_subset (hQN i hxQ)).1
    · exact D.windows_subset i ((D.piece i).tube_subset
        (((D.piece i).band_trace.symm.subset hxBand).1))
  have hFR : ∀ i, F i ∩ R = (boundaryComplex 2 (S i)).space := by
    intro i
    apply Subset.antisymm
    · rintro x ⟨hxQ | hxBand, hxR⟩
      · exact ((D.ambient_subset (hQN i hxQ)).2 hxR).elim
      · exact (D.band_retained_trace i).subset ⟨hxBand, hxR⟩
    · intro x hx
      have hi := (D.band_retained_trace i).symm.subset hx
      exact ⟨Or.inr hi.1, hi.2⟩
  have hFdis : Pairwise fun i j => Disjoint (F i) (F j) := by
    intro i j hij
    apply disjoint_left.mpr
    rintro x (hxi | hxi) (hxj | hxj)
    · exact disjoint_left.mp (hdis hij) hxi hxj
    · exact disjoint_left.mp (D.bands_disjoint hij)
        (hJBand i ((hQB i).subset ⟨hxi, hBandB j hxj⟩)) hxj
    · exact disjoint_left.mp (D.bands_disjoint hij) hxi
        (hJBand j ((hQB j).subset ⟨hxj, hBandB i hxi⟩))
    · exact disjoint_left.mp (D.bands_disjoint hij) hxi hxj
  exact ⟨F, p, hp, hFU, hpfix, hFR, hFdis, fun _ => rfl⟩

end RauzyN4.BingFiniteCapCoreNeighborhood
end
end OriginBingFiniteCapCoreNeighborhood
/- END BingFiniteCapCoreNeighborhood -/


/- BEGIN BingClosedIntersectionCircles -/
section OriginBingClosedIntersectionCircles
/-!
The complete finite circle family of an actual interior PL surface crossing.

The only geometric inputs are the two finite embedded surface complexes,
avoidance of both intrinsic boundaries, and a raw PL crossing at every
point of their actual intersection. The local one-dimensional models,
finite closed intersection manifold and all of its circle components are
constructed in the proof. No circle family or one-manifold certificate is
an input. Empty intersection is allowed.

The local model argument is copied from the accepted
TwoEndpointIntersectionRecognition proof, with no endpoint case or
endpoint subdivision. The component recognition is the accepted
BingDiskSurfaceGeneralPosition argument, generalized from its planar
source to the present finite-dimensional inner-product space.

Local candidate; root is the sole compiler and Mac writer.
-/

noncomputable section
open Set Topology Classical
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear

namespace RauzyN4.BingClosedIntersectionCircles

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4500000

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
local instance : DecidableEq E := Classical.decEq _

private structure LocalModel (S : Set E) (x : E) where
  complex : Geometry.SimplicialComplex ℝ E
  finite : complex.faces.Finite
  ball : IsPLBall 1 complex.space
  vertex : ({x} : Finset E) ∈ complex.faces
  neighborhood : Set E
  isOpen : IsOpen neighborhood
  mem : x ∈ neighborhood
  germ : ∀ z ∈ neighborhood, z ∈ S ↔ z ∈ complex.space
  interior : x ∉ (boundaryComplex 1 complex).space

private theorem interior_model {A B : Set E} {x : E}
    (hx : x ∈ A ∩ B) (hcross : HasPLTwoSidedCrossingAt A B x) :
    Nonempty (LocalModel (A ∩ B) x) := by
  obtain ⟨U, V, h, L, hU, hV, hxU, hh, hhx, hnear⟩ :=
    hcross.exists_linearEquiv_normalForm
  let g : E → ℝ × ℝ × ℝ := L ∘ h
  have hg : IsPLHomeomorphOn g U (L '' V) :=
    hh.trans (isPLHomeomorphOn_linearEquiv L hV)
  have hLV : IsOpen (L '' V) := L.toContinuousLinearEquiv.toHomeomorph.isOpenMap V hV
  have hnb : {z | z ∈ U ∧ (z ∈ A ↔ (g z).2.2 = 0) ∧
      (z ∈ B ↔ (g z).2.1 = 0)} ∈ 𝓝 x := by
    filter_upwards [hU.mem_nhds hxU, hnear] with z hzU hz
    exact ⟨hzU, hz⟩
  obtain ⟨N, hNsub, hNopen, hxN⟩ := _root_.mem_nhds_iff.mp hnb
  have hNU : N ⊆ U := fun _ hz => (hNsub hz).1
  have hgNopen : IsOpen (g '' N) := hg.isOpen_image_of_isOpen hLV hNopen hNU
  have hgN : IsPLHomeomorphOn g N (g '' N) := hg.restrict_isOpen hNopen hNU hgNopen
  have hgx : g x = 0 := by change L (h x) = 0; rw [hhx, map_zero]
  let u : ℝ × ℝ × ℝ := (1, 0, 0)
  have hu : u ≠ 0 := by intro he; have := congrArg Prod.fst he; norm_num [u] at this
  have hray : ∀ z ∈ N, z ∈ A ∩ B ↔ z ∈ (univ : Set E) ∧
      ∃ t : ℝ, (False → 0 ≤ t) ∧ g z = t • u := by
    intro z hz
    have ha := (hNsub hz).2.1
    have hb := (hNsub hz).2.2
    constructor
    · intro hzAB
      refine ⟨mem_univ _, (g z).1, False.elim, ?_⟩
      simp only [u, Prod.smul_mk, smul_eq_mul, mul_one, mul_zero]
      exact Prod.ext rfl (Prod.ext (hb.mp hzAB.2) (ha.mp hzAB.1))
    · rintro ⟨-, t, -, hzt⟩
      have ha0 : (g z).2.2 = 0 := by
        simpa only [u, Prod.smul_mk, smul_eq_mul, mul_zero] using
          congrArg (fun w : ℝ × ℝ × ℝ => w.2.2) hzt
      have hb0 : (g z).2.1 = 0 := by
        simpa only [u, Prod.smul_mk, smul_eq_mul, mul_zero] using
          congrArg (fun w : ℝ × ℝ × ℝ => w.2.1) hzt
      exact ⟨ha.mpr ha0, hb.mpr hb0⟩
  obtain ⟨H, N', hHfin, hHball, hxH, hN'open, hxN', -, hlocal, -, hboundary⟩ :=
    exists_isPLBall_one_local_model_of_ray_germ False hu hNopen hxN hgx
      (by simpa only [inter_univ] using hgN)
      (by simpa only [inter_univ] using hgNopen) hx hray
  exact ⟨{
    complex := H, finite := hHfin, ball := hHball, vertex := hxH
    neighborhood := N', isOpen := hN'open, mem := hxN', germ := hlocal
    interior := fun hbd => (hboundary.mp hbd).elim }⟩

/-- Produce the actual complete intersection as a finite closed
one-manifold, with its empty intrinsic boundary proved internally. -/
theorem exists_closed_intersection_complex
    (K L : Geometry.SimplicialComplex ℝ E) [Finite K.faces] [Finite L.faces]
    (hK : IsCombinatorialManifoldWithBoundary 2 K)
    (hL : IsCombinatorialManifoldWithBoundary 2 L)
    (hboundary : Disjoint (K.space ∩ L.space)
      ((boundaryComplex 2 K).space ∪ (boundaryComplex 2 L).space))
    (hcross : ∀ x ∈ K.space ∩ L.space, HasPLCrossingAt K.space L.space x) :
    ∃ G : Geometry.SimplicialComplex ℝ E, G.faces.Finite ∧
      G.space = K.space ∩ L.space ∧ IsCombinatorialManifold 1 G ∧
      (boundaryComplex 1 G).space = ∅ := by
  have hmodel : ∀ x ∈ K.space ∩ L.space, Nonempty (LocalModel (K.space ∩ L.space) x) := by
    intro x hx
    have hxKB : x ∉ (boundaryComplex 2 K).space :=
      fun hb => disjoint_left.mp hboundary hx (Or.inl hb)
    have hxLB : x ∉ (boundaryComplex 2 L).space :=
      fun hb => disjoint_left.mp hboundary hx (Or.inr hb)
    exact interior_model hx
      (InteriorSurfaceCrossing.has_two_sided_crossing K L hK hL hx.1 hx.2 hxKB hxLB
        (hcross x hx))
  obtain ⟨G, hGfin, hGs⟩ :=
    ((isPolyhedron_space K).inter (isPolyhedron_space L)).exists_simplicialComplex
  letI : Finite G.faces := hGfin.to_subtype
  have hcard : ∀ s ∈ G.faces, s.card ≤ 2 := by
    intro s hs
    apply card_le_two_of_locally_injOn_into_line (F := ℝ) G (fun x hx => ?_) hs
    obtain ⟨M⟩ := hmodel x (hGs.subset hx)
    letI : Finite M.complex.faces := M.finite.to_subtype
    obtain ⟨f, hf⟩ := exists_isPLHomeomorphOn_Icc_of_isPLBall_one M.ball
    let T := G.space ∩ M.complex.space
    have hT : IsPolyhedron T := (isPolyhedron_space G).inter (isPolyhedron_space M.complex)
    have hTnhds : T ∈ 𝓝[G.space] x := by
      refine mem_nhdsWithin_iff_exists_mem_nhds_inter.mpr
        ⟨M.neighborhood, M.isOpen.mem_nhds M.mem, ?_⟩
      intro z hz
      exact ⟨hz.2, (M.germ z hz.1).mp (hGs.subset hz.2)⟩
    refine ⟨Function.invFunOn f (Icc (0 : ℝ) 1), ⊤, T, by simp, hTnhds,
      hf.symm.isPiecewiseAffineOn.mono_of_isPolyhedron hT inter_subset_right,
      hf.symm.bijOn.injOn.mono inter_subset_right, ?_⟩
    exact fun _ _ _ => Submodule.mem_top
  have hevent (x : E) (M : LocalModel (K.space ∩ L.space) x) :
      ∀ᶠ z in 𝓝 x, z ∈ G.space ↔ z ∈ M.complex.space := by
    filter_upwards [M.isOpen.mem_nhds M.mem] with z hz
    rw [hGs]
    exact M.germ z hz
  have hGman : IsCombinatorialManifoldWithBoundary 1 G := by
    apply isCombinatorialManifoldWithBoundary_one_of_locally_eq G hcard
    intro x hx
    obtain ⟨M⟩ := hmodel x (hGs.subset hx)
    letI : Finite M.complex.faces := M.finite.to_subtype
    exact ⟨M.complex, M.finite, M.ball.isCombinatorialManifoldWithBoundary,
      (M.germ x M.mem).mp (hGs.subset hx), hevent x M⟩
  have hGboundary : (boundaryComplex 1 G).space = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro x hxB
    have hx : x ∈ G.space := boundaryComplex_space_subset 1 G hxB
    obtain ⟨M⟩ := hmodel x (hGs.subset hx)
    letI : Finite M.complex.faces := M.finite.to_subtype
    have hxG : ({x} : Finset E) ∈ G.faces :=
      ((mem_boundaryComplex_one_space_iff G hcard).mp hxB).1
    exact M.interior ((mem_boundaryComplex_one_space_iff_of_eventually_eq G M.complex
      hcard M.ball.isCombinatorialManifoldWithBoundary hxG M.vertex (hevent x M)).mp hxB)
  have hGclosed : IsCombinatorialManifold 1 G := by
    apply (isCombinatorialManifold_one_iff G).mpr
    refine ⟨hcard, fun x hx => ?_⟩
    rcases ((isCombinatorialManifoldWithBoundary_one_iff G).mp hGman).2 x hx with hOne | hTwo
    · have hxB : x ∈ (boundaryComplex 1 G).space :=
        (mem_boundaryComplex_one_space_iff G hcard).mpr ⟨hx, hOne⟩
      exact (Set.notMem_empty x (hGboundary ▸ hxB)).elim
    · exact hTwo
  exact ⟨G, hGfin, hGs, hGclosed, hGboundary⟩

private theorem circle_of_closed_graph_component
    (G : Geometry.SimplicialComplex ℝ E) [Finite G.faces]
    (hG : IsCombinatorialManifold 1 G)
    (c : (SimplicialComplex.edgeGraph G).ConnectedComponent) :
    IsPLSphere 1 (graphComponentComplex G c).space := by
  classical
  letI : Finite (graphComponentComplex G c).faces :=
    (graphComponentComplex_faces_finite G c).to_subtype
  apply isPLSphere_one_of_edgeGraph_connected _ ?_
    (edgeGraph_graphComponentComplex_connected G c)
  apply (isCombinatorialManifold_one_iff _).mpr
  refine ⟨fun s hs => hG.card_le G hs.1, fun x hx => ?_⟩
  let v : (graphComponentComplex G c).vertices := ⟨x, hx⟩
  let w : c.supp := (graphComponentVertexEquiv G c).symm v
  have hvw : graphComponentVertex G c w = v :=
    (graphComponentVertexEquiv G c).apply_symm_apply v
  have hdegree : ((SimplicialComplex.edgeGraph G).neighborSet w.1).ncard = 2 := by
    rw [SimplicialComplex.ncard_neighborSet_edgeGraph]
    exact Set.ncard_eq_two.mpr ((isCombinatorialManifold_one_iff G).mp hG |>.2 w.1 w.1.2)
  have htransfer :
      ((SimplicialComplex.edgeGraph (graphComponentComplex G c)).neighborSet v).ncard =
        ((SimplicialComplex.edgeGraph G).neighborSet w.1).ncard := by
    rw [← hvw]
    exact graphComponentEdgeGraph_neighborSet_ncard G c w
  rw [← htransfer, SimplicialComplex.ncard_neighborSet_edgeGraph] at hdegree
  exact Set.ncard_eq_two.mp hdegree

/-- The complete finite family of actual PL circles in the intersection of
two finite surface interiors. The indexing and the circles are outputs. -/
theorem exists_finite_circle_family
    (K L : Geometry.SimplicialComplex ℝ E) [Finite K.faces] [Finite L.faces]
    (hK : IsCombinatorialManifoldWithBoundary 2 K)
    (hL : IsCombinatorialManifoldWithBoundary 2 L)
    (hboundary : Disjoint (K.space ∩ L.space)
      ((boundaryComplex 2 K).space ∪ (boundaryComplex 2 L).space))
    (hcross : ∀ x ∈ K.space ∩ L.space, HasPLCrossingAt K.space L.space x) :
    ∃ (n : ℕ) (J : Fin n → Set E), (∀ i, IsPLSphere 1 (J i)) ∧
      (Pairwise fun i j => Disjoint (J i) (J j)) ∧
      K.space ∩ L.space = ⋃ i, J i := by
  classical
  obtain ⟨G, hGfin, hGspace, hG, -⟩ :=
    exists_closed_intersection_complex K L hK hL hboundary hcross
  letI : Finite G.faces := hGfin.to_subtype
  letI : Finite G.vertices := (SimplicialComplex.finite_vertices G).to_subtype
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin
    (SimplicialComplex.edgeGraph G).ConnectedComponent
  let J : Fin n → Set E := fun i => (graphComponentComplex G (e.symm i)).space
  have hJ : ∀ i, IsPLSphere 1 (J i) :=
    fun i => circle_of_closed_graph_component G hG (e.symm i)
  have hJdis : Pairwise fun i j => Disjoint (J i) (J j) := by
    intro i j hij
    exact pairwise_disjoint_graphComponentComplex_space G
      (fun heq => hij (e.symm.injective heq))
  refine ⟨n, J, hJ, hJdis, ?_⟩
  rw [← hGspace, space_eq_iUnion_graphComponentComplex G]
  exact e.symm.surjective.iUnion_comp
    (fun c => (graphComponentComplex G c).space) |>.symm

end RauzyN4.BingClosedIntersectionCircles
end
end OriginBingClosedIntersectionCircles
/- END BingClosedIntersectionCircles -/


/- BEGIN BingProperDiskForestPosition -/
section OriginBingProperDiskForestPosition
/-!
Actual relative general position and finite disk-forest avoidance.
The caller supplies only actual proper embedded disks and disjoint rims.
The coordinate ball, relative perturbation, finite normal circles, chart
crossings, and successive geometric replacements are produced internally.
-/

noncomputable section
open Set Topology Classical Filter
open scoped Manifold
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear

namespace RauzyN4.BingProperDiskForestPosition

open AnnularDoubleModel SeamPatchOpenRegion CopySetTopology

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 7000000

private abbrev E3 := EuclideanSpace ℝ (Fin 3)
local instance : DecidableEq E3 := Classical.decEq _

-- Short transport proof using only already accepted general-position and
-- PL-homeomorphism topology objects. No new vendor dependency is imported.
private theorem crossing_pullback_open
    {A B A' B' : Set E3} {x : E3} (e : OpenPartialHomeomorph E3 E3)
    (he : IsPiecewiseAffineOn e e.source)
    (heInv : IsPiecewiseAffineOn e.symm e.target) (hx : x ∈ e.source)
    (hcross : HasPLCrossingAt A' B' (e x))
    (hA : ∀ᶠ z in 𝓝 x, z ∈ A ↔ e z ∈ A')
    (hB : ∀ᶠ z in 𝓝 x, z ∈ B ↔ e z ∈ B') : HasPLCrossingAt A B x := by
  have hback := hcross.image_openPartialHomeomorph e.symm heInv (e.map_source hx)
  rw [e.left_inv hx] at hback
  apply hback.congr
  · filter_upwards [e.open_source.mem_nhds hx, hA] with z hz hza
    rw [e.symm.image_source_inter_eq']
    change (z ∈ e.source ∧ e z ∈ A') ↔ z ∈ A
    simpa only [hz, true_and] using hza.symm
  · filter_upwards [e.open_source.mem_nhds hx, hB] with z hz hzb
    rw [e.symm.image_source_inter_eq']
    change (z ∈ e.source ∧ e z ∈ B') ↔ z ∈ B
    simpa only [hz, true_and] using hzb.symm

private theorem crossing_pullback
    {A B A' B' P Q : Set E3} {x : E3} {f : E3 → E3}
    (hf : IsPLHomeomorphOn f P Q) (hx : P ∈ 𝓝 x)
    (hA : f '' (P ∩ A) = Q ∩ A') (hB : f '' (P ∩ B) = Q ∩ B')
    (hcross : HasPLCrossingAt A' B' (f x)) : HasPLCrossingAt A B x := by
  let e : OpenPartialHomeomorph E3 E3 :=
    { toFun := f
      invFun := Function.invFunOn f P
      source := interior P
      target := interior Q
      map_source' := fun z hz => hf.image_interior rfl ▸ mem_image_of_mem f hz
      map_target' := fun z hz => hf.symm.image_interior rfl ▸
        mem_image_of_mem (Function.invFunOn f P) hz
      left_inv' := fun z hz => hf.bijOn.invOn_invFunOn.1 (interior_subset hz)
      right_inv' := fun z hz => hf.bijOn.invOn_invFunOn.2 (interior_subset hz)
      open_source := isOpen_interior
      open_target := isOpen_interior
      continuousOn_toFun := hf.isPiecewiseAffineOn.continuousOn.mono interior_subset
      continuousOn_invFun := hf.isPiecewiseAffineOn_invFunOn.continuousOn.mono interior_subset }
  have he : IsPiecewiseAffineOn e e.source := by
    change IsPiecewiseAffineOn f (interior P)
    simpa only [inter_eq_right.mpr interior_subset] using
      hf.isPiecewiseAffineOn.inter_of_isOpen (O := interior P) isOpen_interior
  have heInv : IsPiecewiseAffineOn e.symm e.target := by
    change IsPiecewiseAffineOn (Function.invFunOn f P) (interior Q)
    simpa only [inter_eq_right.mpr interior_subset] using
      hf.isPiecewiseAffineOn_invFunOn.inter_of_isOpen (O := interior Q) isOpen_interior
  have hmem {C D : Set E3} (himage : f '' (P ∩ C) = Q ∩ D) {z : E3}
      (hz : z ∈ P) : z ∈ C ↔ f z ∈ D := by
    constructor
    · intro hzc
      exact (himage.subset (mem_image_of_mem f ⟨hz, hzc⟩)).2
    · intro hzD
      obtain ⟨w, ⟨hwP, hwC⟩, hfw⟩ :=
        himage.symm.subset ⟨hf.bijOn.mapsTo hz, hzD⟩
      exact hf.bijOn.injOn hwP hz hfw ▸ hwC
  apply crossing_pullback_open e he heInv (mem_interior_iff_mem_nhds.mpr hx) hcross
  · filter_upwards [hx] with z hz
    exact hmem hA hz
  · filter_upwards [hx] with z hz
    exact hmem hB hz

/-- An arbitrary proper disk is moved, with its complete parameterized rim
fixed, to actual finite normal circle position against a proper surface.
The intersection family and crossings in the literal closed-double atlas
are conclusions of the construction. -/
theorem exists_finite_normal_circle_position
    (K F : Geometry.SimplicialComplex ℝ E3) [Finite K.faces] [Finite F.faces]
    (hK : IsCombinatorialManifoldWithBoundary 3 K)
    (hF : IsCombinatorialManifoldWithBoundary 2 F) (hFK : F.space ⊆ K.space)
    (hFproper : F.space ∩ (boundaryComplex 3 K).space = (boundaryComplex 2 F).space)
    {Q : Set E3} {q : (Fin 3 → ℝ) → E3}
    (hq : IsPLHomeomorphOn q (stdSimplex ℝ (Fin 3)) Q) (hQK : Q ⊆ K.space)
    (hQproper : Q ∩ (boundaryComplex 3 K).space = q '' stdSimplexBoundary 2)
    (hboundary : Disjoint (q '' stdSimplexBoundary 2) (boundaryComplex 2 F).space) :
    ∃ (Q' : Set E3) (r : (Fin 3 → ℝ) → E3) (C : Set (Set E3)),
      IsPLHomeomorphOn r (stdSimplex ℝ (Fin 3)) Q' ∧ Q' ⊆ K.space ∧
      EqOn r q (stdSimplexBoundary 2) ∧
      Q' ∩ (boundaryComplex 3 K).space = q '' stdSimplexBoundary 2 ∧
      C.Finite ∧ (∀ J ∈ C, IsPLSphere 1 J) ∧ C.PairwiseDisjoint id ∧
      Q' ∩ F.space = ⋃₀ C ∧
      BingFiniteDiskForestElimination.HasSetCircleCrossings K hK Q' F.space C := by
  classical
  obtain ⟨T, u, I, hu, hufix, hr, hnewK, hfix, hnewproper,
    hIfin, hIactual, hIcoord, hcoord⟩ :=
    DiskSeamInteriorPosition.exists_actual_relative_disk K F hK hF hFK hq hQK hQproper
  letI : Finite T.neighborhood.faces := T.neighborhood_finite.to_subtype
  have hnewN : u '' Q ⊆ T.neighborhood.space := by
    rintro x ⟨a, ha, rfl⟩
    exact hu.bijOn.mapsTo (T.disk_subset ha)
  have hnotK (x : E3) (hx : x ∈ (u '' Q) ∩ F.space) :
      x ∉ (boundaryComplex 3 K).space := by
    intro hxB
    exact disjoint_left.mp hboundary (hnewproper.subset ⟨hx.1, hxB⟩)
      (hFproper.subset ⟨hx.2, hxB⟩)
  have hnotN (x : E3) (hx : x ∈ (u '' Q) ∩ F.space) :
      x ∉ (boundaryComplex 3 T.neighborhood).space := by
    intro hxB
    obtain ⟨a, ha, hax⟩ := hx.1
    have hxa : x = a := hu.bijOn.injOn (hnewN hx.1) (T.disk_subset ha)
      (by simpa only [id_eq] using (hufix hxB).trans hax.symm)
    have haB : a ∈ (boundaryComplex 3 T.neighborhood).space := hxa ▸ hxB
    exact hnotK x hx (hxa.symm ▸ (T.boundary_germ a ha).mp haB)
  have hNint (x : E3) (hx : x ∈ (u '' Q) ∩ F.space) :
      x ∈ interior T.neighborhood.space := by
    by_contra hn
    apply hnotN x hx
    rw [← frontier_space_eq_boundaryComplex_space
      T.neighborhood_ball.isCombinatorialManifoldWithBoundary]
    exact ⟨subset_closure (hnewN hx.1), hn⟩
  have hMInt (x : E3) (hx : x ∈ (u '' Q) ∩ F.space) :
      T.chart x ∈ interior T.model := by
    rw [← T.chart_pl.image_interior rfl]
    exact mem_image_of_mem T.chart (hNint x hx)
  have hCCross (x : E3) (hx : x ∈ (u '' Q) ∩ F.space) :
      HasPLCrossingAt (T.chart '' (u '' Q)) T.modelSeam.space (T.chart x) :=
    hcoord (T.chart x) (hIactual.symm.subset (mem_image_of_mem T.chart hx))
      (fun h => h.2 (hMInt x hx))
  have hnewModel : T.chart '' (u '' Q) ⊆ T.model := by
    rintro x ⟨y, hy, rfl⟩
    exact T.chart_pl.bijOn.mapsTo (hnewN hy)
  have hseamModel : T.modelSeam.space ⊆ T.model := by
    rw [T.modelSeam_space]
    rintro x ⟨y, hy, rfl⟩
    exact T.chart_pl.bijOn.mapsTo (T.trace_eq.symm.subset hy).1
  have hCross (x : E3) (hx : x ∈ (u '' Q) ∩ F.space) :
      HasPLCrossingAt (u '' Q) F.space x := by
    apply crossing_pullback T.chart_pl (mem_interior_iff_mem_nhds.mp (hNint x hx))
      (A' := T.chart '' (u '' Q)) (B' := T.modelSeam.space)
    · rw [inter_eq_right.mpr hnewN, inter_eq_right.mpr hnewModel]
    · rw [T.trace_eq, ← T.modelSeam_space, inter_eq_right.mpr hseamModel]
    · exact hCCross x hx
  obtain ⟨A, hAfin, hAspace⟩ :=
    (show IsPLBall 2 (u '' Q) from ⟨u ∘ q, hr⟩).isPolyhedron.exists_simplicialComplex
  letI : Finite A.faces := hAfin.to_subtype
  have hrA : IsPLHomeomorphOn (u ∘ q) (stdSimplex ℝ (Fin 3)) A.space := by
    rw [hAspace]
    exact hr
  have hrim : (u ∘ q) '' stdSimplexBoundary 2 = q '' stdSimplexBoundary 2 :=
    EqOn.image_eq hfix
  have hAbd : (boundaryComplex 2 A).space = q '' stdSimplexBoundary 2 :=
    hrA.image_stdSimplexBoundary_eq_boundaryComplex A rfl |>.symm.trans hrim
  have havoid : Disjoint (A.space ∩ F.space)
      ((boundaryComplex 2 A).space ∪ (boundaryComplex 2 F).space) := by
    apply disjoint_left.mpr
    rintro x ⟨hxA, hxF⟩ (hxAB | hxFB)
    · have hxKB := (hQproper.symm.subset (hAbd.subset hxAB)).2
      exact hnotK x ⟨hAspace.subset hxA, hxF⟩ hxKB
    · have hxKB := (hFproper.symm.subset hxFB).2
      exact hnotK x ⟨hAspace.subset hxA, hxF⟩ hxKB
  obtain ⟨n, J, hJ, hJdis, hJcover⟩ :=
    BingClosedIntersectionCircles.exists_finite_circle_family A F
      (show IsPLBall 2 A.space from ⟨u ∘ q, hrA⟩).isCombinatorialManifoldWithBoundary
      hF havoid (by simpa only [hAspace] using hCross)
  let C : Set (Set E3) := range J
  have hcover : (u '' Q) ∩ F.space = ⋃₀ C := by
    simpa only [hAspace, C, sUnion_range] using hJcover
  have hCdis : C.PairwiseDisjoint id := by
    rintro X ⟨i, rfl⟩ Y ⟨j, rfl⟩ hij
    exact hJdis (fun he => hij (congrArg J he))
  refine ⟨u '' Q, u ∘ q, C, hr, hnewK, hfix, hnewproper,
    finite_range J, ?_, hCdis, hcover, ?_⟩
  · rintro X ⟨i, rfl⟩
    exact hJ i
  · letI := combinatorialChartedSpace (double 3 K)
      (isCombinatorialManifold_double_succ_succ K hK)
    intro X hXC y hy
    obtain ⟨x, hxX, hxy⟩ := hy
    have hx : x ∈ (u '' Q) ∩ F.space :=
      hcover.symm.subset (mem_sUnion.mpr ⟨X, hXC, hxX⟩)
    exact CoordinateAtlasCrossing.from_actual_coordinates K F hK hFK T hnewN
      (hnewN hx.1) (hMInt x hx) (hCCross x hx) y hxy.symm

/-- Avoid an arbitrary finite disjoint proper disk forest without assuming
general position, intersection circles, charts, or a replacement disk.
All old disks remain fixed, and the entire new rim parameter is preserved. -/
theorem exists_disjoint_disk
    {ι : Type*} [Fintype ι]
    (K : Geometry.SimplicialComplex ℝ E3) [Finite K.faces]
    (hK : IsCombinatorialManifoldWithBoundary 3 K)
    (P : ι → Set E3) (p : ι → (Fin 3 → ℝ) → E3)
    (hp : ∀ i, IsPLHomeomorphOn (p i) (stdSimplex ℝ (Fin 3)) (P i))
    (hPK : ∀ i, P i ⊆ K.space)
    (hproper : ∀ i, P i ∩ (boundaryComplex 3 K).space = p i '' stdSimplexBoundary 2)
    (hdis : Pairwise fun i j => Disjoint (P i) (P j))
    {Q : Set E3} {q : (Fin 3 → ℝ) → E3}
    (hq : IsPLHomeomorphOn q (stdSimplex ℝ (Fin 3)) Q) (hQK : Q ⊆ K.space)
    (hQproper : Q ∩ (boundaryComplex 3 K).space = q '' stdSimplexBoundary 2)
    (hRimDis : ∀ i, Disjoint (q '' stdSimplexBoundary 2) (p i '' stdSimplexBoundary 2)) :
    ∃ (Q' : Set E3) (r : (Fin 3 → ℝ) → E3),
      IsPLHomeomorphOn r (stdSimplex ℝ (Fin 3)) Q' ∧ Q' ⊆ K.space ∧
      EqOn r q (stdSimplexBoundary 2) ∧
      Q' ∩ (boundaryComplex 3 K).space = q '' stdSimplexBoundary 2 ∧
      ∀ i, Disjoint Q' (P i) := by
  classical
  have htri : ∀ i, ∃ D : Geometry.SimplicialComplex ℝ E3,
      D.faces.Finite ∧ D.space = P i := fun i =>
    (show IsPLBall 2 (P i) from ⟨p i, hp i⟩).isPolyhedron.exists_simplicialComplex
  choose D hDfin hDspace using htri
  letI (i : ι) : Finite (D i).faces := (hDfin i).to_subtype
  have hD : ∀ i, IsPLBall 2 (D i).space := by
    intro i
    rw [hDspace i]
    exact ⟨p i, hp i⟩
  have hDboundary (i : ι) : p i '' stdSimplexBoundary 2 =
      (boundaryComplex 2 (D i)).space :=
    (hp i).image_stdSimplexBoundary_eq_boundaryComplex (D i) (hDspace i)
  have hDdis : Pairwise fun i j => Disjoint (D i).space (D j).space := by
    simpa only [hDspace] using hdis
  have hDK : ∀ i, (D i).space ⊆ K.space := by simpa only [hDspace] using hPK
  have hDproper : ∀ i, (D i).space ∩ (boundaryComplex 3 K).space =
      (boundaryComplex 2 (D i)).space := by
    intro i
    rw [hDspace i, hproper i, hDboundary i]
  obtain ⟨F, hFfin, hF, hFspace, hFboundary⟩ :=
    BingFiniteDisjointManifoldUnion.exists_finite_disjoint_manifold_union 2 D
      (fun i => (hD i).isCombinatorialManifoldWithBoundary) hDdis
  letI : Finite F.faces := hFfin.to_subtype
  have hFK : F.space ⊆ K.space := by
    intro x hx
    obtain ⟨i, hxi⟩ := mem_iUnion.mp (hFspace.subset hx)
    exact hDK i hxi
  have hFproper : F.space ∩ (boundaryComplex 3 K).space =
      (boundaryComplex 2 F).space := by
    apply Subset.antisymm
    · rintro x ⟨hxF, hxK⟩
      obtain ⟨i, hxi⟩ := mem_iUnion.mp (hFspace.subset hxF)
      exact hFboundary.symm.subset (mem_iUnion.mpr
        ⟨i, (hDproper i).subset ⟨hxi, hxK⟩⟩)
    · intro x hx
      obtain ⟨i, hxi⟩ := mem_iUnion.mp (hFboundary.subset hx)
      have hi := (hDproper i).symm.subset hxi
      exact ⟨hFspace.symm.subset (mem_iUnion.mpr ⟨i, hi.1⟩), hi.2⟩
  have hboundary : Disjoint (q '' stdSimplexBoundary 2) (boundaryComplex 2 F).space := by
    apply disjoint_left.mpr
    intro x hxQ hxF
    obtain ⟨i, hxi⟩ := mem_iUnion.mp (hFboundary.subset hxF)
    exact disjoint_left.mp (hRimDis i) hxQ ((hDboundary i).symm.subset hxi)
  obtain ⟨A, a, C, ha, hAK, hfix, hAproper, hCfin, hC, hCdis, hcover, hcross⟩ :=
    exists_finite_normal_circle_position K F hK hF hFK hFproper hq hQK hQproper hboundary
  have hrim : a '' stdSimplexBoundary 2 = q '' stdSimplexBoundary 2 := EqOn.image_eq hfix
  have hAproper' : A ∩ (boundaryComplex 3 K).space = a '' stdSimplexBoundary 2 :=
    hAproper.trans hrim.symm
  have hboundary' : Disjoint (a '' stdSimplexBoundary 2)
      (⋃ i, (boundaryComplex 2 (D i)).space) := by
    rw [hrim, ← hFboundary]
    exact hboundary
  have hcover' : A ∩ (⋃ i, (D i).space) = ⋃₀ C := by
    rw [← hFspace]
    exact hcover
  have hcross' : BingFiniteDiskForestElimination.HasSetCircleCrossings K hK A
      (⋃ i, (D i).space) C := by
    rw [← hFspace]
    exact hcross
  obtain ⟨Q', r, hr, hrK, hrfix, hrproper, hrdis⟩ :=
    BingFiniteDiskForestElimination.exists_disjoint_disk_of_finite_normal_circles_against_forest
      K hK D hD hDdis hDK hDproper ha hAK hAproper' hboundary'
      hCfin hC hCdis hcover' hcross'
  exact ⟨Q', r, hr, hrK, fun x hx => (hrfix hx).trans (hfix hx),
    hrproper.trans hrim, fun i => hDspace i ▸ hrdis i⟩

end RauzyN4.BingProperDiskForestPosition
end
end OriginBingProperDiskForestPosition
/- END BingProperDiskForestPosition -/


/- BEGIN BingFiniteProperDiskFamily -/
section OriginBingFiniteProperDiskFamily
/-!
Finite disk induction and the whole clean-cap batch.

This file calls the concrete `BingProperDiskForestPosition.exists_disjoint_disk`
producer supplied by root. No general-position, circle-decomposition,
replacement-disk, or abstract repair predicate is a theorem premise.

First, arbitrary finitely many proper embedded disks with disjoint rims in
one finite three-manifold are made pairwise disjoint while their entire
boundary parameters remain fixed. Second, the actual common tube/core
construction reduces a finite family of clean caps in one open set to that
proper case. Reattaching the unchanged annuli gives complete disjoint caps
with the original boundary parameters and exact retained-set traces.

Local candidate; root alone compiles on the Mac.
-/

noncomputable section
open Set Topology Classical
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear

namespace RauzyN4.BingFiniteProperDiskFamily

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6500000

private abbrev E3 := EuclideanSpace ℝ (Fin 3)
local instance : DecidableEq E3 := Classical.decEq _

/-- Finitely many given proper disks with disjoint complete rims can be
replaced simultaneously by disjoint proper disks, keeping each original
boundary parameter pointwise. The initial disks need not be disjoint. -/
theorem exists_disjoint_disk_family
    {ι : Type*} [Fintype ι]
    (K : Geometry.SimplicialComplex ℝ E3) [Finite K.faces]
    (hK : IsCombinatorialManifoldWithBoundary 3 K)
    (P : ι → Set E3) (p : ι → (Fin 3 → ℝ) → E3)
    (hp : ∀ i, IsPLHomeomorphOn (p i) (stdSimplex ℝ (Fin 3)) (P i))
    (hPK : ∀ i, P i ⊆ K.space)
    (hproper : ∀ i, P i ∩ (boundaryComplex 3 K).space = p i '' stdSimplexBoundary 2)
    (hboundary : Pairwise fun i j => Disjoint (p i '' stdSimplexBoundary 2)
      (p j '' stdSimplexBoundary 2)) :
    ∃ (Q : ι → Set E3) (q : ι → (Fin 3 → ℝ) → E3),
      (∀ i, IsPLHomeomorphOn (q i) (stdSimplex ℝ (Fin 3)) (Q i)) ∧
      (∀ i, Q i ⊆ K.space) ∧
      (∀ i, EqOn (q i) (p i) (stdSimplexBoundary 2)) ∧
      (∀ i, Q i ∩ (boundaryComplex 3 K).space = p i '' stdSimplexBoundary 2) ∧
      Pairwise fun i j => Disjoint (Q i) (Q j) := by
  classical
  have go : ∀ s : Finset ι,
      ∃ (A : ι → Set E3) (a : ι → (Fin 3 → ℝ) → E3),
        (∀ j ∈ s, IsPLHomeomorphOn (a j) (stdSimplex ℝ (Fin 3)) (A j)) ∧
        (∀ j ∈ s, A j ⊆ K.space) ∧
        (∀ j ∈ s, EqOn (a j) (p j) (stdSimplexBoundary 2)) ∧
        (∀ j ∈ s, A j ∩ (boundaryComplex 3 K).space = p j '' stdSimplexBoundary 2) ∧
        (s : Set ι).Pairwise fun j k => Disjoint (A j) (A k) := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      exact ⟨P, p, by simp, by simp, by simp, by simp, by simp⟩
    | @insert i s hi ih =>
      obtain ⟨A, a, hA, hAK, hAfix, hAproper, hAdis⟩ := ih
      let J := {j : ι // j ∈ s}
      have hOldProper : ∀ j : J, A j.val ∩ (boundaryComplex 3 K).space =
          a j.val '' stdSimplexBoundary 2 := fun j =>
        (hAproper j.val j.property).trans (hAfix j.val j.property).image_eq.symm
      have hOldDis : Pairwise fun j k : J => Disjoint (A j.val) (A k.val) := by
        intro j k hjk
        exact hAdis j.property k.property (fun heq => hjk (Subtype.ext heq))
      have hRimDis : ∀ j : J, Disjoint (p i '' stdSimplexBoundary 2)
          (a j.val '' stdSimplexBoundary 2) := by
        intro j
        rw [(hAfix j.val j.property).image_eq]
        exact hboundary (fun hij => hi (hij.symm ▸ j.property))
      obtain ⟨Q, q, hq, hQK, hqfix, hQproper, hQdis⟩ :=
        BingProperDiskForestPosition.exists_disjoint_disk K hK
          (fun j : J => A j.val) (fun j : J => a j.val)
          (fun j => hA j.val j.property) (fun j => hAK j.val j.property)
          hOldProper hOldDis (hp i) (hPK i) (hproper i) hRimDis
      let A' := Function.update A i Q
      let a' := Function.update a i q
      have hOther : ∀ j ∈ s, j ≠ i := fun j hj hji => hi (hji ▸ hj)
      refine ⟨A', a', ?_, ?_, ?_, ?_, ?_⟩
      · intro j hj
        rcases Finset.mem_insert.mp hj with rfl | hjs
        · simpa only [A', a', Function.update_self] using hq
        · simpa only [A', a', Function.update_of_ne (hOther j hjs)] using hA j hjs
      · intro j hj
        rcases Finset.mem_insert.mp hj with rfl | hjs
        · simpa only [A', Function.update_self] using hQK
        · simpa only [A', Function.update_of_ne (hOther j hjs)] using hAK j hjs
      · intro j hj
        rcases Finset.mem_insert.mp hj with rfl | hjs
        · simpa only [a', Function.update_self] using hqfix
        · simpa only [a', Function.update_of_ne (hOther j hjs)] using hAfix j hjs
      · intro j hj
        rcases Finset.mem_insert.mp hj with rfl | hjs
        · simpa only [A', Function.update_self] using hQproper
        · simpa only [A', Function.update_of_ne (hOther j hjs)] using hAproper j hjs
      · intro j hj k hk hjk
        by_cases hji : j = i
        · subst j
          have hki : k ≠ i := Ne.symm hjk
          have hks : k ∈ s := (Finset.mem_insert.mp hk).resolve_left hki
          simpa only [A', Function.update_self, Function.update_of_ne hki] using
            hQdis (⟨k, hks⟩ : J)
        · have hjs : j ∈ s := (Finset.mem_insert.mp hj).resolve_left hji
          by_cases hki : k = i
          · subst k
            simpa only [A', Function.update_self, Function.update_of_ne hji] using
              (hQdis (⟨j, hjs⟩ : J)).symm
          · have hks : k ∈ s := (Finset.mem_insert.mp hk).resolve_left hki
            simpa only [A', Function.update_of_ne hji, Function.update_of_ne hki] using
              hAdis hjs hks hjk
  obtain ⟨Q, q, hq, hQK, hfix, hproper', hdis⟩ := go Finset.univ
  exact ⟨Q, q, fun i => hq i (Finset.mem_univ i),
    fun i => hQK i (Finset.mem_univ i), fun i => hfix i (Finset.mem_univ i),
    fun i => hproper' i (Finset.mem_univ i),
    fun i j hij => hdis (Finset.mem_univ i) (Finset.mem_univ j) hij⟩

/-- The complete finite clean-cap batch. All caps may use the same open
room. Proper cores, common ambient manifold, initial GP, finite circle
elimination and old-collar reattachment are paid internally. -/
theorem exists_disjoint_clean_cap_family
    {ι : Type*} [Fintype ι]
    (P : ι → Set E3) (p : ι → (Fin 3 → ℝ) → E3)
    (hp : ∀ i, IsPLHomeomorphOn (p i) (stdSimplex ℝ (Fin 3)) (P i))
    {R U : Set E3} (hR : IsClosed R) (hU : IsOpen U)
    (hPU : ∀ i, P i ⊆ U)
    (htrace : ∀ i, P i ∩ R = p i '' stdSimplexBoundary 2)
    (hboundary : Pairwise fun i j => Disjoint (p i '' stdSimplexBoundary 2)
      (p j '' stdSimplexBoundary 2)) :
    ∃ (Q : ι → Set E3) (q : ι → (Fin 3 → ℝ) → E3),
      (∀ i, IsPLHomeomorphOn (q i) (stdSimplex ℝ (Fin 3)) (Q i)) ∧
      (∀ i, Q i ⊆ U) ∧
      (∀ i, EqOn (q i) (p i) (stdSimplexBoundary 2)) ∧
      (∀ i, Q i ∩ R = p i '' stdSimplexBoundary 2) ∧
      Pairwise fun i j => Disjoint (Q i) (Q j) := by
  classical
  have hTri : ∀ i, ∃ S : Geometry.SimplicialComplex ℝ E3,
      S.faces.Finite ∧ S.space = P i := fun i =>
    (show IsPLBall 2 (P i) from ⟨p i, hp i⟩).isPolyhedron.exists_simplicialComplex
  choose S hSfin hSspace using hTri
  letI : ∀ i, Finite (S i).faces := fun i => (hSfin i).to_subtype
  have hS : ∀ i, IsPLBall 2 (S i).space := fun i =>
    (hSspace i).symm ▸ (show IsPLBall 2 (P i) from ⟨p i, hp i⟩)
  have hSrim : ∀ i, p i '' stdSimplexBoundary 2 = (boundaryComplex 2 (S i)).space :=
    fun i => (hp i).image_stdSimplexBoundary_eq_boundaryComplex (S i) (hSspace i)
  have hSU : ∀ i, (S i).space ⊆ U := fun i => (hSspace i).subset.trans (hPU i)
  have hSR : ∀ i, (S i).space ∩ R = (boundaryComplex 2 (S i)).space := by
    intro i
    rw [hSspace i, htrace i, hSrim i]
  have hSdis : Pairwise fun i j => Disjoint (boundaryComplex 2 (S i)).space
      (boundaryComplex 2 (S j)).space := by
    intro i j hij
    rw [← hSrim i, ← hSrim j]
    exact hboundary hij
  obtain ⟨D⟩ := BingFiniteCapCoreNeighborhood.exists_common_proper_core_family
    (by simp : Module.finrank ℝ E3 = 3) S hS hR hU hSU hSR hSdis
  letI : Finite D.ambient.faces := D.ambient_finite.to_subtype
  have hCoreProper : ∀ i, (D.piece i).core ∩ (boundaryComplex 3 D.ambient).space =
      (D.piece i).parameter '' stdSimplexBoundary 2 :=
    fun i => (D.core_proper i).trans (D.piece i).rim.symm
  have hCoreRimDis : Pairwise fun i j =>
      Disjoint ((D.piece i).parameter '' stdSimplexBoundary 2)
        ((D.piece j).parameter '' stdSimplexBoundary 2) := by
    intro i j hij
    rw [(D.piece i).rim, (D.piece j).rim]
    exact D.inner_rims_disjoint hij
  obtain ⟨C, c, hc, hCN, hcfix, hcproper, hCdis⟩ :=
    exists_disjoint_disk_family D.ambient D.ambient_manifold
      (fun i => (D.piece i).core) (fun i => (D.piece i).parameter)
      (fun i => (D.piece i).product) D.core_subset hCoreProper hCoreRimDis
  have hstd : IsPLSphere 1 (stdSimplexBoundary 2) := by
    simpa only [simplexBoundary_stdVertices_space] using isPLSphere_simplexBoundary_std 1
  have hgamma : ∀ i, IsPLHomeomorphOn (p i) (stdSimplexBoundary 2)
      (boundaryComplex 2 (S i)).space := by
    intro i
    rw [← hSrim i]
    exact (hp i).restrict hstd.isPolyhedron (fun _ hx => hx.1)
  have hcproper' : ∀ i, C i ∩ (boundaryComplex 3 D.ambient).space =
      c i '' stdSimplexBoundary 2 :=
    fun i => (hcproper i).trans (hcfix i).image_eq.symm
  obtain ⟨Q, q, hq, hQU, hqfix, hQR, hQdis, -⟩ :=
    BingFiniteCapCoreNeighborhood.CommonCoreFamily.reassemble S D p hgamma
      C c hc hCN hcproper' hcfix hCdis
  exact ⟨Q, q, hq, hQU, hqfix,
    fun i => (hQR i).trans (hSrim i).symm, hQdis⟩

end RauzyN4.BingFiniteProperDiskFamily
end
end OriginBingFiniteProperDiskFamily
/- END BingFiniteProperDiskFamily -/


/- BEGIN BingFiniteTraceDiskCover -/
section OriginBingFiniteTraceDiskCover
/-!
Finite actual disk neighborhoods of a compact trace on a terminal PL sphere.

The input is the intrinsic circle kernel already supplied by terminal sphere
compression in a contractible room.  The finite grouping, all disk parameters,
and mutual disjointness are produced in this file.  No finite collection of
components, joined trace groups, collar, or disjoint disk cover is an input.

The author has not compiled this candidate.  Root is the sole Mac compiler.
-/

noncomputable section
open Set Topology Filter
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear

namespace RauzyN4.BingFiniteTraceDiskCover

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 6500000

abbrev E3 := EuclideanSpace ℝ (Fin 3)
abbrev Delta := stdSimplex ℝ (Fin 3)
abbrev rim := stdSimplexBoundary 2

private theorem disk_path_connected {D : Set E3} {q : (Fin 3 → ℝ) → E3}
    (hq : IsPLHomeomorphOn q Delta D) : IsPathConnected D := by
  rw [← hq.image_eq]
  exact ((convex_stdSimplex ℝ (Fin 3)).isPathConnected
    ⟨Pi.single 0 1, single_mem_stdSimplex ℝ 0⟩).image'
      hq.isPiecewiseAffineOn.continuousOn

private theorem disk_rim_subset {D : Set E3} {q : (Fin 3 → ℝ) → E3}
    (hq : IsPLHomeomorphOn q Delta D) : q '' rim ⊆ D := by
  rintro _ ⟨x, hx, rfl⟩
  exact hq.bijOn.mapsTo hx.1

/-- A finite pairwise disjoint family of actual intrinsic PL disks covers the
whole compact trace in their interiors.  The trace may meet several components
of the open window; those components are selected internally by a finite
quotient of disk-neighborhood centers. -/
theorem exists_disjoint_disk_cover
    {S U K : Set E3} (hS : IsPLSphere 2 S) (hU : IsOpen U)
    (hK : IsCompact K) (hKU : K ⊆ S ∩ U) (hproper : (S \ U).Nonempty)
    (hfill : ∀ {J : Set E3} (_ : IsPLSphere 1 J) (hJU : J ⊆ S ∩ U),
      (⟨Set.inclusion hJU, continuous_inclusion hJU⟩ : C(J, ↥(S ∩ U))).Nullhomotopic) :
    ∃ (n : ℕ) (D : Fin n → Set E3) (q : Fin n → (Fin 3 → ℝ) → E3),
      (∀ i, IsPLHomeomorphOn (q i) Delta (D i)) ∧
      (∀ i, D i ⊆ S ∩ U) ∧
      Pairwise (fun i j => Disjoint (D i) (D j)) ∧
      K ⊆ ⋃ i, D i \ q i '' rim ∧
      (∀ i, Disjoint (q i '' rim) K) ∧
      (∀ i, (D i ∩ K).Nonempty) ∧
      ∀ x ∈ K, ∃ i, D i ∈ 𝓝[S] x := by
  classical
  have hlocal (x : K) : ∃ (B : Set E3) (b : (Fin 3 → ℝ) → E3),
      IsPLHomeomorphOn b Delta B ∧ B ⊆ S ∩ U ∧
      x.val ∈ B \ b '' rim ∧ B ∈ 𝓝[S] x.val := by
    obtain ⟨B, b, hb, hBU, hxB, hBn⟩ :=
      BingTerminalPatchEngulfing.exists_disk_engulfing_connected_trace
        hS hU hU Subset.rfl isCompact_singleton isConnected_singleton
        (show ({x.val} : Set E3) ⊆ S ∩ U from
          singleton_subset_iff.mpr (hKU x.property)) hproper
        (by intro J hJ hJU; exact hfill hJ hJU)
    exact ⟨B, b, hb, hBU, hxB (mem_singleton _), hBn _ (mem_singleton _)⟩
  choose B b hb hBU hxB hBn using hlocal
  have hKsubS : K ⊆ S := hKU.trans inter_subset_left
  obtain ⟨t, ht⟩ := hK.elim_nhdsWithin_subcover'
    (fun x hx => B ⟨x, hx⟩) (fun x hx =>
      (nhdsWithin_mono x hKsubS) (show B ⟨x, hx⟩ ∈ 𝓝[S] x from hBn ⟨x, hx⟩))
  let I := ↥t
  let r : Setoid I :=
    { r := fun i j => JoinedIn (S ∩ U) i.val.val j.val.val
      iseqv :=
        { refl := fun i => JoinedIn.refl (hKU i.val.property)
          symm := fun h => h.symm
          trans := fun h₁ h₂ => h₁.trans h₂ } }
  let C := Quotient r
  letI : Fintype C := Fintype.ofFinite C
  let trace (c : C) : Set E3 :=
    K ∩ ⋃ i : I, ⋃ (_ : Quotient.mk r i = c), B i.val
  have raw_join (i : I) (x : E3) (hx : x ∈ B i.val) :
      JoinedIn (S ∩ U) i.val.val x :=
    ((disk_path_connected (hb i.val)).joinedIn _ (hxB i.val).1 x hx).mono (hBU i.val)
  have trace_center (c : C) : (Quotient.out c).val.val ∈ trace c := by
    refine ⟨(Quotient.out c).val.property, ?_⟩
    exact mem_iUnion.mpr ⟨Quotient.out c,
      mem_iUnion.mpr ⟨Quotient.out_eq c, (hxB (Quotient.out c).val).1⟩⟩
  have trace_compact (c : C) : IsCompact (trace c) := by
    apply hK.inter_right
    exact (isCompact_iUnion fun i : I =>
      isCompact_iUnion fun _ : Quotient.mk r i = c =>
        (show IsPLBall 2 (B i.val) from ⟨b i.val, hb i.val⟩).isPolyhedron.isCompact).isClosed
  have trace_sub (c : C) : trace c ⊆ S ∩ U :=
    inter_subset_left.trans hKU
  have trace_join (c : C) :
      ∀ x ∈ trace c, ∀ y ∈ trace c, JoinedIn (S ∩ U) x y := by
    intro x hx y hy
    obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.mp hx.2
    obtain ⟨j, hj, hyj⟩ := mem_iUnion₂.mp hy.2
    have hij : JoinedIn (S ∩ U) i.val.val j.val.val :=
      Quotient.exact (hi.trans hj.symm)
    exact (raw_join i x hxi).symm.trans (hij.trans (raw_join j y hyj))
  have grouped (c : C) : ∃ (D : Set E3) (q : (Fin 3 → ℝ) → E3),
      IsPLHomeomorphOn q Delta D ∧ D ⊆ S ∩ U ∧
      trace c ⊆ D \ q '' rim ∧ ∀ x ∈ trace c, D ∈ 𝓝[S] x := by
    exact BingTerminalPatchEngulfing.exists_disk_engulfing_trace_of_joinedIn
      hS hU hU Subset.rfl (trace_compact c)
      ⟨_, trace_center c⟩ (trace_sub c) hproper (trace_join c)
      (by intro J hJ hJU; exact hfill hJ hJU)
  choose D q hD hDU htraceD hDn using grouped
  have hdis : Pairwise (fun c c' : C => Disjoint (D c) (D c')) := by
    intro c c' hne
    apply disjoint_left.mpr
    intro z hzc hzc'
    have hiD : (Quotient.out c).val.val ∈ D c :=
      (htraceD c (trace_center c)).1
    have hjD : (Quotient.out c').val.val ∈ D c' :=
      (htraceD c' (trace_center c')).1
    have hij : JoinedIn (S ∩ U) (Quotient.out c).val.val (Quotient.out c').val.val :=
      (((disk_path_connected (hD c)).joinedIn _ hiD z hzc).mono (hDU c)).trans
        (((disk_path_connected (hD c')).joinedIn z hzc' _ hjD).mono (hDU c'))
    apply hne
    calc
      c = Quotient.mk r (Quotient.out c) := (Quotient.out_eq c).symm
      _ = Quotient.mk r (Quotient.out c') := Quotient.sound hij
      _ = c' := Quotient.out_eq c'
  have trace_cover {x : E3} (hx : x ∈ K) : ∃ c : C, x ∈ trace c := by
    obtain ⟨i, hit, hxi⟩ := mem_iUnion₂.mp (ht hx)
    let j : I := ⟨i, hit⟩
    refine ⟨Quotient.mk r j, hx, ?_⟩
    exact mem_iUnion.mpr ⟨j, mem_iUnion.mpr ⟨rfl, hxi⟩⟩
  have hcover : K ⊆ ⋃ c : C, D c \ q c '' rim := by
    intro x hx
    obtain ⟨c, hxc⟩ := trace_cover hx
    exact mem_iUnion.mpr ⟨c, htraceD c hxc⟩
  have hrimdis (c : C) : Disjoint (q c '' rim) K := by
    apply disjoint_left.mpr
    intro x hxrim hxK
    obtain ⟨c', hxc'⟩ := mem_iUnion.mp (hcover hxK)
    by_cases hcc : c = c'
    · exact hxc'.2 (hcc ▸ hxrim)
    · exact disjoint_left.mp (hdis hcc) (disk_rim_subset (hD c) hxrim) hxc'.1
  have hmeet (c : C) : (D c ∩ K).Nonempty :=
    ⟨_, (htraceD c (trace_center c)).1, (Quotient.out c).val.property⟩
  let e := Fintype.equivFin C
  refine ⟨Fintype.card C, fun i => D (e.symm i), fun i => q (e.symm i),
    (fun i => hD _), (fun i => hDU _), ?_, ?_, (fun i => hrimdis _),
    (fun i => hmeet _), ?_⟩
  · intro i j hij
    exact hdis (fun h => hij (e.symm.injective h))
  · intro x hx
    obtain ⟨c, hxc⟩ := mem_iUnion.mp (hcover hx)
    exact mem_iUnion.mpr ⟨e c, by simpa using hxc⟩
  · intro x hx
    obtain ⟨c, hxc⟩ := trace_cover hx
    exact ⟨e c, by simpa using hDn c x hxc⟩

/-- The retained part of a finite disjoint intrinsic disk cover is a closed
actual subset of the old sphere.  Each cap has precisely its whole original
rim as retained trace.  This is the exact set-level input for clean cap repair;
connectedness of the retained part is intentionally not asserted here. -/
theorem retained_exact_trace
    {n : ℕ} {S K : Set E3} (hS : IsPLSphere 2 S)
    (D : Fin n → Set E3) (q : Fin n → (Fin 3 → ℝ) → E3)
    (hD : ∀ i, IsPLHomeomorphOn (q i) Delta (D i))
    (hDS : ∀ i, D i ⊆ S)
    (hdis : Pairwise (fun i j => Disjoint (D i) (D j)))
    (hcover : K ⊆ ⋃ i, D i \ q i '' rim) :
    let R := S \ ⋃ i, D i \ q i '' rim
    IsClosed R ∧ R ⊆ S ∧ Disjoint R K ∧
      S = R ∪ ⋃ i, D i ∧ ∀ i, D i ∩ R = q i '' rim := by
  classical
  let R := S \ ⋃ i, D i \ q i '' rim
  have hRclosed : IsClosed R := by
    have heq : R = S ∩ ⋂ i, closure (S \ D i) := by
      ext x
      simp only [R, Set.mem_sdiff, mem_iUnion, not_exists, mem_inter_iff, mem_iInter]
      constructor
      · rintro ⟨hxS, hx⟩
        refine ⟨hxS, fun i => ?_⟩
        rw [hS.closure_sdiff_eq_sdiff_image_stdSimplexBoundary (hD i) (hDS i)]
        exact ⟨hxS, hx i⟩
      · rintro ⟨hxS, hx⟩
        refine ⟨hxS, fun i hxi => ?_⟩
        have hi := hx i
        rw [hS.closure_sdiff_eq_sdiff_image_stdSimplexBoundary (hD i) (hDS i)] at hi
        exact hi.2 hxi
    rw [heq]
    exact hS.isPolyhedron.isClosed.inter (isClosed_iInter fun _ => isClosed_closure)
  refine ⟨hRclosed, sdiff_subset, disjoint_left.mpr ?_, ?_, ?_⟩
  · intro x hxR hxK
    exact hxR.2 (hcover hxK)
  · apply Subset.antisymm
    · intro x hxS
      by_cases hx : x ∈ ⋃ i, D i \ q i '' rim
      · obtain ⟨i, hi⟩ := mem_iUnion.mp hx
        exact Or.inr (mem_iUnion.mpr ⟨i, hi.1⟩)
      · exact Or.inl ⟨hxS, hx⟩
    · rintro x (hxR | hxD)
      · exact hxR.1
      · obtain ⟨i, hi⟩ := mem_iUnion.mp hxD
        exact hDS i hi
  · intro i
    apply Subset.antisymm
    · rintro x ⟨hxi, hxR⟩
      by_contra hxrim
      exact hxR.2 (mem_iUnion.mpr ⟨i, hxi, hxrim⟩)
    · intro x hxrim
      have hxi := disk_rim_subset (hD i) hxrim
      refine ⟨hxi, hDS i hxi, ?_⟩
      intro hx
      obtain ⟨j, hxj⟩ := mem_iUnion.mp hx
      by_cases hij : i = j
      · exact hxj.2 (hij ▸ hxrim)
      · exact disjoint_left.mp (hdis hij) hxi hxj.1

end RauzyN4.BingFiniteTraceDiskCover
end
end OriginBingFiniteTraceDiskCover
/- END BingFiniteTraceDiskCover -/


/- BEGIN BingFiniteSphereRetainedConnected -/
section OriginBingFiniteSphereRetainedConnected
/-!
Connectedness of the actual retained part after finitely many disjoint
intrinsic sphere disks have their interiors removed.  The finite induction
uses the already-paid connected closed-cover lemma.  It does not require
Alexander duality, a new separation axiom, or a preconnected retained part
as an input.

Candidate only: root owns compilation.
-/

noncomputable section
open Set Topology
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear

namespace RauzyN4.BingFiniteSphereRetainedConnected

open BingFiniteTraceDiskCover

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 6500000

/-- Removing finitely many disjoint closed caps with connected retained traces
preserves preconnectedness.  The caps themselves need not be disks for this
pure closed-cover statement. -/
theorem preconnected_retained_of_disjoint_caps
    {X : Type*} [TopologicalSpace X] {ι : Type*} [Fintype ι]
    {R : Set X} (D : ι → Set X)
    (hR : IsClosed R) (hD : ∀ i, IsClosed (D i))
    (hdis : Pairwise (fun i j => Disjoint (D i) (D j)))
    (hwhole : IsPreconnected (R ∪ ⋃ i, D i))
    (htrace : ∀ i, IsPreconnected (R ∩ D i)) : IsPreconnected R := by
  classical
  have aux (s : Finset ι) :
      IsPreconnected (R ∪ ⋃ i ∈ s, D i) → IsPreconnected R := by
    induction s using Finset.induction_on with
    | empty =>
        intro hs
        simpa using hs
    | @insert i s his ih =>
        intro hs
        let A := R ∪ ⋃ j ∈ s, D j
        have hA : IsClosed A :=
          hR.union (isClosed_biUnion_finset fun j _ => hD j)
        have hmeet : A ∩ D i = R ∩ D i := by
          apply Subset.antisymm
          · rintro x ⟨hxA, hxi⟩
            rcases hxA with hxR | hxDs
            · exact ⟨hxR, hxi⟩
            · obtain ⟨j, hjs, hxj⟩ := mem_iUnion₂.mp hxDs
              have hji : j ≠ i := fun h => his (h ▸ hjs)
              exact False.elim (disjoint_left.mp (hdis hji) hxj hxi)
          · rintro x ⟨hxR, hxi⟩
            exact ⟨Or.inl hxR, hxi⟩
        have hAunion : IsPreconnected (A ∪ D i) := by
          simpa only [A, Finset.set_biUnion_insert, union_assoc,
            union_comm, union_left_comm] using hs
        have hAconnected : IsPreconnected A :=
          isPreconnected_left_of_isClosed_union hA (hD i) hAunion
            (hmeet.symm ▸ htrace i)
        exact ih hAconnected
  exact aux Finset.univ (by simpa using hwhole)

/-- The retained subset is preconnected with no extra connectivity premise. -/
theorem retained_isPreconnected
    {n : ℕ} {S : Set E3} (hS : IsPLSphere 2 S)
    (D : Fin n → Set E3) (q : Fin n → (Fin 3 → ℝ) → E3)
    (hD : ∀ i, IsPLHomeomorphOn (q i) Delta (D i))
    (hDS : ∀ i, D i ⊆ S)
    (hdis : Pairwise (fun i j => Disjoint (D i) (D j))) :
    IsPreconnected (S \ ⋃ i, D i \ q i '' rim) := by
  classical
  let R := S \ ⋃ i, D i \ q i '' rim
  obtain ⟨hRc, -, -, hcover, htrace⟩ :=
    retained_exact_trace (K := ∅) hS D q hD hDS hdis (empty_subset _)
  have hDclosed (i : Fin n) : IsClosed (D i) :=
    (show IsPLBall 2 (D i) from ⟨q i, hD i⟩).isPolyhedron.isClosed
  have hwhole : IsPreconnected (R ∪ ⋃ i, D i) := by
    rw [← hcover]
    exact hS.isConnected.isPreconnected
  have hconnected_trace (i : Fin n) : IsPreconnected (R ∩ D i) := by
    rw [inter_comm, htrace i]
    exact ((isConnected_stdSimplexBoundary 0).image (q i)
      ((hD i).isPiecewiseAffineOn.continuousOn.mono
        (fun _ hx => hx.1))).isPreconnected
  exact preconnected_retained_of_disjoint_caps D hRc hDclosed hdis
    hwhole hconnected_trace

/-- A point of the old sphere outside the common cap window witnesses
nonemptiness, so the retained subset is connected. -/
theorem retained_isConnected
    {n : ℕ} {S U : Set E3} (hS : IsPLSphere 2 S)
    (D : Fin n → Set E3) (q : Fin n → (Fin 3 → ℝ) → E3)
    (hD : ∀ i, IsPLHomeomorphOn (q i) Delta (D i))
    (hDS : ∀ i, D i ⊆ S) (hDU : ∀ i, D i ⊆ U)
    (hdis : Pairwise (fun i j => Disjoint (D i) (D j)))
    (hproper : (S \ U).Nonempty) :
    IsConnected (S \ ⋃ i, D i \ q i '' rim) := by
  obtain ⟨x, hxS, hxU⟩ := hproper
  refine ⟨⟨x, hxS, ?_⟩, retained_isPreconnected hS D q hD hDS hdis⟩
  intro hx
  obtain ⟨i, hxi⟩ := mem_iUnion.mp hx
  exact hxU (hDU i hxi.1)

end RauzyN4.BingFiniteSphereRetainedConnected
end
end OriginBingFiniteSphereRetainedConnected
/- END BingFiniteSphereRetainedConnected -/


/- BEGIN BingFiniteSphereRetainedPolyhedron -/
section OriginBingFiniteSphereRetainedPolyhedron
/-! The retained sphere subset is an actual finite polyhedron.  Each removed
disk has a PL-disk complement in the original sphere, and finite intersection
preserves polyhedrality.  Disjointness is not needed for this statement. -/

noncomputable section
open Set Topology
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear

namespace RauzyN4.BingFiniteSphereRetainedPolyhedron

open BingFiniteTraceDiskCover

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 6500000

theorem retained_isPolyhedron
    {n : ℕ} {S : Set E3} (hS : IsPLSphere 2 S)
    (D : Fin n → Set E3) (q : Fin n → (Fin 3 → ℝ) → E3)
    (hD : ∀ i, IsPLHomeomorphOn (q i) Delta (D i))
    (hDS : ∀ i, D i ⊆ S) :
    IsPolyhedron (S \ ⋃ i, D i \ q i '' rim) := by
  classical
  have aux (s : Finset (Fin n)) :
      IsPolyhedron (S \ ⋃ i ∈ s, D i \ q i '' rim) := by
    induction s using Finset.induction_on with
    | empty => simpa using hS.isPolyhedron
    | @insert i s _ ih =>
        have hcomp : IsPolyhedron (closure (S \ D i)) :=
          (hS.isPLBall_closure_sdiff
            (show IsPLBall 2 (D i) from ⟨q i, hD i⟩) (hDS i)).isPolyhedron
        have heq : (S \ ⋃ j ∈ insert i s, D j \ q j '' rim) =
            (S \ ⋃ j ∈ s, D j \ q j '' rim) ∩ closure (S \ D i) := by
          rw [Finset.set_biUnion_insert,
            hS.closure_sdiff_eq_sdiff_image_stdSimplexBoundary (hD i) (hDS i)]
          ext x
          simp only [mem_sdiff, mem_union, mem_inter_iff]
          tauto
        rw [heq]
        exact ih.inter hcomp
  simpa using aux Finset.univ

end RauzyN4.BingFiniteSphereRetainedPolyhedron
end
end OriginBingFiniteSphereRetainedPolyhedron
/- END BingFiniteSphereRetainedPolyhedron -/


/- BEGIN BingFiniteSphereDiskReplacement -/
section OriginBingFiniteSphereDiskReplacement
/-! Simultaneous replacement of finitely many actual disjoint sphere disks.
The complete PL map is constructed by finite closed gluing. The new sphere,
the fixed retained set, and every prescribed cap parameter are conclusions.
No ambient isotopy or separation-preservation assertion is assumed here. -/

noncomputable section
open Set Topology Classical
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear

namespace RauzyN4.BingFiniteSphereDiskReplacement

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3500000

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]

private theorem polyhedron_biUnion {ι : Type*} (s : Finset ι) (P : ι → Set E)
    (hP : ∀ i, IsPolyhedron (P i)) : IsPolyhedron (⋃ i ∈ s, P i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (IsPolyhedron.empty : IsPolyhedron (∅ : Set E))
  | @insert a s ha ih =>
    rw [Finset.set_biUnion_insert]
    exact (hP a).union ih

/-- Paste all replacement cap maps to the unchanged retained polyhedron.
The intersection checks are performed against the whole already-pasted
family at each step, rather than assuming a global map exists. -/
theorem exists_map_of_disjoint_caps
    {ι : Type*} [Fintype ι] {R : Set E} (hR : IsPolyhedron R)
    (P Q : ι → Set E) (p q : ι → (Fin 3 → ℝ) → E)
    (hp : ∀ i, IsPLHomeomorphOn (p i) (stdSimplex ℝ (Fin 3)) (P i))
    (hq : ∀ i, IsPLHomeomorphOn (q i) (stdSimplex ℝ (Fin 3)) (Q i))
    (hPdis : Pairwise fun i j => Disjoint (P i) (P j))
    (hQdis : Pairwise fun i j => Disjoint (Q i) (Q j))
    (hPR : ∀ i, P i ∩ R = p i '' stdSimplexBoundary 2)
    (hQR : ∀ i, Q i ∩ R = p i '' stdSimplexBoundary 2)
    (hfix : ∀ i, EqOn (q i) (p i) (stdSimplexBoundary 2)) :
    ∃ f : E → E, IsPLHomeomorphOn f (R ∪ ⋃ i, P i) (R ∪ ⋃ i, Q i) ∧
      EqOn f id R ∧
      ∀ i, EqOn (f ∘ p i) (q i) (stdSimplex ℝ (Fin 3)) := by
  classical
  let capMap (i : ι) : E → E := q i ∘ Function.invFunOn (p i) (stdSimplex ℝ (Fin 3))
  have hcap (i : ι) : IsPLHomeomorphOn (capMap i) (P i) (Q i) :=
    (hp i).symm.trans (hq i)
  have hcapfix (i : ι) : EqOn (capMap i) id (p i '' stdSimplexBoundary 2) := by
    rintro x ⟨t, ht, rfl⟩
    change q i (Function.invFunOn (p i) (stdSimplex ℝ (Fin 3)) (p i t)) = p i t
    rw [(hp i).bijOn.invOn_invFunOn.1 ht.1]
    exact hfix i ht
  have hPpoly (i : ι) : IsPolyhedron (P i) :=
    (show IsPLBall 2 (P i) from ⟨p i, hp i⟩).isPolyhedron
  have hstage : ∀ s : Finset ι, ∃ f : E → E,
      IsPLHomeomorphOn f (R ∪ ⋃ i ∈ s, P i) (R ∪ ⋃ i ∈ s, Q i) ∧
      EqOn f id R ∧ ∀ i ∈ s, EqOn f (capMap i) (P i) := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      refine ⟨id, ?_, fun _ _ => rfl, ?_⟩
      · simpa using hR.isPLHomeomorphOn_id
      · simp
    | @insert a s ha ih =>
      obtain ⟨f, hf, hfid, hfcap⟩ := ih
      have hold : (R ∪ ⋃ i ∈ s, P i) ∩ P a = p a '' stdSimplexBoundary 2 := by
        apply Subset.antisymm
        · rintro x ⟨hxR | hxP, hxa⟩
          · exact (hPR a).subset ⟨hxa, hxR⟩
          · obtain ⟨i, his, hxi⟩ := mem_iUnion₂.mp hxP
            have hia : i ≠ a := fun he => ha (he ▸ his)
            exact (disjoint_left.mp (hPdis hia) hxi hxa).elim
        · intro x hx
          have hi := (hPR a).symm.subset hx
          exact ⟨Or.inl hi.2, hi.1⟩
      have hnew : (R ∪ ⋃ i ∈ s, Q i) ∩ Q a = p a '' stdSimplexBoundary 2 := by
        apply Subset.antisymm
        · rintro x ⟨hxR | hxQ, hxa⟩
          · exact (hQR a).subset ⟨hxa, hxR⟩
          · obtain ⟨i, his, hxi⟩ := mem_iUnion₂.mp hxQ
            have hia : i ≠ a := fun he => ha (he ▸ his)
            exact (disjoint_left.mp (hQdis hia) hxi hxa).elim
        · intro x hx
          have hi := (hQR a).symm.subset hx
          exact ⟨Or.inl hi.2, hi.1⟩
      have hagree : EqOn f (capMap a) ((R ∪ ⋃ i ∈ s, P i) ∩ P a) := by
        intro x hx
        have hxrim := hold.subset hx
        exact (hfid ((hPR a).symm.subset hxrim).2).trans (hcapfix a hxrim).symm
      have hsurj : SurjOn f ((R ∪ ⋃ i ∈ s, P i) ∩ P a)
          ((R ∪ ⋃ i ∈ s, Q i) ∩ Q a) := by
        intro x hx
        have hxrim := hnew.subset hx
        exact ⟨x, hold.symm.subset hxrim, hfid ((hPR a).symm.subset hxrim).2⟩
      obtain ⟨g, hg, hgold, hga⟩ := exists_isPLHomeomorphOn_union
        (hR.union (polyhedron_biUnion s P hPpoly)) (hPpoly a) hf (hcap a) hagree hsurj
      have hPeq : (R ∪ ⋃ i ∈ s, P i) ∪ P a = R ∪ ⋃ i ∈ insert a s, P i := by
        rw [Finset.set_biUnion_insert]
        ac_rfl
      have hQeq : (R ∪ ⋃ i ∈ s, Q i) ∪ Q a = R ∪ ⋃ i ∈ insert a s, Q i := by
        rw [Finset.set_biUnion_insert]
        ac_rfl
      refine ⟨g, ?_, fun x hx => (hgold (Or.inl hx)).trans (hfid hx), ?_⟩
      · simpa only [hPeq, hQeq] using hg
      · intro i hi x hx
        rcases Finset.mem_insert.mp hi with rfl | his
        · exact hga hx
        · exact (hgold (Or.inr (mem_iUnion₂.mpr ⟨i, his, hx⟩))).trans (hfcap i his hx)
  obtain ⟨f, hf, hfid, hfcap⟩ := hstage Finset.univ
  refine ⟨f, by simpa using hf, hfid, ?_⟩
  intro i t ht
  change f (p i t) = q i t
  rw [hfcap i (Finset.mem_univ i) ((hp i).bijOn.mapsTo ht)]
  change q i (Function.invFunOn (p i) (stdSimplex ℝ (Fin 3)) (p i t)) = q i t
  rw [(hp i).bijOn.invOn_invFunOn.1 ht]

/-- The new whole embedded sphere is a consequence of the complete finite
replacement map, including every original cap boundary parameter. -/
theorem exists_sphere_of_disjoint_caps
    {ι : Type*} [Fintype ι] {S R : Set E} (hS : IsPLSphere 2 S) (hR : IsPolyhedron R)
    (P Q : ι → Set E) (p q : ι → (Fin 3 → ℝ) → E)
    (hp : ∀ i, IsPLHomeomorphOn (p i) (stdSimplex ℝ (Fin 3)) (P i))
    (hq : ∀ i, IsPLHomeomorphOn (q i) (stdSimplex ℝ (Fin 3)) (Q i))
    (hPdis : Pairwise fun i j => Disjoint (P i) (P j))
    (hQdis : Pairwise fun i j => Disjoint (Q i) (Q j))
    (hPR : ∀ i, P i ∩ R = p i '' stdSimplexBoundary 2)
    (hQR : ∀ i, Q i ∩ R = p i '' stdSimplexBoundary 2)
    (hfix : ∀ i, EqOn (q i) (p i) (stdSimplexBoundary 2))
    (hcover : R ∪ ⋃ i, P i = S) :
    IsPLSphere 2 (R ∪ ⋃ i, Q i) ∧
      ∃ f : E → E, IsPLHomeomorphOn f S (R ∪ ⋃ i, Q i) ∧ EqOn f id R ∧
        ∀ i, EqOn (f ∘ p i) (q i) (stdSimplex ℝ (Fin 3)) := by
  obtain ⟨f, hf, hfid, hfcap⟩ :=
    exists_map_of_disjoint_caps hR P Q p q hp hq hPdis hQdis hPR hQR hfix
  rw [hcover] at hf
  exact ⟨hS.of_isPLHomeomorphOn hf, f, hf, hfid, hfcap⟩

end RauzyN4.BingFiniteSphereDiskReplacement
end
end OriginBingFiniteSphereDiskReplacement
/- END BingFiniteSphereDiskReplacement -/


/- BEGIN BingBallSupportedMapHomotopy -/
section OriginBingBallSupportedMapHomotopy
/-! A relative homotopy is produced inside an actual PL ball. The whole
retained set stays fixed. The ball coordinates and homotopy are outputs of
the construction, not geometric data that the caller must supply. -/

noncomputable section
open Set Topology Classical
open scoped ContinuousMap unitInterval
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear

namespace RauzyN4.BingBallSupportedMapHomotopy

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]

/-- If a map changes a closed subset only inside one genuine PL ball,
and agrees with the identity on the retained closed piece, its relative
homotopy is constructed in any set containing the old carrier and ball. -/
theorem exists_homotopy
    {S R D O V : Set E} (hR : IsClosed R) (hD : IsClosed D)
    (hcover : R ∪ D = S) (hO : IsPLBall 3 O) (hDO : D ⊆ O)
    {f : E → E} (hf : ContinuousOn f S) (hfix : EqOn f id R)
    (hfD : MapsTo f D O) (hSV : S ⊆ V) (hOV : O ⊆ V) :
    ∃ H : C(unitInterval × ↥S, E),
      (∀ x : S, H (0, x) = x) ∧
      (∀ x : S, H (1, x) = f x) ∧
      (∀ z, H z ∈ V) ∧
      ∀ (t : unitInterval) (x : S), (x : E) ∈ R → H (t, x) = x := by
  classical
  obtain ⟨b, hb⟩ := hO
  let F : C(↥S, E) := ⟨fun x => f x, continuousOn_iff_continuous_restrict.mp hf⟩
  let X := unitInterval × ↥S
  let ZR : Set X := {z | (z.2 : E) ∈ R}
  let ZD : Set X := {z | (z.2 : E) ∈ D}
  have hval : Continuous (fun z : X => (z.2 : E)) :=
    continuous_subtype_val.comp continuous_snd
  have hfv : Continuous (fun z : X => f z.2) := F.continuous.comp continuous_snd
  have hZR : IsClosed ZR := hR.preimage hval
  have hZD : IsClosed ZD := hD.preimage hval
  have hZcover : ZR ∪ ZD = univ := by
    apply eq_univ_of_forall
    intro z
    exact hcover.symm.subset z.2.property
  let inv : E → (Fin 4 → ℝ) := Function.invFunOn b (stdSimplex ℝ (Fin 4))
  let a : X → (Fin 4 → ℝ) := fun z => inv z.2
  let c : X → (Fin 4 → ℝ) := fun z => inv (f z.2)
  have ha : ContinuousOn a ZD := hb.symm.isPiecewiseAffineOn.continuousOn.comp
    hval.continuousOn (fun z hz => hDO hz)
  have hc : ContinuousOn c ZD := hb.symm.isPiecewiseAffineOn.continuousOn.comp
    hfv.continuousOn (fun z hz => hfD hz)
  let w : X → (Fin 4 → ℝ) := fun z =>
    (1 - (z.1 : ℝ)) • a z + (z.1 : ℝ) • c z
  have hw : ContinuousOn w ZD := by
    exact ((continuousOn_const.sub (continuous_subtype_val.comp continuous_fst).continuousOn).smul ha).add
      ((continuous_subtype_val.comp continuous_fst).continuousOn.smul hc)
  have hwDelta (z : X) (hz : z ∈ ZD) : w z ∈ stdSimplex ℝ (Fin 4) :=
    (convex_stdSimplex ℝ (Fin 4)) (hb.symm.bijOn.mapsTo (hDO hz))
      (hb.symm.bijOn.mapsTo (hfD hz)) (sub_nonneg.mpr z.1.property.2)
      z.1.property.1 (sub_add_cancel 1 (z.1 : ℝ))
  let G : X → E := b ∘ w
  have hG : ContinuousOn G ZD := hb.isPiecewiseAffineOn.continuousOn.comp hw hwDelta
  have hGO (z : X) (hz : z ∈ ZD) : G z ∈ O := hb.bijOn.mapsTo (hwDelta z hz)
  have hGfix (z : X) (hzR : z ∈ ZR) (hzD : z ∈ ZD) : G z = z.2 := by
    have he : f z.2 = (z.2 : E) := hfix hzR
    change b ((1 - (z.1 : ℝ)) • inv z.2 + (z.1 : ℝ) • inv (f z.2)) = z.2
    rw [he, ← add_smul, sub_add_cancel, one_smul]
    exact hb.bijOn.invOn_invFunOn.2 (hDO hzD)
  let H : X → E := fun z => if z ∈ ZD then G z else z.2
  have hHR : EqOn H (fun z : X => (z.2 : E)) ZR := by
    intro z hzR
    dsimp only [H]
    by_cases hzD : z ∈ ZD
    · rw [if_pos hzD]
      exact hGfix z hzR hzD
    · rw [if_neg hzD]
  have hHD : EqOn H G ZD := fun z hz => if_pos hz
  have hHc : Continuous H := by
    apply continuousOn_univ.mp
    rw [← hZcover]
    exact (hval.continuousOn.congr hHR).union_of_isClosed (hG.congr hHD) hZR hZD
  refine ⟨⟨H, hHc⟩, ?_, ?_, ?_, ?_⟩
  · intro x
    by_cases hxD : (x : E) ∈ D
    · change H (0, x) = (x : E)
      rw [hHD hxD]
      change b ((1 - (0 : ℝ)) • inv x + (0 : ℝ) • inv (f x)) = x
      simpa only [sub_zero, one_smul, zero_smul, add_zero] using
        hb.bijOn.invOn_invFunOn.2 (hDO hxD)
    · exact if_neg hxD
  · intro x
    by_cases hxD : (x : E) ∈ D
    · change H (1, x) = f x
      rw [hHD hxD]
      change b ((1 - (1 : ℝ)) • inv x + (1 : ℝ) • inv (f x)) = f x
      simpa only [sub_self, zero_smul, zero_add, one_smul] using
        hb.bijOn.invOn_invFunOn.2 (hfD hxD)
    · have hxR : (x : E) ∈ R := (hcover.symm.subset x.property).resolve_right hxD
      exact (if_neg hxD).trans (hfix hxR).symm
  · intro z
    change H z ∈ V
    by_cases hzD : z ∈ ZD
    · rw [hHD hzD]
      exact hOV (hGO z hzD)
    · change (if z ∈ ZD then G z else (z.2 : E)) ∈ V
      rw [if_neg hzD]
      exact hSV z.2.property
  · intro t x hxR
    exact hHR hxR

end RauzyN4.BingBallSupportedMapHomotopy
end
end OriginBingBallSupportedMapHomotopy
/- END BingBallSupportedMapHomotopy -/


/- BEGIN BingSphereHomotopyBoundedSide -/
section OriginBingSphereHomotopyBoundedSide
/-!
A homotopy avoiding a point preserves its bounded-side membership when the
endpoint is a PL homeomorphic image of an embedded PL sphere.

Essentiality is derived from the already-paid physical radial homotopy
equivalence, not supplied as a premise.  Conversely, a sphere with an exterior
puncture fills by its paid PL Schoenflies ball in the punctured space.
Root owns compilation of this candidate.
-/

noncomputable section
open Set Topology ContinuousMap
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear
open DifferentialGeometry.Homology DifferentialGeometry.LocalDegree

namespace RauzyN4.BingSphereHomotopyBoundedSide

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 6500000

abbrev E3 := EuclideanSpace ℝ (Fin 3)

def puncturedInclusion (S : Set E3) (a : E3) (ha : a ∉ S) :
    C(S, ({a}ᶜ : Set E3)) :=
  ⟨fun x => ⟨x.val, fun h => ha (h ▸ x.property)⟩,
    continuous_subtype_val.subtype_mk _⟩

/-- The actual inclusion of a PL sphere is essential about every point of
its bounded complementary component. -/
theorem puncturedInclusion_not_nullhomotopic
    {S : Set E3} {a : E3} (hS : IsPLSphere 2 S) (ha : a ∉ S)
    (hb : Bornology.IsBounded (connectedComponentIn Sᶜ a)) :
    ¬ (puncturedInclusion S a ha).Nullhomotopic := by
  intro hn
  let radial : C(({a}ᶜ : Set E3), EuclideanSphere 2) :=
    (DifferentialGeometry.Topology.puncturedSpaceSphereHomotopyEquiv E3).toFun.comp
      ⟨fun x => ⟨x.val - a, sub_ne_zero.mpr x.property⟩,
        (continuous_subtype_val.sub continuous_const).subtype_mk _⟩
  have hnradial : (BingSeparatingPLRadial.radial S a ha).Nullhomotopic := by
    have hcompose : radial.comp (puncturedInclusion S a ha) =
        BingSeparatingPLRadial.radial S a ha := by
      apply ContinuousMap.ext
      intro x
      rfl
    rw [← hcompose]
    exact hn.comp_right radial
  obtain ⟨F, hF⟩ := BingSeparatingPLRadial.exists_radial_homotopyEquiv hS ha hb
  have hnF : F.toFun.Nullhomotopic := hF.symm ▸ hnradial
  obtain ⟨c, hc⟩ := hnF.comp_left F.invFun
  have hid : (ContinuousMap.id (EuclideanSphere 2)).Nullhomotopic :=
    ⟨c, F.right_inv.symm.trans hc⟩
  obtain ⟨c, ⟨H⟩⟩ := hid
  have hdeg := euclideanSphereDegree_eq_of_homotopy H
  rw [euclideanSphereDegree_id, euclideanSphereDegree_const] at hdeg
  exact one_ne_zero hdeg

/-- A nontrivial punctured inclusion puts the puncture in the bounded
complementary component.  The exterior case has an actual filling ball
avoiding the puncture and is therefore nullhomotopic. -/
theorem bounded_component_of_puncturedInclusion_not_nullhomotopic
    {S : Set E3} {a : E3} (hS : IsPLSphere 2 S) (ha : a ∉ S)
    (hn : ¬ (puncturedInclusion S a ha).Nullhomotopic) :
    Bornology.IsBounded (connectedComponentIn Sᶜ a) := by
  obtain ⟨D, hD, hfront, hDbounded, hcover, hdis, -, -, -⟩ :=
    hS.exists_isPLBall_complement_components
  have haCases : a ∈ interior D ∪ Dᶜ := by
    rw [← hcover]
    exact ha
  rcases haCases with haD | haD
  · have hsub : connectedComponentIn Sᶜ a ⊆ interior D ∪ Dᶜ :=
      (connectedComponentIn_subset Sᶜ a).trans hcover.subset
    rcases isPreconnected_connectedComponentIn.subset_or_subset
      isOpen_interior hD.isPolyhedron.isClosed.isOpen_compl hdis hsub with hci | hco
    · exact hDbounded.subset (hci.trans interior_subset)
    · exact False.elim
        ((hco (mem_connectedComponentIn ha)) (interior_subset haD))
  · have hSD : S ⊆ D :=
      hfront.symm.subset.trans hD.isPolyhedron.isClosed.frontier_subset
    have hDpuncture : D ⊆ ({a}ᶜ : Set E3) := by
      intro x hx hxa
      exact haD (hxa ▸ hx)
    have hnull := hD.nullhomotopic_inclusion hSD hDpuncture
    exact False.elim (hn hnull)

/-- A concrete homotopy from the old sphere inclusion to its PL image,
avoiding `a` throughout, preserves bounded-side membership.  The PL sphere
property of the target is derived from the supplied PL homeomorphism. -/
theorem bounded_component_preserved
    {S T : Set E3} {a : E3} (hS : IsPLSphere 2 S) (ha : a ∉ S)
    (hb : Bornology.IsBounded (connectedComponentIn Sᶜ a))
    {f : E3 → E3} (hf : IsPLHomeomorphOn f S T)
    (H : C(unitInterval × S, E3))
    (hzero : ∀ x : S, H (0, x) = x.val)
    (hone : ∀ x : S, H (1, x) = f x.val)
    (havoid : ∀ z, H z ≠ a) :
    a ∉ T ∧ Bornology.IsBounded (connectedComponentIn Tᶜ a) := by
  have haT : a ∉ T := by
    intro haT
    obtain ⟨x, hxS, hfx⟩ := hf.bijOn.surjOn haT
    exact havoid (1, ⟨x, hxS⟩) ((hone ⟨x, hxS⟩).trans hfx)
  have hT : IsPLSphere 2 T := hS.of_isPLHomeomorphOn hf
  let j : C(S, T) :=
    ⟨fun x => ⟨f x.val, hf.bijOn.mapsTo x.property⟩,
      hf.isPiecewiseAffineOn.continuousOn.domRestrict.subtype_mk _⟩
  let L : (puncturedInclusion S a ha).Homotopy
      ((puncturedInclusion T a haT).comp j) :=
    { toFun := fun z => ⟨H z, havoid z⟩
      continuous_toFun := H.continuous.subtype_mk _
      map_zero_left := fun x => Subtype.ext (hzero x)
      map_one_left := fun x => Subtype.ext (hone x) }
  refine ⟨haT, bounded_component_of_puncturedInclusion_not_nullhomotopic hT haT ?_⟩
  intro hn
  obtain ⟨c, hc⟩ := hn.comp_left j
  exact puncturedInclusion_not_nullhomotopic hS ha hb
    ⟨c, (show (puncturedInclusion S a ha).Homotopic _ from ⟨L⟩).trans hc⟩

/-- The preserved bounded component is the interior of an actual PL ball. -/
theorem exists_ball_of_bounded_component
    {S : Set E3} {a : E3} (hS : IsPLSphere 2 S) (ha : a ∉ S)
    (hb : Bornology.IsBounded (connectedComponentIn Sᶜ a)) :
    ∃ B : Set E3, IsPLBall 3 B ∧ frontier B = S ∧ a ∈ interior B := by
  obtain ⟨B, hB, hfront, -, hcover, -, -, hBoutside, hBunbounded⟩ :=
    hS.exists_isPLBall_complement_components
  refine ⟨B, hB, hfront, ?_⟩
  have haCases : a ∈ interior B ∪ Bᶜ := by rw [← hcover]; exact ha
  rcases haCases with haB | haB
  · exact haB
  · apply False.elim
    apply hBunbounded
    have hsub : Bᶜ ⊆ Sᶜ := by rw [hcover]; exact subset_union_right
    exact hb.subset (hBoutside.isPreconnected.subset_connectedComponentIn haB hsub)

end RauzyN4.BingSphereHomotopyBoundedSide
end
end OriginBingSphereHomotopyBoundedSide
/- END BingSphereHomotopyBoundedSide -/


/- BEGIN BingPLBallExterior -/
section OriginBingPLBallExterior
/-!
Exterior and containment consequences of actual PL balls.  Every import is
present in the accepted object overlay.  In particular this file does not
load the unbound modern Section34CompressionPocket module.

Root owns compilation of this candidate.
-/

noncomputable section
open Set Topology
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear

namespace RauzyN4.BingPLBallExterior

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 6500000

abbrev E3 := EuclideanSpace ℝ (Fin 3)

theorem isConnected_compl {B : Set E3} (hB : IsPLBall 3 B) : IsConnected Bᶜ := by
  have hc : IsClosed B := hB.isPolyhedron.isClosed
  have hcompact : IsCompact B := hB.isPolyhedron.isCompact
  exact isConnected_compl_of_isBicollared_frontier hc
    (hcompact.of_isClosed_subset isClosed_frontier hc.frontier_subset)
    hB.isPLSphere_frontier.isConnected hB.interior_nonempty
    (nonempty_compl.mpr hcompact.ne_univ) hB.isBicollared_frontier

theorem subset_of_compact_frontier_subset {A B : Set E3}
    (hA : IsCompact A) (hB : IsPLBall 3 B) (hfront : frontier A ⊆ B) : A ⊆ B :=
  subset_of_isCompact_of_frontier_subset_of_isPreconnected_compl hA
    hB.isPolyhedron.isCompact (isConnected_compl hB).isPreconnected hfront

theorem subset_interior_of_compact_frontier_subset {A B : Set E3}
    (hA : IsCompact A) (hB : IsPLBall 3 B) (hfront : frontier A ⊆ interior B) :
    A ⊆ interior B := by
  have hAB : A ⊆ B := subset_of_compact_frontier_subset hA hB
    (hfront.trans interior_subset)
  intro x hxA
  by_cases hxfront : x ∈ frontier A
  · exact hfront hxfront
  · exact interior_mono hAB ((mem_interior_iff_notMem_frontier hxA).mpr hxfront)

/-- A separator of two exterior points cannot be wholly contained in the
interior of the PL ball.  This supplies the nonempty retained side needed by
the finite intrinsic disk-cover producer. -/
theorem outside_room_nonempty_of_separates
    {T O : Set E3} (hO : IsPLBall 3 O) {a b : E3}
    (hsep : Separates T {a} {b}) (haO : a ∉ O) (hbO : b ∉ O) :
    (T \ interior O).Nonempty := by
  by_contra hn
  have hTO : T ⊆ interior O := by
    intro x hxT
    by_contra hxO
    exact hn ⟨x, hxT, hxO⟩
  have hsub : Oᶜ ⊆ Tᶜ := by
    intro x hxO hxT
    exact hxO (interior_subset (hTO hxT))
  have hbcomp : b ∈ connectedComponentIn Tᶜ a :=
    (isConnected_compl hO).isPreconnected.subset_connectedComponentIn haO hsub hbO
  exact hsep.not_mem_connectedComponentIn (mem_singleton a) (mem_singleton b) hbcomp

/-- A small sphere separating `a` from a point outside the outer ball gives
an actual filling ball in the same outer interior, containing `a`. -/
theorem exists_capturing_ball_of_separation
    {T W : Set E3} (hT : IsPLSphere 2 T) (hW : IsPLBall 3 W)
    (hTW : T ⊆ interior W) {a b : E3}
    (ha : a ∉ T) (hbW : b ∉ W) (hsep : Separates T {a} {b}) :
    ∃ B : Set E3, IsPLBall 3 B ∧ frontier B = T ∧ a ∈ interior B ∧
      B ⊆ interior W ∧ Bornology.IsBounded (connectedComponentIn Tᶜ a) := by
  obtain ⟨B, hB, hfront, hbounded, hcover, hdis, -, houtside, -⟩ :=
    hT.exists_isPLBall_complement_components
  have hBW : B ⊆ interior W := subset_interior_of_compact_frontier_subset
    hB.isPolyhedron.isCompact hW (hfront.subset.trans hTW)
  have hbB : b ∈ Bᶜ := fun h => hbW (interior_subset (hBW h))
  have haCases : a ∈ interior B ∪ Bᶜ := by rw [← hcover]; exact ha
  have haB : a ∈ interior B := by
    rcases haCases with haB | haB
    · exact haB
    · apply False.elim
      have hsub : Bᶜ ⊆ Tᶜ := by rw [hcover]; exact subset_union_right
      have hbcomp : b ∈ connectedComponentIn Tᶜ a :=
        houtside.isPreconnected.subset_connectedComponentIn haB hsub hbB
      exact hsep.not_mem_connectedComponentIn (mem_singleton a) (mem_singleton b) hbcomp
  have hcsub : connectedComponentIn Tᶜ a ⊆ interior B ∪ Bᶜ :=
    (connectedComponentIn_subset Tᶜ a).trans hcover.subset
  have hcB : connectedComponentIn Tᶜ a ⊆ B := by
    rcases isPreconnected_connectedComponentIn.subset_or_subset isOpen_interior
      hB.isPolyhedron.isClosed.isOpen_compl hdis hcsub with hi | ho
    · exact hi.trans interior_subset
    · exact False.elim ((ho (mem_connectedComponentIn ha)) (interior_subset haB))
  exact ⟨B, hB, hfront, haB, hBW, hbounded.subset hcB⟩

end RauzyN4.BingPLBallExterior
end
end OriginBingPLBallExterior
/- END BingPLBallExterior -/


/- BEGIN BingTerminalSphereInBall -/
section OriginBingTerminalSphereInBall
/-!
Terminal compression in the interior of a genuine PL three-ball.  Its finite
outside cover is produced by triangulating the actual polyhedral difference;
the convex faces suffice for the paid terminal-compression theorem.  No
transverse sphere wall, planar outside-piece decomposition, or finite cover is
an external premise.  Contractibility of the open room is proved from actual
PL ball coordinates.

Root owns compilation of this candidate.
-/

noncomputable section
open Set Topology ContinuousMap
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear

namespace RauzyN4.BingTerminalSphereInBall

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 6500000

abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- The open interior, not only the closed PL ball, is contractible. -/
theorem contractibleSpace_interior {O : Set E3} (hO : IsPLBall 3 O) :
    ContractibleSpace (interior O) := by
  classical
  obtain ⟨b, hb⟩ := hO
  let inv : E3 → (Fin 4 → ℝ) := Function.invFunOn b (stdSimplex ℝ (Fin 4))
  have hinv (y : interior O) : inv y.val ∈ openSimplex (stdVertices 2) := by
    obtain ⟨x, hx, hxy⟩ := hb.image_openSimplex_eq_interior.symm.subset y.property
    rw [← hxy]
    change Function.invFunOn b (stdSimplex ℝ (Fin 4)) (b x) ∈ _
    rw [hb.bijOn.invOn_invFunOn.1 (openSimplex_stdVertices_subset_stdSimplex hx)]
    exact hx
  let e : ↥(openSimplex (stdVertices 2)) ≃ₜ ↥(interior O) :=
    { toFun := fun x => ⟨b x.val,
        hb.image_openSimplex_eq_interior.subset (mem_image_of_mem b x.property)⟩
      invFun := fun y => ⟨inv y.val, hinv y⟩
      left_inv := fun x => Subtype.ext
        (hb.bijOn.invOn_invFunOn.1 (openSimplex_stdVertices_subset_stdSimplex x.property))
      right_inv := fun y => Subtype.ext
        (hb.bijOn.invOn_invFunOn.2 (interior_subset y.property))
      continuous_toFun :=
        (hb.isPiecewiseAffineOn.continuousOn.mono
          openSimplex_stdVertices_subset_stdSimplex).domRestrict.subtype_mk _
      continuous_invFun :=
        (hb.symm.isPiecewiseAffineOn.continuousOn.mono
          interior_subset).domRestrict.subtype_mk _ }
  letI : ContractibleSpace (openSimplex (stdVertices 2)) :=
    (convex_openSimplex (stdVertices 2)).contractibleSpace
      ⟨stdCenter 2, stdCenter_mem_openSimplex 2⟩
  exact e.symm.contractibleSpace

/-- Actual terminal sphere and its intrinsic circle kernel.  The finite
outside cover and the ambient nullhomotopies are constructed internally. -/
theorem exists_terminal_sphere_with_intrinsic_circle_kernel
    {S O : Set E3} (hS : IsPLSphere 2 S) (hO : IsPLBall 3 O)
    {a b : E3} (hsep : Separates S {a} {b}) (haO : a ∉ O) (hbO : b ∉ O) :
    ∃ T : Set E3, IsPLSphere 2 T ∧ T ⊆ S ∪ interior O ∧
      Separates T {a} {b} ∧
      (∀ gamma : C(loopCircle, ↥(T ∩ interior O)), gamma.Nullhomotopic) ∧
      ∀ {J : Set E3} (_ : IsPLSphere 1 J) (hJT : J ⊆ T ∩ interior O),
        (⟨Set.inclusion hJT, continuous_inclusion hJT⟩ :
          C(J, ↥(T ∩ interior O))).Nullhomotopic := by
  classical
  have hP : IsPolyhedron (S \ interior O) :=
    hS.isPolyhedron.sdiff_interior_of_isPLBall hO
  obtain ⟨L, hLfin, hLspace⟩ := hP.exists_simplicialComplex
  letI : Finite L.faces := hLfin.to_subtype
  letI : Fintype L.faces := Fintype.ofFinite L.faces
  let pieces : L.faces → Set E3 := fun s => convexHull ℝ (s.val : Set E3)
  have hpieces : ∀ i ∈ (Finset.univ : Finset L.faces), IsPreconnected (pieces i) := by
    intro i _
    exact (convex_convexHull ℝ (i.val : Set E3)).isPreconnected
  have houtside : S \ interior O = ⋃ i ∈ (Finset.univ : Finset L.faces), pieces i := by
    rw [← hLspace]
    apply Subset.antisymm
    · intro x hx
      obtain ⟨s, hs, hxs⟩ := L.mem_space_iff.mp hx
      exact mem_iUnion₂.mpr ⟨⟨s, hs⟩, Finset.mem_univ _, hxs⟩
    · intro x hx
      obtain ⟨i, -, hxi⟩ := mem_iUnion₂.mp hx
      exact L.mem_space_iff.mpr ⟨i.val, i.property, hxi⟩
  obtain ⟨T, kept, R, hT, hTsub, -, -, -, hsepT, hreflect, -⟩ :=
    BingFiniteSeparatingCompressionSaturatedControl.exists_terminal_sphere_preserving_all_saturated_loop_controls
      Finset.univ pieces S (interior O) hS isOpen_interior hpieces houtside hsep
      (fun h => haO (interior_subset h)) (fun h => hbO (interior_subset h))
  letI : ContractibleSpace (interior O) := contractibleSpace_interior hO
  have hnull (gamma : C(loopCircle, ↥(T ∩ interior O))) : gamma.Nullhomotopic := by
    apply (hreflect gamma).mp
    let j : C(↥(T ∩ interior O), ↥(interior O)) :=
      ⟨Set.inclusion inter_subset_right, continuous_inclusion inter_subset_right⟩
    simpa using (id_nullhomotopic (interior O)).comp_left (j.comp gamma)
  refine ⟨T, hT, hTsub, hsepT, hnull, ?_⟩
  intro J hJ hJT
  obtain ⟨p⟩ := nonempty_homeomorph_loopCircle_of_isPLSphere_one hJ
  let j : C(J, ↥(T ∩ interior O)) := ⟨Set.inclusion hJT, continuous_inclusion hJT⟩
  have hn := (hnull (j.comp (p : C(loopCircle, J)))).comp_left
    (p.symm : C(J, loopCircle))
  have heq : (j.comp (p : C(loopCircle, J))).comp (p.symm : C(J, loopCircle)) = j := by
    ext x
    simp
  rw [heq] at hn
  exact hn

end RauzyN4.BingTerminalSphereInBall
end
end OriginBingTerminalSphereInBall
/- END BingTerminalSphereInBall -/


/- BEGIN BingNestedOneSideEngulfing -/
section OriginBingNestedOneSideEngulfing
/-!
Nested-room local engulfing.  The small ball controls contact with one actual
original disk; the larger ball contains that entire contact disk and carries
all cap repairs and their relative homotopy.  Terminal compression, finite
intrinsic disk extraction, same-side exact repairs, finite disjointness,
whole-sphere PL gluing, homotopy, side selection, and connected-set capture
are all performed in the proof.

No cap family, general-position condition, homotopy, local kernel, or filling
ball is supplied to the main theorem.  Root owns compilation.
-/

noncomputable section
open Set Topology Classical ContinuousMap
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear

namespace RauzyN4.BingNestedOneSideEngulfing

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 9000000

abbrev E3 := EuclideanSpace ℝ (Fin 3)
abbrev S2 := BingClosedSideRepair.SourceSphere
abbrev Side (e : C(S2, E3)) (a : E3) := connectedComponentIn (range e)ᶜ a

-- Preserve the concrete instance used in the paid closed-side signature.
private abbrev euclideanDecidableEq : DecidableEq E3 := inferInstance
local instance : DecidableEq E3 := Classical.decEq E3

/-- The individual paid open-side repair and the whole finite disjoint-cap
producer are composed with the original complete boundary parameters. -/
theorem exists_disjoint_open_side_caps
    {ι : Type*} [Fintype ι]
    (e : C(S2, E3)) (he : IsEmbedding e) (a : E3) (ha : a ∈ (range e)ᶜ)
    (hfill : BingCircleControl.SmallCircleFilling (range e)ᶜ)
    (P : ι → Set E3) (p : ι → (Fin 3 → ℝ) → E3)
    (hp : ∀ i, IsPLHomeomorphOn (p i) (stdSimplex ℝ (Fin 3)) (P i))
    (d : C(PathDisk.Disk, E3)) (hd : IsEmbedding d) (hdSigma : range d ⊆ range e)
    {R N : Set E3} (hR : IsClosed R) (hN : IsOpen N)
    (hRside : R ⊆ Side e a) (hRSigma : Disjoint R (range e))
    (hPR : ∀ i, P i ∩ R = p i '' stdSimplexBoundary 2)
    (hcontact : ∀ i, P i ∩ range e ⊆ range d)
    (hPN : ∀ i, P i ⊆ N) (hdN : range d ⊆ N)
    (hrims : Pairwise fun i j => Disjoint (p i '' stdSimplexBoundary 2)
      (p j '' stdSimplexBoundary 2)) :
    ∃ (Q : ι → Set E3) (q : ι → (Fin 3 → ℝ) → E3),
      (∀ i, IsPLHomeomorphOn (q i) (stdSimplex ℝ (Fin 3)) (Q i)) ∧
      (∀ i, Q i ⊆ Side e a ∩ N) ∧
      (∀ i, EqOn (q i) (p i) (stdSimplexBoundary 2)) ∧
      (∀ i, Q i ∩ R = p i '' stdSimplexBoundary 2) ∧
      Pairwise fun i j => Disjoint (Q i) (Q j) := by
  classical
  have htri (i : ι) : ∃ L : Geometry.SimplicialComplex ℝ E3,
      L.faces.Finite ∧ L.space = P i :=
    (show IsPLBall 2 (P i) from ⟨p i, hp i⟩).isPolyhedron.exists_simplicialComplex
  choose L hLfin hLspace using htri
  letI : ∀ i, Finite (L i).faces := fun i => (hLfin i).to_subtype
  have hLball (i : ι) : IsPLBall 2 (L i).space :=
    (hLspace i).symm ▸ (show IsPLBall 2 (P i) from ⟨p i, hp i⟩)
  have hrim (i : ι) : p i '' stdSimplexBoundary 2 = (boundaryComplex 2 (L i)).space :=
    (hp i).image_stdSimplexBoundary_eq_boundaryComplex (L i) (hLspace i)
  have hstd : IsPLSphere 1 (stdSimplexBoundary 2) := by
    simpa only [simplexBoundary_stdVertices_space] using isPLSphere_simplexBoundary_std 1
  have hgamma (i : ι) : IsPLHomeomorphOn (p i) (stdSimplexBoundary 2)
      (boundaryComplex 2 (L i)).space := by
    rw [← hrim i]
    exact (hp i).restrict hstd.isPolyhedron (fun _ hx => hx.1)
  have hfront : frontier (Side e a) = range e :=
    BingSphereSideFrontier.euclidean_frontier_component_eq_range e he ha
  have hdside : range d ⊆ closure (Side e a) := hdSigma.trans
    (BingSphereSideFrontier.euclidean_range_subset_closure_component e he ha)
  have hrimR (i : ι) : (boundaryComplex 2 (L i)).space ⊆ R :=
    (hrim i).symm.subset.trans ((hPR i).symm.subset.trans inter_subset_right)
  have hboundary (i : ι) : (boundaryComplex 2 (L i)).space =
      (@boundaryComplex E3 _ _ euclideanDecidableEq 2 (L i)).space :=
    congrArg (fun inst : DecidableEq E3 =>
      (@boundaryComplex E3 _ _ inst 2 (L i)).space)
      (Subsingleton.elim (inferInstance : DecidableEq E3) euclideanDecidableEq)
  have hsingle (i : ι) : ∃ (Q : Set E3) (q : (Fin 3 → ℝ) → E3),
      IsPLHomeomorphOn q (stdSimplex ℝ (Fin 3)) Q ∧ Q ⊆ Side e a ∩ N ∧
      EqOn q (p i) (stdSimplexBoundary 2) ∧ Q ∩ R = p i '' stdSimplexBoundary 2 := by
    have hLc : (L i).space ∩ frontier (Side e a) ⊆ range d := by
      rw [hLspace i, hfront]
      exact hcontact i
    have hCd : Disjoint (boundaryComplex 2 (L i)).space (range d) := by
      apply disjoint_left.mpr
      intro x hxC hxd
      exact disjoint_left.mp hRSigma (hrimR i hxC) (hdSigma hxd)
    have hLR : (L i).space ∩ R ⊆ (boundaryComplex 2 (L i)).space := by
      rw [hLspace i, hPR i, hrim i]
    have hdR : range d ∩ R ⊆ (boundaryComplex 2 (L i)).space := by
      rintro x ⟨hxd, hxR⟩
      exact False.elim (disjoint_left.mp hRSigma hxR (hdSigma hxd))
    obtain ⟨Q, q, hq, hQside, hQN, hQR, hqfix⟩ :=
      BingClosedSideRepair.exists_embedded_open_side_repair_exact_trace
        e he a hfill (L i) (hLball i) (p i)
        (by simpa only [hboundary i] using hgamma i) d hd hLc hdside
        (by simpa only [hboundary i] using (hrimR i).trans hRside)
        (by simpa only [hboundary i] using hCd) R N hR hN
        (by simpa only [hboundary i] using hrimR i)
        (by simpa only [hboundary i] using hLR)
        (by simpa only [hboundary i] using hdR)
        ((hLspace i).subset.trans (hPN i)) hdN
    exact ⟨Q, q, hq, fun x hx => ⟨hQside hx, hQN hx⟩, hqfix,
      hQR.trans ((hboundary i).symm.trans (hrim i).symm)⟩
  choose A u hu hAU hufix hAR using hsingle
  have hUrim (i : ι) : u i '' stdSimplexBoundary 2 = p i '' stdSimplexBoundary 2 :=
    (hufix i).image_eq
  have hArim (i : ι) : A i ∩ R = u i '' stdSimplexBoundary 2 :=
    (hAR i).trans (hUrim i).symm
  have hUdis : Pairwise fun i j => Disjoint (u i '' stdSimplexBoundary 2)
      (u j '' stdSimplexBoundary 2) := by
    intro i j hij
    rw [hUrim i, hUrim j]
    exact hrims hij
  have hSideOpen : IsOpen (Side e a) :=
    (isCompact_range e.continuous).isClosed.isOpen_compl.connectedComponentIn
  obtain ⟨Q, q, hq, hQU, hqfix, hQR, hdis⟩ :=
    BingFiniteProperDiskFamily.exists_disjoint_clean_cap_family A u hu hR
      (hSideOpen.inter hN) hAU hArim hUdis
  exact ⟨Q, q, hq, hQU, fun i => (hqfix i).trans (hufix i),
    fun i => (hQR i).trans (hUrim i), hdis⟩

private theorem compact_subset_bounded_region
    {A I : Set E3} (hA : IsCompact A) (hI : Bornology.IsBounded I)
    (hIc : IsPreconnected Iᶜ) (hfront : frontier A ⊆ I) : A ⊆ I := by
  intro x hxA
  by_contra hxI
  have hxint : x ∈ interior A :=
    (mem_interior_iff_notMem_frontier hxA).mpr (fun h => hxI (hfront h))
  have hcomp : Iᶜ ⊆ interior A :=
    subset_interior_of_isPreconnected_of_disjoint_frontier hIc
      (disjoint_compl_left.mono_right hfront) ⟨x, hxI, hxint⟩
  have hbound : Bornology.IsBounded (univ : Set E3) :=
    (hI.union hA.isBounded).subset (by
      intro y _
      by_cases hy : y ∈ I
      · exact Or.inl hy
      · exact Or.inr (interior_subset (hcomp hy)))
  exact NormedSpace.unbounded_univ ℝ E3 hbound

private theorem ball_in_chosen_component
    (e : C(S2, E3)) {I B : Set E3} {a b r : E3}
    (hIeq : I = Side e a) (haI : a ∈ I) (hbI : b ∈ I)
    (hIbounded : Bornology.IsBounded I) (hIcompl : IsPreconnected Iᶜ)
    (hB : IsPLBall 3 B) (haB : a ∈ interior B) (hbB : b ∉ B)
    (hfront : frontier B ⊆ Side e r) : B ⊆ I := by
  have hIpre : IsPreconnected I := by
    rw [hIeq]
    exact isPreconnected_connectedComponentIn
  have hmeet : (I ∩ frontier B).Nonempty := by
    by_contra hn
    have hd : Disjoint I (frontier B) :=
      disjoint_iff_inter_eq_empty.mpr (not_nonempty_iff_eq_empty.mp hn)
    have hInt : I ⊆ interior B :=
      subset_interior_of_isPreconnected_of_disjoint_frontier hIpre hd ⟨a, haI, haB⟩
    exact hbB (interior_subset (hInt hbI))
  obtain ⟨x, hxI, hxfront⟩ := hmeet
  have hxside : x ∈ Side e r := hfront hxfront
  have hxchosen : x ∈ Side e a := hIeq.subset hxI
  have hside : Side e r = I := by
    rw [hIeq]
    exact (connectedComponentIn_eq hxside).trans (connectedComponentIn_eq hxchosen).symm
  have hfrontI : frontier B ⊆ I := hfront.trans hside.subset
  exact compact_subset_bounded_region hB.isPolyhedron.isCompact hIbounded hIcompl hfrontI

/-- Complete generic local inside-ball production from concrete nested rooms.
The actual original-object specialization supplies the rooms and the ordinary
connected/bounded complementary-side facts. -/
theorem exists_inside_ball_of_nested_rooms
    (e : C(BingClosedSideRepair.SourceSphere, E3)) (he : IsEmbedding e)
    (hfill : BingCircleControl.SmallCircleFilling (range e)ᶜ)
    {S C O W I K : Set E3}
    (hS : IsPLSphere 2 S) (hC : IsPLBall 3 C) (hO : IsPLBall 3 O) (hW : IsPLBall 3 W)
    (d : C(PathDisk.Disk, E3)) (hd : IsEmbedding d) (hdSigma : range d ⊆ range e)
    (hScontact : S ∩ range e ⊆ interior C) (hCcontact : C ∩ range e ⊆ range d)
    (hCO : C ⊆ interior O) (hdO : range d ⊆ interior O)
    (hSW : S ⊆ interior W) (hOW : O ⊆ interior W)
    {a b : E3} (hK : IsConnected K) (haK : a ∈ K) (hKsupport : Disjoint K (S ∪ O))
    (hsep : Separates S {a} {b}) (hbW : b ∉ W)
    (hIeq : I = connectedComponentIn (range e)ᶜ a) (haI : a ∈ I) (hbI : b ∈ I)
    (hIbounded : Bornology.IsBounded I) (hIcompl : IsPreconnected Iᶜ) :
    ∃ B : Set E3, IsPLBall 3 B ∧ K ⊆ interior B ∧ B ⊆ I ∩ interior W := by
  classical
  have haO : a ∉ O := fun h => disjoint_left.mp hKsupport haK (Or.inr h)
  have hbO : b ∉ O := fun h => hbW (interior_subset (hOW h))
  have haC : a ∉ C := fun h => haO (interior_subset (hCO h))
  have hbC : b ∉ C := fun h => hbO (interior_subset (hCO h))
  obtain ⟨T, hT, hTsub, hTsep, -, hTcircle⟩ :=
    BingTerminalSphereInBall.exists_terminal_sphere_with_intrinsic_circle_kernel
      hS hC hsep haC hbC
  have hTsupport : T ⊆ S ∪ O := by
    intro x hx
    rcases hTsub hx with hxS | hxC
    · exact Or.inl hxS
    · exact Or.inr (interior_subset (hCO (interior_subset hxC)))
  have hTW : T ⊆ interior W := by
    intro x hx
    rcases hTsupport hx with hxS | hxO
    · exact hSW hxS
    · exact hOW hxO
  have haT : a ∉ T := fun h => disjoint_left.mp hKsupport haK (hTsupport h)
  have hproper : (T \ interior C).Nonempty :=
    BingPLBallExterior.outside_room_nonempty_of_separates hC hTsep haC hbC
  let Trace := T ∩ range e
  have hTraceCompact : IsCompact Trace :=
    hT.isPolyhedron.isCompact.inter_right (isCompact_range e.continuous).isClosed
  have hTraceC : Trace ⊆ T ∩ interior C := by
    intro x hx
    refine ⟨hx.1, ?_⟩
    rcases hTsub hx.1 with hxS | hxC
    · exact hScontact ⟨hxS, hx.2⟩
    · exact hxC
  have hTd : T ∩ range e ⊆ range d := by
    intro x hx
    exact hCcontact ⟨interior_subset (hTraceC hx).2, hx.2⟩
  obtain ⟨n, P, p, hp, hPTC, hPdis, hTraceCover, -, -, -⟩ :=
    BingFiniteTraceDiskCover.exists_disjoint_disk_cover hT isOpen_interior
      hTraceCompact hTraceC hproper hTcircle
  have hPT (i : Fin n) : P i ⊆ T := (hPTC i).trans inter_subset_left
  have hPC (i : Fin n) : P i ⊆ interior C := (hPTC i).trans inter_subset_right
  let R := T \ ⋃ i, P i \ p i '' stdSimplexBoundary 2
  obtain ⟨hRclosed, hRT, hRTrace, hTcover, hPR⟩ :=
    BingFiniteTraceDiskCover.retained_exact_trace hT P p hp hPT hPdis hTraceCover
  have hRpoly : IsPolyhedron R :=
    BingFiniteSphereRetainedPolyhedron.retained_isPolyhedron hT P p hp hPT
  have hRconn : IsConnected R :=
    BingFiniteSphereRetainedConnected.retained_isConnected hT P p hp hPT hPC hPdis hproper
  have hRSigma : Disjoint R (range e) := by
    apply disjoint_left.mpr
    intro x hxR hxSigma
    exact disjoint_left.mp hRTrace hxR ⟨hRT hxR, hxSigma⟩
  obtain ⟨r, hrR⟩ := hRconn.nonempty
  have hrSigma : r ∈ (range e)ᶜ := fun h => disjoint_left.mp hRSigma hrR h
  have hRside : R ⊆ Side e r := hRconn.isPreconnected.subset_connectedComponentIn
    hrR (fun x hxR h => disjoint_left.mp hRSigma hxR h)
  have hrimP (i : Fin n) : p i '' stdSimplexBoundary 2 ⊆ P i := by
    rintro _ ⟨x, hx, rfl⟩
    exact (hp i).bijOn.mapsTo hx.1
  have hrims : Pairwise fun i j => Disjoint (p i '' stdSimplexBoundary 2)
      (p j '' stdSimplexBoundary 2) := by
    intro i j hij
    exact (hPdis hij).mono (hrimP i) (hrimP j)
  have hPO (i : Fin n) : P i ⊆ interior O :=
    (hPC i).trans (interior_subset.trans hCO)
  obtain ⟨Q, q, hq, hQU, hqfix, hQR, hQdis⟩ :=
    exists_disjoint_open_side_caps e he r hrSigma hfill P p hp d hd hdSigma
      hRclosed isOpen_interior hRside hRSigma hPR
      (fun i x hx => hTd ⟨hPT i hx.1, hx.2⟩) hPO hdO hrims
  obtain ⟨hZ, f, hf, hfix, hcap⟩ :=
    BingFiniteSphereDiskReplacement.exists_sphere_of_disjoint_caps hT hRpoly
      P Q p q hp hq hPdis hQdis hPR hQR hqfix hTcover.symm
  let Z := R ∪ ⋃ i, Q i
  have hZside : Z ⊆ Side e r := by
    rintro x (hxR | hxQ)
    · exact hRside hxR
    · obtain ⟨i, hxi⟩ := mem_iUnion.mp hxQ
      exact (hQU i hxi).1
  have hZsupport : Z ⊆ S ∪ O := by
    rintro x (hxR | hxQ)
    · exact hTsupport (hRT hxR)
    · obtain ⟨i, hxi⟩ := mem_iUnion.mp hxQ
      exact Or.inr (interior_subset (hQU i hxi).2)
  have hZW : Z ⊆ interior W := by
    intro x hx
    rcases hZsupport hx with hxS | hxO
    · exact hSW hxS
    · exact hOW hxO
  let Dall := ⋃ i, P i
  have hDallClosed : IsClosed Dall := isClosed_iUnion_of_finite fun i =>
    (show IsPLBall 2 (P i) from ⟨p i, hp i⟩).isPolyhedron.isClosed
  have hDallO : Dall ⊆ O := by
    intro x hx
    obtain ⟨i, hxi⟩ := mem_iUnion.mp hx
    exact interior_subset (hPO i hxi)
  have hfDO : MapsTo f Dall O := by
    intro x hx
    obtain ⟨i, hxi⟩ := mem_iUnion.mp hx
    obtain ⟨t, ht, rfl⟩ := (hp i).bijOn.surjOn hxi
    have hft : f (p i t) = q i t := by
      simpa only [Function.comp_apply] using hcap i ht
    rw [hft]
    exact interior_subset (hQU i ((hq i).bijOn.mapsTo ht)).2
  obtain ⟨H, hzero, hone, hHrange, -⟩ :=
    BingBallSupportedMapHomotopy.exists_homotopy hRclosed hDallClosed hTcover.symm
      hO hDallO hf.isPiecewiseAffineOn.continuousOn hfix hfDO
      (subset_union_left : T ⊆ T ∪ O) (subset_union_right : O ⊆ T ∪ O)
  have hHmiss : ∀ z, H z ∉ K := by
    intro z hzK
    have hmem : H z ∈ S ∪ O := by
      rcases hHrange z with hzT | hzO
      · exact hTsupport hzT
      · exact Or.inr hzO
    exact disjoint_left.mp hKsupport hzK hmem
  have hHavoid : ∀ z, H z ≠ a := by
    intro z hz
    apply hHmiss z
    rw [hz]
    exact haK
  obtain ⟨_, _, _, _, _, hTbounded⟩ :=
    BingPLBallExterior.exists_capturing_ball_of_separation hT hW hTW haT hbW hTsep
  obtain ⟨haZ, hZbounded⟩ :=
    BingSphereHomotopyBoundedSide.bounded_component_preserved hT haT hTbounded
      hf H hzero hone hHavoid
  obtain ⟨B, hB, hfront, haB⟩ :=
    BingSphereHomotopyBoundedSide.exists_ball_of_bounded_component hZ haZ hZbounded
  have hBW : B ⊆ interior W :=
    BingPLBallExterior.subset_interior_of_compact_frontier_subset
      hB.isPolyhedron.isCompact hW (hfront.subset.trans hZW)
  have hbB : b ∉ B := fun h => hbW (interior_subset (hBW h))
  have hBI : B ⊆ I := ball_in_chosen_component e hIeq haI hbI hIbounded hIcompl
    hB haB hbB (hfront.subset.trans hZside)
  have hKfront : Disjoint K (frontier B) := by
    apply disjoint_left.mpr
    intro x hxK hxfront
    exact disjoint_left.mp hKsupport hxK (hZsupport (hfront.subset hxfront))
  have hKinside : K ⊆ interior B :=
    subset_interior_of_isPreconnected_of_disjoint_frontier hK.isPreconnected
      hKfront ⟨a, haK, haB⟩
  exact ⟨B, hB, hKinside, fun x hx => ⟨hBI hx, hBW hx⟩⟩

end RauzyN4.BingNestedOneSideEngulfing
end
end OriginBingNestedOneSideEngulfing
/- END BingNestedOneSideEngulfing -/


/- BEGIN BingOriginalNestedRepairRooms -/
section OriginBingOriginalNestedRepairRooms
/-!
Actual nested repair rooms near any strictly trimmed parameter disk of the
original boundary.  The outer ball and the initial sphere are chosen before
the compact set.  The two later rooms avoid that compact set.  The smaller
room controls all original-boundary contacts; the larger room contains the
entire contact disk and supports the eventual disk replacement homotopy.
-/

noncomputable section
open Set Metric Topology
open scoped ContinuousMap
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear

namespace RauzyN4.BingOriginalNestedRepairRooms

open R148ActualEuclideanBoundarySphere BingOriginalInnerDiskBall
open BingOriginalDiskExteriorObstacle (originalDiskCore originalDiskCore_subset_boundary)

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 3000000

theorem core_mono (p : C(SourceDisk, StandardSphere)) {r b : ℝ} (hrb : r ≤ b) :
    originalDiskCore p r ⊆ originalDiskCore p b := by
  apply image_mono
  intro x hx
  exact (show ‖(x : Space2)‖ ≤ r from hx).trans hrb

/-- A closed portion of the original sphere outside a source-open disk. -/
def outsideSourceDisk (p : C(SourceDisk, StandardSphere)) (b : ℝ) : Set Space3 :=
  boundaryEmbedding '' (diskExtension p '' ball (0 : Space2) b)ᶜ

theorem outsideSourceDisk_isClosed
    (p : C(SourceDisk, StandardSphere)) (hp : IsEmbedding p)
    {b : ℝ} (hb1 : b ≤ 1) : IsClosed (outsideSourceDisk p b) :=
  ((inner_parameter_image_isOpen p hp hb1).isClosed_compl.isCompact.image
    boundaryEmbedding.continuous).isClosed

theorem core_disjoint_outsideSourceDisk
    (p : C(SourceDisk, StandardSphere)) {r b : ℝ} (hrb : r < b) :
    Disjoint (originalDiskCore p r) (outsideSourceDisk p b) := by
  apply disjoint_left.mpr
  rintro z ⟨x, hx, rfl⟩ ⟨y, hy, he⟩
  have hyx : y = p x := boundaryEmbedding_injective he
  apply hy
  refine ⟨x.val, ?_, ?_⟩
  · exact mem_ball.mpr (by
      simpa only [dist_zero_right] using
        (show ‖(x : Space2)‖ ≤ r from hx).trans_lt hrb)
  · exact (diskExtension_apply p x).trans hyx.symm

theorem boundary_away_outsideSourceDisk
    (p : C(SourceDisk, StandardSphere)) {b : ℝ} (hb1 : b ≤ 1) :
    euclideanBoundary ∩ (outsideSourceDisk p b)ᶜ ⊆ originalDiskCore p b := by
  rintro z ⟨hz, haway⟩
  obtain ⟨s, rfl⟩ := boundaryEmbedding_range.symm.subset hz
  have hs : s ∈ diskExtension p '' ball (0 : Space2) b := by
    by_contra hn
    exact haway ⟨s, hn, rfl⟩
  obtain ⟨x, hx, hxs⟩ := hs
  apply (physical_image_closedBall p hb1).subset
  exact ⟨x, ball_subset_closedBall hx, congrArg boundaryEmbedding hxs⟩

/-- The accepted ambient ball basis can simultaneously restrict its whole
contact with the original sphere to a specified, slightly larger disk. -/
theorem exists_ball_with_controlled_contact
    (p : C(SourceDisk, StandardSphere)) (hp : IsEmbedding p)
    {r b : ℝ} (hr : 0 < r) (hrb : r < b) (hb1 : b ≤ 1)
    {W : Set Space3} (hW : IsOpen W) (hAW : originalDiskCore p r ⊆ W) :
    ∃ B : Set Space3, IsPLBall 3 B ∧ originalDiskCore p r ⊆ interior B ∧
      B ⊆ W ∧ B ∩ euclideanBoundary ⊆ originalDiskCore p b := by
  have hclosed := outsideSourceDisk_isClosed p hp hb1
  have htarget : originalDiskCore p r ⊆ W \ outsideSourceDisk p b := by
    intro x hx
    exact ⟨hAW hx, disjoint_left.mp (core_disjoint_outsideSourceDisk p hrb) hx⟩
  obtain ⟨B, hB, hAB, hBW⟩ := original_inner_disk_pl_ball p hp hr
    (hrb.trans_le hb1) (hW.sdiff hclosed) htarget
  refine ⟨B, hB, hAB, hBW.trans sdiff_subset, ?_⟩
  intro x hx
  exact boundary_away_outsideSourceDisk p hb1 ⟨hx.2, (hBW hx.1).2⟩

/-- The enlarged original disk remains in any prescribed open window. -/
theorem exists_two_larger_cores
    (p : C(SourceDisk, StandardSphere)) {r : ℝ} (hr : 0 < r) (hr1 : r < 1)
    {W : Set Space3} (hW : IsOpen W) (hAW : originalDiskCore p r ⊆ W) :
    ∃ r₁ r₂ : ℝ, r < r₁ ∧ r₁ < r₂ ∧ r₂ < 1 ∧ originalDiskCore p r₂ ⊆ W := by
  have heq := physical_image_closedBall p hr1.le
  obtain ⟨b, hrb, hbW⟩ := BingOriginalChartDiskKernel.exists_larger_source_disk hr
    (hW.preimage (physicalDiskExtension p).continuous)
    (fun x hx => hAW (heq.subset ⟨x, hx, rfl⟩))
  let r₂ := min ((r + b) / 2) ((r + 1) / 2)
  have hrr₂ : r < r₂ := lt_min (by linarith) (by linarith)
  have hr₂b : r₂ < b := (min_le_left _ _).trans_lt (by linarith)
  have hr₂1 : r₂ < 1 := (min_le_right _ _).trans_lt (by linarith)
  refine ⟨(r + r₂) / 2, r₂, by linarith, by linarith, hr₂1, ?_⟩
  rw [← physical_image_closedBall p hr₂1.le]
  rintro z ⟨x, hx, rfl⟩
  exact hbW (closedBall_subset_closedBall hr₂b.le hx)

/-- Uniform choice of the outer ball and initial sphere, followed by actual
contact and homotopy rooms avoiding each subsequently given compact set. -/
theorem exists_nested_repair_rooms
    (p : C(SourceDisk, StandardSphere)) (hp : IsEmbedding p)
    {r : ℝ} (hr : 0 < r) (hr1 : r < 1)
    {W : Set Space3} (hW : IsOpen W) (hAW : originalDiskCore p r ⊆ W) :
    ∃ (r₁ r₂ : ℝ) (W₀ B : Set Space3) (q : Space3),
      r < r₁ ∧ r₁ < r₂ ∧ r₂ < 1 ∧
      q ∈ euclideanInside ∧ IsPLBall 3 W₀ ∧ W₀ ⊆ W ∧ q ∉ W₀ ∧
      originalDiskCore p r₂ ⊆ interior W₀ ∧
      IsPLBall 3 B ∧ originalDiskCore p r ⊆ interior B ∧ B ⊆ interior W₀ ∧
      B ∩ euclideanBoundary ⊆ originalDiskCore p r₁ ∧
      ∀ K : Set Space3, IsCompact K → Disjoint K euclideanBoundary →
        ∃ O C : Set Space3, IsPLBall 3 O ∧ IsPLBall 3 C ∧
          originalDiskCore p r₂ ⊆ interior O ∧ O ⊆ interior W₀ \ K ∧
          originalDiskCore p r₁ ⊆ interior C ∧ C ⊆ interior O ∧
          C ∩ euclideanBoundary ⊆ originalDiskCore p r₂ := by
  obtain ⟨r₁, r₂, hrr₁, hr₁r₂, hr₂1, hr₂W⟩ :=
    exists_two_larger_cores p hr hr1 hW hAW
  have hr₁ : 0 < r₁ := hr.trans hrr₁
  have hr₂ : 0 < r₂ := hr₁.trans hr₁r₂
  have hr₁1 : r₁ < 1 := hr₁r₂.trans hr₂1
  obtain ⟨q, hq⟩ := euclideanInside_isConnected.nonempty
  have hqS : q ∉ euclideanBoundary := actualComplementPair.left_subset_compl hq
  have hr₂avoid : originalDiskCore p r₂ ⊆ W \ {q} := by
    intro x hx
    refine ⟨hr₂W hx, ?_⟩
    intro hxq
    exact hqS ((mem_singleton_iff.mp hxq) ▸ originalDiskCore_subset_boundary p r₂ hx)
  obtain ⟨W₀, hW₀, hr₂W₀, hW₀W⟩ := original_inner_disk_pl_ball p hp hr₂ hr₂1
    (hW.sdiff isClosed_singleton) hr₂avoid
  have hqW₀ : q ∉ W₀ := fun hx => (hW₀W hx).2 (mem_singleton q)
  have hrW₀ : originalDiskCore p r ⊆ interior W₀ :=
    (core_mono p (hrr₁.trans hr₁r₂).le).trans hr₂W₀
  obtain ⟨B, hB, hrB, hBW₀, hBcontact⟩ := exists_ball_with_controlled_contact
    p hp hr hrr₁ hr₁1.le isOpen_interior hrW₀
  refine ⟨r₁, r₂, W₀, B, q, hrr₁, hr₁r₂, hr₂1, hq, hW₀,
    hW₀W.trans sdiff_subset, hqW₀, hr₂W₀, hB, hrB, hBW₀, hBcontact, ?_⟩
  intro K hK hKS
  have hr₂target : originalDiskCore p r₂ ⊆ interior W₀ \ K := by
    intro x hx
    exact ⟨hr₂W₀ hx, fun hxK => disjoint_left.mp hKS hxK
      (originalDiskCore_subset_boundary p r₂ hx)⟩
  obtain ⟨O, hO, hr₂O, hOW₀⟩ := original_inner_disk_pl_ball p hp hr₂ hr₂1
    (isOpen_interior.sdiff hK.isClosed) hr₂target
  have hr₁O : originalDiskCore p r₁ ⊆ interior O :=
    (core_mono p hr₁r₂.le).trans hr₂O
  obtain ⟨C, hC, hr₁C, hCO, hCcontact⟩ := exists_ball_with_controlled_contact
    p hp hr₁ hr₁r₂ hr₂1.le isOpen_interior hr₁O
  exact ⟨O, C, hO, hC, hr₂O, hOW₀, hr₁C, hCO, hCcontact⟩

end RauzyN4.BingOriginalNestedRepairRooms
end
end OriginBingOriginalNestedRepairRooms
/- END BingOriginalNestedRepairRooms -/


/- BEGIN BingSideDiskConnectedNeighborhood -/
section OriginBingSideDiskConnectedNeighborhood
/-!
Uniform connected rooms on one open side of an embedded sphere.  An actual
small side push supplies the connected central set; the existing uniform
small-path theorem joins all sufficiently nearby side points to it.  A
compact set in that room then has a compact connected enlargement.
-/

noncomputable section
open Set Topology Metric
open scoped ContinuousMap
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear

namespace RauzyN4.BingSideDiskConnectedNeighborhood

open BingLocalDiskNeighborhoodKernel

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 3000000

theorem mem_component_of_joinedIn {U : Set Space3} {x y : Space3}
    (h : JoinedIn U x y) : y ∈ connectedComponentIn U x := by
  have hs : range h.somePath ⊆ U := by
    rintro z ⟨t, rfl⟩
    exact h.somePath_mem t
  exact (isPreconnected_range h.somePath.continuous).subset_connectedComponentIn
    (by exact ⟨0, h.somePath.source⟩) hs (by exact ⟨1, h.somePath.target⟩)

/-- All points of the chosen side near the whole parameter disk belong
to a single open connected room in the prescribed disk neighborhood. -/
theorem exists_connected_side_room
    (e : C(SourceSphere, Space3)) (he : IsEmbedding e)
    (a : Space3) (ha : a ∈ (range e)ᶜ)
    (hfill : BingCircleControl.SmallCircleFilling (range e)ᶜ)
    (p : C(SourceDisk, SourceSphere))
    {W : Set Space3} (hW : IsOpen W) (hdW : range (e.comp p) ⊆ W) :
    ∃ V Q : Set Space3, IsOpen V ∧ range (e.comp p) ⊆ V ∧ V ⊆ W ∧
      IsOpen Q ∧ IsConnected Q ∧
      Q ⊆ connectedComponentIn (range e)ᶜ a ∩ W ∧
      connectedComponentIn (range e)ᶜ a ∩ V ⊆ Q := by
  let U := connectedComponentIn (range e)ᶜ a
  let d : C(SourceDisk, Space3) := e.comp p
  have hdc : IsCompact (range d) := isCompact_range d.continuous
  obtain ⟨ρ, hρ, hbuffer⟩ := hdc.exists_thickening_subset_open hW hdW
  obtain ⟨δ, hδ, hδρ, hpaths⟩ :=
    BingEuclideanSphereChart.exists_uniform_small_component_paths_near_compact
      e he (range d) hdc hρ
  obtain ⟨F, hFU, hFclose⟩ := BingSphereSidePush.exists_sphere_map_into_component
    e he a ha hfill (half_pos hδ)
  have hFpW (q : SourceDisk) : F (p q) ∈ U ∩ W := by
    refine ⟨hFU ⟨p q, rfl⟩, hbuffer ?_⟩
    apply mem_thickening_iff.mpr
    refine ⟨d q, ⟨q, rfl⟩, ?_⟩
    have ht : δ / 2 < ρ := (half_lt_self hδ).trans_le hδρ
    exact (hFclose (p q)).trans ht
  let q₀ : SourceDisk := ⟨0, by simp⟩
  let x₀ : Space3 := F (p q₀)
  let V : Set Space3 := thickening (δ / 2) (range d) ∩ W
  let Q : Set Space3 := connectedComponentIn (U ∩ W) x₀
  have hUopen : IsOpen U := (isCompact_range e.continuous).isClosed.isOpen_compl.connectedComponentIn
  have hQopen : IsOpen Q := (hUopen.inter hW).connectedComponentIn
  have hQconnected : IsConnected Q := isConnected_connectedComponentIn_iff.mpr (hFpW q₀)
  have hDQ : range d ⊆ V := fun x hx =>
    ⟨self_subset_thickening (half_pos hδ) (range d) hx, hdW hx⟩
  letI : PathConnectedSpace SourceDisk := isPathConnected_iff_pathConnectedSpace.mp
    ((convex_closedBall (0 : Space2) 1).isPathConnected ⟨0, by simp⟩)
  have hFpath : IsPathConnected (range (F.comp p)) :=
    isPathConnected_range (F.continuous.comp p.continuous)
  have hFrange : range (F.comp p) ⊆ U ∩ W := by
    rintro x ⟨q, rfl⟩
    exact hFpW q
  refine ⟨V, Q, isOpen_thickening.inter hW, hDQ, inter_subset_right,
    hQopen, hQconnected, connectedComponentIn_subset _ _, ?_⟩
  rintro x ⟨hxU, hxV⟩
  obtain ⟨z, ⟨q, rfl⟩, hxz⟩ := mem_thickening_iff.mp hxV.1
  have hxδ : x ∈ ball (d q) δ := mem_ball.mpr (hxz.trans (half_lt_self hδ))
  have hFδ : F (p q) ∈ ball (d q) δ :=
    mem_ball.mpr ((hFclose (p q)).trans (half_lt_self hδ))
  obtain ⟨γ, hγ⟩ := hpaths (d q) (mem_range_self q) a x (F (p q))
    ⟨hxδ, hxU⟩ ⟨hFδ, (hFpW q).1⟩
  have hxF : JoinedIn (U ∩ W) x (F (p q)) := by
    refine ⟨γ, ?_⟩
    intro t
    refine ⟨(hγ t).2, hbuffer ?_⟩
    exact mem_thickening_iff.mpr ⟨d q, mem_range_self q, (hγ t).1⟩
  have hbase : JoinedIn (U ∩ W) x₀ (F (p q)) :=
    (hFpath.joinedIn x₀ (mem_range_self q₀) (F (p q)) (mem_range_self q)).mono hFrange
  exact mem_component_of_joinedIn (hbase.trans hxF.symm)

/-- A compact set in an open connected Euclidean room has an actual
compact connected enlargement still contained in that same room. -/
theorem exists_compact_connected_enlargement
    {Q K : Set Space3} (hQopen : IsOpen Q) (hQconnected : IsConnected Q)
    (hK : IsCompact K) (hKQ : K ⊆ Q) :
    ∃ L : Set Space3, IsCompact L ∧ IsConnected L ∧ K ⊆ L ∧ L ⊆ Q := by
  letI : LocallyCompactSpace Q := hQopen.locallyCompactSpace
  letI : LocallyPathConnectedSpace Q := hQopen.locallyPathConnectedSpace
  letI : ConnectedSpace Q := isConnected_iff_connectedSpace.mp hQconnected
  obtain ⟨a, ha⟩ := hQconnected.nonempty
  let K' : Set Q := (Subtype.val : Q → Space3) ⁻¹' K
  have hK' : IsCompact K' := Topology.IsInducing.subtypeVal.isCompact_preimage'
    hK (by rw [Subtype.range_val]; exact hKQ)
  obtain ⟨V, -, hVc, -, hKV, hVcompact⟩ :=
    DifferentialGeometry.exists_isOpen_isConnected_isCompact_closure_superset
      (⟨a, ha⟩ : Q) hK'
  refine ⟨Subtype.val '' closure V, hVcompact.image continuous_subtype_val,
    hVc.closure.image _ continuous_subtype_val.continuousOn, ?_, ?_⟩
  · intro x hx
    exact ⟨⟨x, hKQ hx⟩, subset_closure (hKV hx), rfl⟩
  · rintro x ⟨y, -, rfl⟩
    exact y.property

end RauzyN4.BingSideDiskConnectedNeighborhood
end
end OriginBingSideDiskConnectedNeighborhood
/- END BingSideDiskConnectedNeighborhood -/


/- BEGIN BingOriginalInsideLocalEngulfing -/
section OriginBingOriginalInsideLocalEngulfing
/-!
One-sided, uniformly local engulfing for the actual original boundary.
The neighborhood is chosen before the compact connected set, and the whole
resulting PL three-ball lies in euclideanInside and the prescribed window.
-/

noncomputable section
open Set Topology Metric
open scoped ContinuousMap
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear

namespace RauzyN4.BingOriginalInsideLocalEngulfing

open R148ActualEuclideanBoundarySphere BingOriginalInnerDiskBall
open BingOriginalDiskExteriorObstacle (originalDiskCore originalDiskCore_subset_boundary)

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 3000000

/-- Identify the complex disk used by the repair theorem with the actual
Euclidean two-disk used for the original parameter, preserving its whole set. -/
def complexDiskHomeomorph : PathDisk.Disk ≃ₜ SourceDisk := by
  let r := Complex.orthonormalBasisOneI.repr
  exact r.toHomeomorph.subtype (fun z => by
    change z ∈ closedBall (0 : ℂ) 1 ↔ r z ∈ closedBall (0 : Space2) 1
    simp only [mem_closedBall, dist_zero_right, r.norm_map])

theorem frontier_separates_of_inside_outside
    {B : Set Space3} (hB : IsClosed B) {a q : Space3}
    (ha : a ∈ interior B) (hq : q ∉ B) : Separates (frontier B) {a} {q} := by
  refine ⟨interior B, Bᶜ, isOpen_interior, hB.isOpen_compl, ?_, ?_,
    singleton_subset_iff.mpr ha, singleton_subset_iff.mpr hq⟩
  · exact disjoint_left.mpr (fun _ hi hn => hn (interior_subset hi))
  · rw [frontier, hB.closure_eq]
    ext x
    simp only [mem_union, mem_compl_iff, mem_sdiff]
    tauto

/-- A true PL ball in the original Inside swallows every compact connected
set in one uniformly chosen neighborhood of the specified boundary disk. -/
theorem original_inside_local_engulfing_connected
    (p : C(SourceDisk, StandardSphere)) (hp : IsEmbedding p)
    {r : ℝ} (hr : 0 < r) (hr1 : r < 1)
    {W : Set Space3} (hW : IsOpen W) (hAW : originalDiskCore p r ⊆ W) :
    ∃ V : Set Space3, IsOpen V ∧ originalDiskCore p r ⊆ V ∧
      ∀ K : Set Space3, IsCompact K → IsConnected K → K ⊆ euclideanInside ∩ V →
        ∃ B : Set Space3, IsPLBall 3 B ∧ K ⊆ interior B ∧ B ⊆ euclideanInside ∩ W := by
  obtain ⟨r₁, r₂, W₀, B₀, q, hrr₁, hr₁r₂, hr₂1, hqI, hW₀,
    hW₀W, hqW₀, hdW₀, hB₀, hrB₀, hB₀W₀, hB₀contact, rooms⟩ :=
    BingOriginalNestedRepairRooms.exists_nested_repair_rooms p hp hr hr1 hW hAW
  refine ⟨interior B₀, isOpen_interior, hrB₀, ?_⟩
  intro K hKcompact hKconnected hKI
  have hKS : Disjoint K euclideanBoundary := by
    apply disjoint_left.mpr
    intro x hx
    exact actualComplementPair.left_subset_compl (hKI hx).1
  obtain ⟨O, C, hO, hC, hdO, hOW₀, hr₁C, hCO, hCcontact⟩ :=
    rooms K hKcompact hKS
  obtain ⟨a, haK⟩ := hKconnected.nonempty
  have haI : a ∈ euclideanInside := (hKI haK).1
  have haB₀ : a ∈ interior B₀ := (hKI haK).2
  have hqB₀ : q ∉ B₀ := fun hqB => hqW₀ (interior_subset (hB₀W₀ hqB))
  have hsep : Separates (frontier B₀) {a} {q} :=
    frontier_separates_of_inside_outside hB₀.isPolyhedron.isClosed haB₀ hqB₀
  have hKsupport : Disjoint K (frontier B₀ ∪ O) := by
    apply disjoint_left.mpr
    intro x hxK hx
    rcases hx with hx | hx
    · exact hx.2 (hKI hxK).2
    · exact (hOW₀ hx).2 hxK
  have hr₂ : 0 < r₂ := hr.trans (hrr₁.trans hr₁r₂)
  let d : C(PathDisk.Disk, Space3) :=
    (boundaryEmbedding.comp (scaledParameter p r₂)).comp
      (complexDiskHomeomorph : C(PathDisk.Disk, SourceDisk))
  have hd : IsEmbedding d :=
    (boundaryEmbedding_isClosedEmbedding.isEmbedding.comp
      (scaledParameter_embedding p hp hr₂ hr₂1.le)).comp complexDiskHomeomorph.isEmbedding
  have hdrange : range d = originalDiskCore p r₂ := by
    have heq : range d = range (boundaryEmbedding.comp (scaledParameter p r₂)) := by
      apply Subset.antisymm
      · rintro x ⟨t, rfl⟩
        exact ⟨complexDiskHomeomorph t, rfl⟩
      · rintro x ⟨t, rfl⟩
        obtain ⟨z, rfl⟩ := complexDiskHomeomorph.surjective t
        exact ⟨z, rfl⟩
    exact heq.trans (scaledParameter_range p hr₂ hr₂1.le)
  have hdSigma : range d ⊆ range boundaryEmbedding := by
    rw [hdrange, boundaryEmbedding_range]
    exact originalDiskCore_subset_boundary p r₂
  have hScontact : frontier B₀ ∩ range boundaryEmbedding ⊆ interior C := by
    rw [boundaryEmbedding_range]
    intro x hx
    exact hr₁C (hB₀contact ⟨hB₀.isPolyhedron.isClosed.frontier_subset hx.1, hx.2⟩)
  have hCcontact' : C ∩ range boundaryEmbedding ⊆ range d := by
    rw [boundaryEmbedding_range, hdrange]
    exact hCcontact
  have hdO' : range d ⊆ interior O := by rw [hdrange]; exact hdO
  have hSW₀ : frontier B₀ ⊆ interior W₀ :=
    hB₀.isPolyhedron.isClosed.frontier_subset.trans hB₀W₀
  have hIeq : euclideanInside = connectedComponentIn (range boundaryEmbedding)ᶜ a := by
    rw [boundaryEmbedding_range, connectedComponentIn_eq_inside haI]
  have hIbounded : Bornology.IsBounded euclideanInside :=
    euclideanTile_isCompact.isBounded.subset (by
      rw [euclideanInside_eq_interior]
      exact interior_subset)
  have hIcompl : IsPreconnected euclideanInsideᶜ := by
    rw [← closureOutside]
    exact euclideanOutside_isConnected.closure.isPreconnected
  obtain ⟨B, hB, hKB, hBtarget⟩ :=
    BingNestedOneSideEngulfing.exists_inside_ball_of_nested_rooms
      boundaryEmbedding boundaryEmbedding_isClosedEmbedding.isEmbedding
      OriginalComplementOneULCCertified.boundary_embedding_small_circle_filling
      hB₀.isPLSphere_frontier hC hO hW₀ d hd hdSigma hScontact hCcontact'
      hCO hdO' hSW₀ (hOW₀.trans sdiff_subset) hKconnected haK hKsupport
      hsep hqW₀ hIeq haI hqI hIbounded hIcompl
  exact ⟨B, hB, hKB, fun x hx =>
    ⟨(hBtarget hx).1, hW₀W (interior_subset (hBtarget hx).2)⟩⟩

/-- The final local engulfing producer accepts every compact set, with no
connectedness premise and no supplied path system or local side ball. -/
theorem original_inside_local_engulfing
    (p : C(SourceDisk, StandardSphere)) (hp : IsEmbedding p)
    {r : ℝ} (hr : 0 < r) (hr1 : r < 1)
    {W : Set Space3} (hW : IsOpen W) (hAW : originalDiskCore p r ⊆ W) :
    ∃ V : Set Space3, IsOpen V ∧ originalDiskCore p r ⊆ V ∧ V ⊆ W ∧
      ∀ K : Set Space3, IsCompact K → K ⊆ euclideanInside ∩ V →
        ∃ B : Set Space3, IsPLBall 3 B ∧ K ⊆ interior B ∧ B ⊆ euclideanInside ∩ W := by
  obtain ⟨V₀, hV₀, hAV₀, engulf⟩ :=
    original_inside_local_engulfing_connected p hp hr hr1 hW hAW
  obtain ⟨a, ha⟩ := euclideanInside_isConnected.nonempty
  have ha' : a ∈ (range boundaryEmbedding)ᶜ := by
    rw [boundaryEmbedding_range]
    exact actualComplementPair.left_subset_compl ha
  have hcomponent : connectedComponentIn (range boundaryEmbedding)ᶜ a = euclideanInside := by
    rw [boundaryEmbedding_range, connectedComponentIn_eq_inside ha]
  have hparamV₀ : range (boundaryEmbedding.comp (scaledParameter p r)) ⊆ V₀ := by
    rw [scaledParameter_range p hr hr1.le]
    exact hAV₀
  obtain ⟨V, Q, hV, hAV, -, hQopen, hQconnected, hQsub, hnear⟩ :=
    BingSideDiskConnectedNeighborhood.exists_connected_side_room
      boundaryEmbedding boundaryEmbedding_isClosedEmbedding.isEmbedding a ha'
      OriginalComplementOneULCCertified.boundary_embedding_small_circle_filling
      (scaledParameter p r) hV₀ hparamV₀
  rw [scaledParameter_range p hr hr1.le] at hAV
  rw [hcomponent] at hQsub hnear
  refine ⟨V ∩ W, hV.inter hW, fun x hx => ⟨hAV hx, hAW hx⟩,
    inter_subset_right, ?_⟩
  intro K hK hKI
  have hKQ : K ⊆ Q := fun x hx => hnear ⟨(hKI hx).1, (hKI hx).2.1⟩
  obtain ⟨L, hLcompact, hLconnected, hKL, hLQ⟩ :=
    BingSideDiskConnectedNeighborhood.exists_compact_connected_enlargement
      hQopen hQconnected hK hKQ
  obtain ⟨B, hB, hLB, hBsub⟩ := engulf L hLcompact hLconnected (hLQ.trans hQsub)
  exact ⟨B, hB, hKL.trans hLB, hBsub⟩

end RauzyN4.BingOriginalInsideLocalEngulfing
end
end OriginBingOriginalInsideLocalEngulfing
/- END BingOriginalInsideLocalEngulfing -/


/- BEGIN BingOriginalMeshMeridian -/
section OriginBingOriginalMeshMeridian
/-! Literal side cylinders and coordinates for the meridian test in RESULT.md. -/

noncomputable section

open Set Topology
open scoped ContinuousMap

namespace RauzyN4.OriginalMeshMeridian

open R148ActualEuclideanBoundarySphere

/-- Opposite tracks based at the very same original sphere parameter. -/
theorem exists_literal_side_cylinders {ε : ℝ} (hε : 0 < ε) :
    ∃ F G : C(unitInterval × StandardSphere, Space3),
      (∀ q, F (1, q) = boundaryEmbedding q ∧ G (1, q) = boundaryEmbedding q) ∧
      (∀ t q, t < 1 → F (t, q) ∈ euclideanInside ∧ G (t, q) ∈ euclideanOutside) ∧
      ∀ z, dist (F z) (boundaryEmbedding z.2) < ε ∧
        dist (G z) (boundaryEmbedding z.2) < ε := by
  obtain ⟨a, ha⟩ := euclideanInside_isConnected.nonempty
  obtain ⟨b, hb⟩ := euclideanOutside_isConnected.nonempty
  have ha' : a ∈ (range boundaryEmbedding)ᶜ := by
    rw [boundaryEmbedding_range]
    exact actualComplementPair.left_subset_compl ha
  have hb' : b ∈ (range boundaryEmbedding)ᶜ := by
    rw [boundaryEmbedding_range]
    exact actualComplementPair.right_subset_compl hb
  obtain ⟨_, F, _, _, _, hFend, hFside, hFdist⟩ :=
    BingSphereSideCollar.exists_original_sphere_side_collar boundaryEmbedding
      boundaryEmbedding_isClosedEmbedding.isEmbedding a ha'
      OriginalComplementOneULCCertified.boundary_embedding_small_circle_filling hε
  obtain ⟨_, G, _, _, _, hGend, hGside, hGdist⟩ :=
    BingSphereSideCollar.exists_original_sphere_side_collar boundaryEmbedding
      boundaryEmbedding_isClosedEmbedding.isEmbedding b hb'
      OriginalComplementOneULCCertified.boundary_embedding_small_circle_filling hε
  rw [boundaryEmbedding_range, connectedComponentIn_eq_inside ha] at hFside
  rw [boundaryEmbedding_range, connectedComponentIn_eq_outside hb] at hGside
  exact ⟨F, G, fun q => ⟨hFend q, hGend q⟩,
    fun t q ht => ⟨hFside t q ht, hGside t q ht⟩, fun z => ⟨hFdist z, hGdist z⟩⟩

/-- Both distances are ordinary ambient distances to closed physical sets. -/
def signedHeight : C(Space3, ℝ) :=
  ⟨fun x => Metric.infDist x euclideanInsideᶜ - Metric.infDist x euclideanTile,
    (Metric.continuous_infDist_pt euclideanInsideᶜ).sub
      (Metric.continuous_infDist_pt euclideanTile)⟩

private theorem tile_nonempty : euclideanTile.Nonempty := by
  obtain ⟨x, hx⟩ := euclideanInside_isConnected.nonempty
  exact ⟨x, euclideanInside_union_boundary ▸ (Or.inl hx : x ∈ euclideanInside ∪ euclideanBoundary)⟩

private theorem inside_compl_nonempty : (euclideanInsideᶜ).Nonempty := by
  obtain ⟨x, hx⟩ := euclideanOutside_isConnected.nonempty
  exact ⟨x, fun hi => Set.disjoint_left.mp euclideanInside_disjoint_outside hi hx⟩

theorem signedHeight_pos {x : Space3} (hx : x ∈ euclideanInside) :
    0 < signedHeight x := by
  have ht : x ∈ euclideanTile := by
    rw [← euclideanInside_union_boundary]
    exact Or.inl hx
  have hc : x ∉ euclideanInsideᶜ := fun h => h hx
  change 0 < Metric.infDist x euclideanInsideᶜ - Metric.infDist x euclideanTile
  rw [Metric.infDist_zero_of_mem ht, sub_zero]
  exact (euclideanInside_isOpen.isClosed_compl.notMem_iff_infDist_pos inside_compl_nonempty).mp hc

theorem signedHeight_neg {x : Space3} (hx : x ∈ euclideanOutside) :
    signedHeight x < 0 := by
  have hc : x ∈ euclideanInsideᶜ :=
    fun hi => Set.disjoint_left.mp euclideanInside_disjoint_outside hi hx
  have ht : x ∉ euclideanTile := by
    simpa only [euclideanOutside_eq_compl, Set.mem_compl_iff] using hx
  change Metric.infDist x euclideanInsideᶜ - Metric.infDist x euclideanTile < 0
  rw [Metric.infDist_zero_of_mem hc, zero_sub]
  exact neg_lt_zero.mpr ((euclideanTile_isClosed.notMem_iff_infDist_pos tile_nonempty).mp ht)

theorem signedHeight_zero_iff (x : Space3) :
    signedHeight x = 0 ↔ x ∈ euclideanBoundary := by
  constructor
  · intro h
    by_contra hx
    have hs : x ∈ euclideanInside ∪ euclideanOutside := by
      rw [euclideanInside_union_outside]
      exact hx
    rcases hs with hi | ho
    · exact (signedHeight_pos hi).ne' h
    · exact (signedHeight_neg ho).ne h
  · intro hx
    have ht : x ∈ euclideanTile := by
      rw [← euclideanInside_union_boundary]
      exact Or.inr hx
    have hc : x ∈ euclideanInsideᶜ := by
      rw [← euclideanOutside_union_boundary]
      exact Or.inr hx
    change Metric.infDist x euclideanInsideᶜ - Metric.infDist x euclideanTile = 0
    rw [Metric.infDist_zero_of_mem hc, Metric.infDist_zero_of_mem ht, sub_self]

/-- Prescribed signed source data on the original sphere give a global pair
of real coordinates whose zero locus is exactly the physical source zero set. -/
theorem exists_meridian_coordinates (u : C(StandardSphere, ℝ)) :
    ∃ F : C(Space3, ℝ × ℝ),
      (∀ q, F (boundaryEmbedding q) = (u q, 0)) ∧
      (∀ x ∈ euclideanInside, 0 < (F x).2) ∧
      (∀ x ∈ euclideanOutside, (F x).2 < 0) ∧
      ∀ x, F x = (0, 0) ↔ x ∈ boundaryEmbedding '' {q | u q = 0} := by
  obtain ⟨U, hU⟩ := u.exists_extension' boundaryEmbedding_isClosedEmbedding
  have hext (q : StandardSphere) : U (boundaryEmbedding q) = u q := congrFun hU q
  let F : C(Space3, ℝ × ℝ) :=
    ⟨fun x => (U x, signedHeight x), U.continuous.prodMk signedHeight.continuous⟩
  have htrace (q : StandardSphere) : F (boundaryEmbedding q) = (u q, 0) := by
    have hb : boundaryEmbedding q ∈ euclideanBoundary := by
      rw [← boundaryEmbedding_range]
      exact ⟨q, rfl⟩
    exact Prod.ext (hext q) ((signedHeight_zero_iff _).mpr hb)
  refine ⟨F, htrace, fun _ hx => signedHeight_pos hx, fun _ hx => signedHeight_neg hx, ?_⟩
  intro x
  constructor
  · intro hx
    have hh : signedHeight x = 0 := congrArg (fun w : ℝ × ℝ => w.2) hx
    have hb := (signedHeight_zero_iff x).mp hh
    rw [← boundaryEmbedding_range] at hb
    obtain ⟨q, rfl⟩ := hb
    have hu : U (boundaryEmbedding q) = 0 := congrArg (fun w : ℝ × ℝ => w.1) hx
    exact ⟨q, (hext q).symm.trans hu, rfl⟩
  · rintro ⟨q, hq, rfl⟩
    change u q = 0 at hq
    rw [htrace, hq]

end RauzyN4.OriginalMeshMeridian
end
end OriginBingOriginalMeshMeridian
/- END BingOriginalMeshMeridian -/


/- BEGIN BingHomeomorphicApproximationGeometry -/
section OriginBingHomeomorphicApproximationGeometry
/-! Compact capture for parametrized approximants to the original boundary.
The quantifier over the approximating map follows the choice of tolerance.
The resulting sequence has one label map on a neighborhood of all its
levels. Further declarations construct the pasted metric shell retraction
and the retracted segment homotopy. Submitted for compilation.
-/

noncomputable section
open Set Metric Topology
open scoped ContinuousMap unitInterval
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear

namespace RauzyN4.HomeomorphicApproximationCapture

open R148ActualEuclideanBoundarySphere

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option maxHeartbeats 3000000
local instance : DecidableEq Space3 := Classical.decEq _

private theorem sphere_id_essential :
    ¬ (ContinuousMap.id StandardSphere).Nullhomotopic := by
  intro hn
  have hl := (integralSingularHomologyMap_id (X := StandardSphere) 2).symm.trans
    (integralSingularHomologyMap_nullhomotopic 2 (by norm_num) hn)
  have hz (a : integralSingularHomology 2 StandardSphere) : a = 0 :=
    LinearMap.congr_fun hl a
  letI : Subsingleton (integralSingularHomology 2 StandardSphere) :=
    ⟨fun a b => (hz a).trans (hz b).symm⟩
  letI : Subsingleton ℤ :=
    (integralSphereTopHomologyEquiv 1 Space3 (by simp [Space3])).symm.injective.subsingleton
  exact (zero_ne_one : (0 : ℤ) ≠ 1) (Subsingleton.elim _ _)

private theorem ball_cannot_lie_in_label_neighborhood
    {V B : Set Space3} (hV : range boundaryEmbedding ⊆ V)
    (r : C(↥V, StandardSphere))
    (hr : ∀ p : StandardSphere, r ⟨boundaryEmbedding p, hV ⟨p, rfl⟩⟩ = p)
    {d : ℝ} (hdV : thickening d (range boundaryEmbedding) ⊆ V)
    (h : C(StandardSphere, Space3)) (hnear : ∀ p, dist (h p) (boundaryEmbedding p) < d)
    (hB : IsPLBall 3 B) (hsub : range h ⊆ B) : ¬ B ⊆ V := by
  intro hBV
  letI : ContractibleSpace B := hB.contractibleSpace
  let k : C(StandardSphere, ↥B) :=
    ⟨fun q => ⟨h q, hsub ⟨q, rfl⟩⟩, h.continuous.subtype_mk _⟩
  let j : C(↥B, ↥V) := ⟨Set.inclusion hBV, continuous_inclusion hBV⟩
  let line : unitInterval × StandardSphere → Space3 := fun z =>
    boundaryEmbedding z.2 + (z.1 : ℝ) • (h z.2 - boundaryEmbedding z.2)
  have hc : Continuous line := by dsimp [line]; fun_prop
  have hm (z : unitInterval × StandardSphere) : line z ∈ V := by
    apply hdV
    apply mem_thickening_iff.mpr
    refine ⟨boundaryEmbedding z.2, ⟨z.2, rfl⟩, ?_⟩
    have heq : line z - boundaryEmbedding z.2 =
        (z.1 : ℝ) • (h z.2 - boundaryEmbedding z.2) := by dsimp [line]; abel
    rw [dist_eq_norm, heq, norm_smul, Real.norm_eq_abs, abs_of_nonneg z.1.property.1]
    exact (mul_le_of_le_one_left (norm_nonneg _) z.1.property.2).trans_lt
      (by simpa only [dist_eq_norm] using hnear z.2)
  let H : (ContinuousMap.id StandardSphere).Homotopy ((r.comp j).comp k) :=
    { toFun := fun z => r ⟨line z, hm z⟩
      continuous_toFun := r.continuous.comp (hc.subtype_mk _)
      map_zero_left := by
        intro q
        change r ⟨line (0, q), _⟩ = q
        calc
          _ = r ⟨boundaryEmbedding q, hV ⟨q, rfl⟩⟩ :=
            congrArg r (Subtype.ext (by simp [line]))
          _ = q := hr q
      map_one_left := by
        intro q
        apply congrArg r
        apply Subtype.ext
        change line (1, q) = h q
        simp [line] <;> abel }
  have hn : ((r.comp j).comp k).Nullhomotopic :=
    ((id_nullhomotopic B).comp_right (r.comp j)).comp_left k
  obtain ⟨y, hy⟩ := hn
  exact sphere_id_essential ⟨y, (show (ContinuousMap.id StandardSphere).Homotopic
    ((r.comp j).comp k) from ⟨H⟩).trans hy⟩

/-- One tolerance forces compact capture by every qualifying parametrized
map with PL-sphere range. Even injectivity of the given parameter is
unnecessary for this particular conclusion. -/
theorem uniform_compact_capture (K : Set Space3) (hK : IsCompact K)
    (hKU : K ⊆ euclideanInside) :
    ∃ d > 0, ∀ h : C(StandardSphere, Space3), IsPLSphere 2 (range h) →
      range h ⊆ euclideanInside → (∀ p, dist (h p) (boundaryEmbedding p) < d) →
      ∃ B : Set Space3, IsPLBall 3 B ∧ frontier B = range h ∧
        B ⊆ euclideanInside ∧ K ⊆ interior B := by
  obtain ⟨V, hSV, r, hVo, hr⟩ :=
    BingSphereNeighborhoodRetraction.exists_open_neighborhood_retraction
      boundaryEmbedding boundaryEmbedding_isClosedEmbedding.isEmbedding
  have hdeep : euclideanTile \ V ⊆ euclideanInside := by
    intro x hx
    rcases euclideanInside_union_boundary.symm.subset hx.1 with h | h
    · exact h
    · exact False.elim (hx.2 (hSV (boundaryEmbedding_range.symm.subset h)))
  obtain ⟨Q, hQ, hcontains, hQU⟩ := BingOriginalInsideEuclidean.engulf_compact
    (K ∪ (euclideanTile \ V)) (hK.union (euclideanTile_isCompact.diff hVo))
    (union_subset hKU hdeep)
  have hSQ : range boundaryEmbedding ⊆ V \ Q := by
    intro x hx
    refine ⟨hSV hx, fun hxQ => ?_⟩
    exact actualComplementPair.left_subset_compl (hQU hxQ) (boundaryEmbedding_range.subset hx)
  obtain ⟨d, hd, hbuf⟩ := (isCompact_range boundaryEmbedding.continuous).exists_thickening_subset_open
    (hVo.sdiff hQ.isPolyhedron.isCompact.isClosed) hSQ
  refine ⟨d, hd, ?_⟩
  intro h hS hSU hnear
  obtain ⟨B, hB, hfr, hbounded, hsplit, hdisj, _, _, _⟩ :=
    hS.exists_isPLBall_complement_components
  have hUbound : Bornology.IsBounded euclideanInside :=
    euclideanTile_isCompact.isBounded.subset (by
      rw [euclideanInside_eq_interior]
      exact interior_subset)
  have hUconn : IsConnected euclideanInsideᶜ := by
    rw [← closureOutside]
    exact euclideanOutside_isConnected.closure
  have hBU : B ⊆ euclideanInside :=
    subset_closure.trans (BingOriginalInsideEuclidean.bounded_closure_subset_of_frontier_subset
      hUbound hUconn hbounded (hfr.symm ▸ hSU))
  have hSB : range h ⊆ B := hfr ▸ hB.isPolyhedron.isCompact.isClosed.frontier_subset
  have havoid : Q ⊆ (range h)ᶜ := by
    rintro x hxQ ⟨p, rfl⟩
    exact (hbuf (mem_thickening_iff.mpr
      ⟨boundaryEmbedding p, ⟨p, rfl⟩, hnear p⟩)).2 hxQ
  have hQloc : Q ⊆ interior B ∪ Bᶜ := havoid.trans hsplit.subset
  rcases hQ.isConnected.isPreconnected.subset_or_subset isOpen_interior
      hB.isPolyhedron.isCompact.isClosed.isOpen_compl hdisj hQloc with hQi | hQo
  · exact ⟨B, hB, hfr, hBU, ((subset_union_left.trans hcontains).trans interior_subset).trans hQi⟩
  · exfalso
    apply ball_cannot_lie_in_label_neighborhood hSV r hr (hbuf.trans sdiff_subset) h hnear hB hSB
    intro x hxB
    by_contra hxV
    have hxTile := euclideanInside_union_boundary.subset (Or.inl (hBU hxB))
    exact hQo (interior_subset (hcontains (Or.inr ⟨hxTile, hxV⟩))) hxB

/-- The predicate can retain a PL map on the fixed tetrahedral model, its
exact parameter correspondence, and any other data furnished at one scale. -/
theorem labelled_cofinal_exhaustion (Good : C(StandardSphere, Space3) → Prop)
    (approx : ∀ d : ℝ, 0 < d → ∃ h : C(StandardSphere, Space3),
      Good h ∧ IsPLSphere 2 (range h) ∧ range h ⊆ euclideanInside ∧
      ∀ p, dist (h p) (boundaryEmbedding p) < d)
    (ε : ℕ → ℝ) (hε : ∀ n, 0 < ε n) :
    ∃ (f : ℕ → C(StandardSphere, Space3)) (B : ℕ → Set Space3),
      (∀ n, Good (f n) ∧ IsPLBall 3 (B n) ∧ frontier (B n) = range (f n) ∧
        B n ⊆ euclideanInside ∧ ∀ p, dist (f n p) (boundaryEmbedding p) < ε n) ∧
      (∀ n, B n ⊆ interior (B (n + 1))) ∧
      ∀ K : Set Space3, IsCompact K → K ⊆ euclideanInside →
        ∃ n, K ⊆ interior (B n) := by
  classical
  obtain ⟨A, hApl, hAU, _, _, _, hAcof⟩ :=
    BingOriginalInsideExhaustion.exists_nested_PL_ball_exhaustion_with_frontier_control ε hε
  let Row := C(StandardSphere, Space3) × Set Space3
  let Valid (n : ℕ) (x : Row) : Prop :=
    Good x.1 ∧ IsPLBall 3 x.2 ∧ frontier x.2 = range x.1 ∧ x.2 ⊆ euclideanInside ∧
    ∀ p, dist (x.1 p) (boundaryEmbedding p) < ε n
  have pick (n : ℕ) (K : Set Space3) (hc : IsCompact K) (hi : K ⊆ euclideanInside) :
      ∃ x : Row, Valid n x ∧ K ⊆ interior x.2 := by
    obtain ⟨d, hd, hit⟩ := uniform_compact_capture K hc hi
    obtain ⟨h, hh, hs, hu, hn⟩ := approx (min d (ε n)) (lt_min hd (hε n))
    obtain ⟨D, hD, hf, hDU, hKD⟩ := hit h hs hu (fun q => (hn q).trans_le (min_le_left _ _))
    exact ⟨(h, D), ⟨hh, hD, hf, hDU, fun q => (hn q).trans_le (min_le_right _ _)⟩, hKD⟩
  let State (n : ℕ) := {x : Row // Valid n x ∧ A n ⊆ interior x.2}
  obtain ⟨x₀, hv₀, ha₀⟩ := pick 0 (A 0) (hApl 0).isPolyhedron.isCompact (hAU 0)
  have next (n : ℕ) (s : State n) : ∃ t : State (n + 1), s.val.2 ⊆ interior t.val.2 := by
    have hv : Valid n s.val := s.property.1
    obtain ⟨x, hx, hk⟩ := pick (n + 1) (s.val.2 ∪ A (n + 1))
      (hv.2.1.isPolyhedron.isCompact.union (hApl _).isPolyhedron.isCompact)
      (union_subset hv.2.2.2.1 (hAU _))
    exact ⟨⟨x, hx, subset_union_right.trans hk⟩, subset_union_left.trans hk⟩
  let seq : (n : ℕ) → State n := Nat.rec (motive := State)
    ⟨x₀, hv₀, ha₀⟩ (fun n s => (next n s).choose)
  refine ⟨fun n => (seq n).val.1, fun n => (seq n).val.2,
    fun n => (seq n).property.1, fun n => (next n (seq n)).choose_spec, ?_⟩
  intro K hc hi
  obtain ⟨n, hn⟩ := hAcof K hc hi
  exact ⟨n, (hn.trans interior_subset).trans (seq n).property.2⟩

/-- All members of a compact disjoint family of sphere embeddings have
one common continuous inverse-label map on an ambient open neighborhood.
The parameter space can include a whole convergent sequence and its limit. -/
theorem labels_on_compact_family (A : Set C(StandardSphere, Space3)) (hA : IsCompact A)
    (hinj : ∀ f ∈ A, Function.Injective f)
    (hsep : ∀ f ∈ A, ∀ g ∈ A, f ≠ g → Disjoint (range f) (range g)) :
    ∃ V : Set Space3, IsOpen V ∧
      ∃ (inc : ∀ f ∈ A, range f ⊆ V) (L : C(↥V, StandardSphere)),
        ∀ (f : C(StandardSphere, Space3)) (hf : f ∈ A) (p : StandardSphere),
          L ⟨f p, inc f hf ⟨p, rfl⟩⟩ = p := by
  classical
  letI : CompactSpace ↥A := isCompact_iff_compactSpace.mp hA
  let k : C(↥A × StandardSphere, Space3) :=
    ⟨fun z => z.1.val z.2, continuous_eval.comp
      ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)⟩
  have hk : Function.Injective k := by
    rintro ⟨f, p⟩ ⟨g, q⟩ h
    change f.val p = g.val q at h
    have he : f = g := by
      apply Subtype.ext
      by_contra hne
      exact disjoint_left.mp (hsep f.val f.property g.val g.property hne)
        (show f.val p ∈ range f.val from ⟨p, rfl⟩) ⟨q, h.symm⟩
    subst g
    exact Prod.ext rfl (hinj f.val f.property h)
  let label : C(↥A × StandardSphere, Space3) :=
    ⟨fun z => z.2.val, continuous_subtype_val.comp continuous_snd⟩
  letI : TietzeExtension Space3 :=
    TietzeExtension.of_homeo (PiLp.homeomorph 2 (fun _ : Fin 3 => ℝ))
  obtain ⟨u, hu⟩ := label.exists_extension' (k.continuous.isClosedEmbedding hk)
  have ueq (f : C(StandardSphere, Space3)) (hf : f ∈ A) (q : StandardSphere) :
      u (f q) = (q : Space3) := congrFun hu ((⟨f, hf⟩ : ↥A), q)
  let V : Set Space3 := {y | u y ≠ 0}
  have hVo : IsOpen V := (isClosed_singleton.preimage u.continuous).isOpen_compl
  have inc (f : C(StandardSphere, Space3)) (hf : f ∈ A) : range f ⊆ V := by
    rintro _ ⟨p, rfl⟩
    change u (f p) ≠ 0
    rw [ueq f hf p]
    intro hz
    have hn := mem_sphere_zero_iff_norm.mp p.property
    rw [hz, norm_zero] at hn
    exact zero_ne_one hn
  have hden (x : V) : ‖u (x : Space3)‖ ≠ 0 := norm_ne_zero_iff.mpr x.property
  let L : C(↥V, StandardSphere) :=
    { toFun := fun y => ⟨‖u (y : Space3)‖⁻¹ • u (y : Space3), by
        apply mem_sphere_zero_iff_norm.mpr
        rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_nonneg (norm_nonneg _),
          inv_mul_cancel₀ (hden y)]⟩
      continuous_toFun := by
        have hc : Continuous (fun y : V => u (y : Space3)) := u.continuous.comp continuous_subtype_val
        exact ((hc.norm.inv₀ hden).smul hc).subtype_mk _ }
  refine ⟨V, hVo, inc, L, ?_⟩
  intro f hf p
  apply Subtype.ext
  change ‖u (f p)‖⁻¹ • u (f p) = (p : Space3)
  rw [ueq f hf p, mem_sphere_zero_iff_norm.mp p.property, inv_one, one_smul]

/-- A single label map is exact on the original boundary and on every
disjoint approximating level in the chosen convergent sequence. -/
theorem labels_on_entire_exhaustion (f : ℕ → C(StandardSphere, Space3))
    (hlim : Filter.Tendsto f Filter.atTop (𝓝 boundaryEmbedding))
    (hinj : ∀ n, Function.Injective (f n))
    (hoff : ∀ n, Disjoint (range boundaryEmbedding) (range (f n)))
    (hpair : ∀ i j, i ≠ j → Disjoint (range (f i)) (range (f j))) :
    ∃ V : Set Space3, IsOpen V ∧
      ∃ (he : range boundaryEmbedding ⊆ V) (inc : ∀ n, range (f n) ⊆ V)
        (L : C(↥V, StandardSphere)),
        (∀ p, L ⟨boundaryEmbedding p, he ⟨p, rfl⟩⟩ = p) ∧
        ∀ n p, L ⟨f n p, inc n ⟨p, rfl⟩⟩ = p := by
  classical
  let A := insert boundaryEmbedding (range f)
  have hA : IsCompact A := hlim.isCompact_insert_range
  have hi (g : C(StandardSphere, Space3)) (hg : g ∈ A) : Function.Injective g := by
    rcases hg with he | ⟨n, rfl⟩
    · exact he.symm ▸ boundaryEmbedding_injective
    · exact hinj n
  have hd (u : C(StandardSphere, Space3)) (hu : u ∈ A)
      (v : C(StandardSphere, Space3)) (hv : v ∈ A) (hne : u ≠ v) :
      Disjoint (range u) (range v) := by
    rcases hu with he | ⟨i, rfl⟩
    · subst u
      rcases hv with he | ⟨j, rfl⟩
      · exact False.elim (hne he.symm)
      · exact hoff j
    · rcases hv with he | ⟨j, rfl⟩
      · subst v
        exact (hoff i).symm
      · exact hpair i j (fun hij => hne (congrArg f hij))
  obtain ⟨V, ho, inc, L, hL⟩ := labels_on_compact_family A hA hi hd
  have he : boundaryEmbedding ∈ A := mem_insert _ _
  have hf (n : ℕ) : f n ∈ A := mem_insert_of_mem _ ⟨n, rfl⟩
  exact ⟨V, ho, inc _ he, fun n => inc _ (hf n), L, hL _ he, fun n => hL _ (hf n)⟩

/-- The PL condition uses the fixed source sphere model of the supplied
original graph construction. The map on round labels is the same h. -/
def MarkedPL (h : C(StandardSphere, Space3)) : Prop :=
  ∃ g : (Fin 4 → ℝ) → Space3,
    IsPLHomeomorphOn g BingOriginalSphereGraph.tetrahedronBoundary.space (range h) ∧
    ∀ x : BingOriginalSphereGraph.tetrahedronBoundary.space,
      g x.val = h (BingOriginalSphereGraph.tetrahedronSphereHomeomorph x)

private theorem markedPL_geometry {h : C(StandardSphere, Space3)} (hm : MarkedPL h) :
    IsPLSphere 2 (range h) ∧ Function.Injective h := by
  obtain ⟨g, hg, htag⟩ := hm
  have hs : IsPLSphere 2 BingOriginalSphereGraph.tetrahedronBoundary.space :=
    isPLSphere_simplexBoundary_std 2
  refine ⟨hs.of_isPLHomeomorphOn hg, ?_⟩
  intro p q heq
  let s := BingOriginalSphereGraph.tetrahedronSphereHomeomorph
  obtain ⟨x, rfl⟩ := s.surjective p
  obtain ⟨y, rfl⟩ := s.surjective q
  have he : x.val = y.val := hg.bijOn.injOn x.property y.property
    ((htag x).trans (heq.trans (htag y).symm))
  exact congrArg s (Subtype.ext he)

/-- All inputs refer to single independently chosen approximants. The
output fixes one cofinal strictly nested sequence and one continuous label
map agreeing at every original parameter on every one of its levels. -/
theorem original_labelled_levels
    (approx : ∀ d : ℝ, 0 < d → ∃ h : C(StandardSphere, Space3), MarkedPL h ∧
      range h ⊆ euclideanInside ∧ ∀ p, dist (h p) (boundaryEmbedding p) < d) :
    ∃ (f : ℕ → C(StandardSphere, Space3)) (B : ℕ → Set Space3)
      (V : Set Space3) (_ : IsOpen V) (he : range boundaryEmbedding ⊆ V)
      (inc : ∀ n, range (f n) ⊆ V) (L : C(↥V, StandardSphere)),
      (∀ n, MarkedPL (f n) ∧ IsPLBall 3 (B n) ∧ frontier (B n) = range (f n) ∧
        B n ⊆ euclideanInside ∧ ∀ p, dist (f n p) (boundaryEmbedding p) < (1 / 2 : ℝ)^n) ∧
      (∀ n, B n ⊆ interior (B (n + 1))) ∧
      (∀ K : Set Space3, IsCompact K → K ⊆ euclideanInside → ∃ n, K ⊆ interior (B n)) ∧
      (∀ p, L ⟨boundaryEmbedding p, he ⟨p, rfl⟩⟩ = p) ∧
      ∀ n p, L ⟨f n p, inc n ⟨p, rfl⟩⟩ = p := by
  let rate (n : ℕ) := (1 / 2 : ℝ)^n
  have hrate (n : ℕ) : 0 < rate n := by dsimp [rate]; positivity
  obtain ⟨f, B, rows, nest, cof⟩ := labelled_cofinal_exhaustion MarkedPL
    (fun d hd => by
      obtain ⟨h, hm, hu, hn⟩ := approx d hd
      exact ⟨h, hm, (markedPL_geometry hm).1, hu, hn⟩) rate hrate
  have decay : Filter.Tendsto rate Filter.atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have lim : Filter.Tendsto f Filter.atTop (𝓝 boundaryEmbedding) := by
    apply ContinuousMap.tendsto_iff_tendstoUniformly.mpr
    apply Metric.tendstoUniformly_iff.mpr
    intro ε hε
    filter_upwards [decay.eventually (gt_mem_nhds hε)] with n hn
    intro p
    exact (dist_comm ..).trans_lt (((rows n).2.2.2.2 p).trans hn)
  have fb (n : ℕ) : range (f n) ⊆ B n := (rows n).2.2.1 ▸
    (rows n).2.1.isPolyhedron.isCompact.isClosed.frontier_subset
  have off (n : ℕ) : Disjoint (range boundaryEmbedding) (range (f n)) := by
    apply disjoint_left.mpr
    intro x hx hy
    exact actualComplementPair.left_subset_compl ((rows n).2.2.2.1 (fb n hy))
      (boundaryEmbedding_range.subset hx)
  have mono : Monotone B := monotone_nat_of_le_succ (fun n => (nest n).trans interior_subset)
  have ordered (i j : ℕ) (hij : i < j) : Disjoint (range (f i)) (range (f j)) := by
    apply disjoint_left.mpr
    intro x hx hy
    have hfr := (rows j).2.2.1.symm.subset hy
    exact hfr.2 (interior_mono (mono (Nat.succ_le_of_lt hij)) (nest i (fb i hx)))
  obtain ⟨V, ho, he, inc, L, Le, Lf⟩ := labels_on_entire_exhaustion f lim
    (fun n => (markedPL_geometry (rows n).1).2) off (fun i j hij => by
      rcases lt_or_gt_of_ne hij with h | h
      · exact ordered i j h
      · exact (ordered j i h).symm)
  exact ⟨f, B, V, ho, he, inc, L, rows, nest, cof, Le, Lf⟩

/-- Paste the two corrected projections across the *actual* boundaries.
The pointwise estimate also applies on regions outside the shell. -/
theorem shell_retraction {B C D : Set Space3} (hB : IsClosed B) (hC : IsClosed C)
    (hBC : B ⊆ interior C) (f g : C(StandardSphere, Space3))
    (hf : frontier B = range f) (hg : frontier C = range g)
    (L : C(↥D, StandardSphere))
    (Lf : ∀ p (hp : f p ∈ D), L ⟨f p, hp⟩ = p)
    (Lg : ∀ p (hp : g p ∈ D), L ⟨g p, hp⟩ = p) :
    ∃ R : C(↥D, Space3), (∀ y, R y ∈ C \ interior B) ∧
      (∀ y : D, y.val ∈ C \ interior B → R y = y.val) ∧
      ∀ y : D, dist (R y) y.val ≤ max (dist (f (L y)) y.val) (dist (g (L y)) y.val) := by
  classical
  have fixf (y : D) (hy : y.val ∈ frontier B) : f (L y) = y.val := by
    obtain ⟨p, hp⟩ := hf.subset hy
    have hd : f p ∈ D := by rw [hp]; exact y.property
    have he : (⟨f p, hd⟩ : D) = y := Subtype.ext hp
    rw [← he, Lf p hd]
  have fixg (y : D) (hy : y.val ∈ frontier C) : g (L y) = y.val := by
    obtain ⟨p, hp⟩ := hg.subset hy
    have hd : g p ∈ D := by rw [hp]; exact y.property
    have he : (⟨g p, hd⟩ : D) = y := Subtype.ext hp
    rw [← he, Lg p hd]
  let outer (y : D) : Space3 := if y.val ∈ C then y.val else g (L y)
  have ho : Continuous outer := by
    apply Continuous.if _ continuous_subtype_val (g.continuous.comp L.continuous)
    intro y hy
    exact (fixg y ((continuous_subtype_val (p := D)).frontier_preimage_subset C hy)).symm
  let raw (y : D) : Space3 := if y.val ∈ B then f (L y) else outer y
  have hc : Continuous raw := by
    apply Continuous.if _ (f.continuous.comp L.continuous) ho
    intro y hy
    have hfr : y.val ∈ frontier B :=
      (continuous_subtype_val (p := D)).frontier_preimage_subset B hy
    have hin : y.val ∈ C := interior_subset (hBC (hB.frontier_subset hfr))
    simpa [outer, hin] using fixf y hfr
  have fs (p : StandardSphere) : f p ∈ C \ interior B := by
    have hy : f p ∈ frontier B := hf.symm.subset ⟨p, rfl⟩
    exact ⟨interior_subset (hBC (hB.frontier_subset hy)), hy.2⟩
  have gs (p : StandardSphere) : g p ∈ C \ interior B := by
    have hy : g p ∈ frontier C := hg.symm.subset ⟨p, rfl⟩
    exact ⟨hC.frontier_subset hy, fun hh => hy.2 (hBC (interior_subset hh))⟩
  refine ⟨⟨raw, hc⟩, ?_, ?_, ?_⟩
  · intro y
    by_cases hb : y.val ∈ B
    · simpa [raw, hb] using fs (L y)
    · by_cases h : y.val ∈ C
      · have hs : y.val ∈ C \ interior B := ⟨h, fun hh => hb (interior_subset hh)⟩
        simpa [raw, outer, hb, h] using hs
      · simpa [raw, outer, hb, h] using gs (L y)
  · intro y hy
    change raw y = y.val
    by_cases hb : y.val ∈ B
    · simpa [raw, hb] using fixf y ((mem_frontier_iff_notMem_interior hb).mpr hy.2)
    · simp [raw, outer, hb, hy.1]
  · intro y
    change dist (raw y) y.val ≤ _
    by_cases hb : y.val ∈ B
    · simpa [raw, hb] using le_max_left (dist (f (L y)) y.val) (dist (g (L y)) y.val)
    · by_cases h : y.val ∈ C
      · simpa [raw, outer, hb, h] using
          (dist_nonneg (x := f (L y)) (y := y.val)).trans
            (le_max_left (dist (f (L y)) y.val) (dist (g (L y)) y.val))
      · simpa [raw, outer, hb, h] using le_max_right (dist (f (L y)) y.val) (dist (g (L y)) y.val)

/-- Realize the controlled retraction homotopy on a shell. The budget on
the neighborhood retraction is only needed along the short segments. -/
theorem retract_segments {M D : Set Space3}
    (target : C(↥M, Space3)) (ht : ∀ x, target x ∈ M)
    (R : C(↥D, Space3)) (hR : ∀ y, R y ∈ M) (hfix : ∀ y : D, y.val ∈ M → R y = y.val)
    {a b : ℝ} (hnear : ∀ x : M, dist (target x) x.val ≤ a)
    (hroom : ∀ x : M, closedBall x.val a ⊆ D)
    (hbudget : ∀ (x : M) (y : D), dist y.val x.val ≤ a → dist (R y) y.val ≤ b) :
    ∃ H : C(unitInterval × ↥M, Space3),
      (∀ z, H z ∈ M) ∧ (∀ x, H (0, x) = x.val) ∧ (∀ x, H (1, x) = target x) ∧
      (∀ (x : M), target x = x.val → ∀ t, H (t, x) = x.val) ∧
      ∀ z, dist (H z) z.2.val ≤ b + a := by
  let line (z : unitInterval × ↥M) : Space3 :=
    z.2.val + (z.1 : ℝ) • (target z.2 - z.2.val)
  have hc : Continuous line := by dsimp [line]; fun_prop
  have hlen (z : unitInterval × ↥M) : dist (line z) z.2.val ≤ a := by
    have heq : line z - z.2.val = (z.1 : ℝ) • (target z.2 - z.2.val) := by
      dsimp [line]; abel
    rw [dist_eq_norm, heq, norm_smul, Real.norm_eq_abs, abs_of_nonneg z.1.property.1]
    exact (mul_le_of_le_one_left (norm_nonneg _) z.1.property.2).trans
      (by simpa only [dist_eq_norm] using hnear z.2)
  let path : C(unitInterval × ↥M, ↥D) :=
    ⟨fun z => ⟨line z, hroom z.2 (mem_closedBall.mpr (hlen z))⟩, hc.subtype_mk _⟩
  have eval (z : unitInterval × ↥M) {p : Space3} (he : line z = p) (hp : p ∈ M) :
      R (path z) = p := by
    have hval : (path z : Space3) = p := he
    exact (hfix (path z) (hval.symm ▸ hp)).trans hval
  refine ⟨R.comp path, fun z => hR (path z), ?_, ?_, ?_, ?_⟩
  · intro x
    exact eval (0, x) (by simp [line]) x.property
  · intro x
    exact eval (1, x) (by simp [line] <;> abel) (ht x)
  · intro x h t
    exact eval (t, x) (by simp [line, h]) x.property
  · intro z
    exact (dist_triangle (R (path z)) (path z : Space3) z.2.val).trans
      (add_le_add (hbudget z.2 (path z) (hlen z)) (hlen z))

/-- In a single tube, all inverse labels are defined and re-embedding the
label costs less than the given budget. -/
private theorem label_tube {V : Set Space3} (ho : IsOpen V)
    (he : range boundaryEmbedding ⊆ V) (L : C(↥V, StandardSphere))
    (Le : ∀ p, L ⟨boundaryEmbedding p, he ⟨p, rfl⟩⟩ = p)
    {b : ℝ} (hb : 0 < b) :
    ∃ r > 0, ∀ x ∈ thickening r (range boundaryEmbedding),
      ∃ hx : x ∈ V, dist (boundaryEmbedding (L ⟨x, hx⟩)) x < b := by
  let A : Set ↥V := {z | dist (boundaryEmbedding (L z)) z.val < b}
  have hA : IsOpen A := isOpen_lt
    ((boundaryEmbedding.continuous.comp L.continuous).dist continuous_subtype_val) continuous_const
  have hsub : range boundaryEmbedding ⊆ Subtype.val '' A := by
    rintro _ ⟨p, rfl⟩
    refine ⟨⟨boundaryEmbedding p, he ⟨p, rfl⟩⟩, ?_, rfl⟩
    change dist (boundaryEmbedding (L ⟨boundaryEmbedding p, _⟩)) (boundaryEmbedding p) < b
    rwa [Le, dist_self]
  obtain ⟨r, hr, hbuf⟩ := (isCompact_range boundaryEmbedding.continuous).exists_thickening_subset_open
    (ho.isOpenMap_subtype_val A hA) hsub
  refine ⟨r, hr, ?_⟩
  intro x hx
  obtain ⟨y, hy, rfl⟩ := hbuf hx
  exact ⟨y.property, hy⟩

/-- The same index confines the shells with every possible later outer end. -/
theorem tail_in_window (B : ℕ → Set Space3) (bu : ∀ n, B n ⊆ euclideanInside)
    (nest : ∀ n, B n ⊆ interior (B (n + 1)))
    (cof : ∀ K : Set Space3, IsCompact K → K ⊆ euclideanInside → ∃ n, K ⊆ interior (B n))
    {W : Set Space3} (wo : IsOpen W) (sw : range boundaryEmbedding ⊆ W) :
    ∃ N : ℕ, ∀ i, N ≤ i → ∀ j, B j \ interior (B i) ⊆ W := by
  have deep : euclideanTile \ W ⊆ euclideanInside := by
    intro x hx
    rcases euclideanInside_union_boundary.symm.subset hx.1 with h | h
    · exact h
    · exact False.elim (hx.2 (sw (boundaryEmbedding_range.symm.subset h)))
  obtain ⟨N, hN⟩ := cof _ (euclideanTile_isCompact.diff wo) deep
  have mono : Monotone B := monotone_nat_of_le_succ (fun n => (nest n).trans interior_subset)
  refine ⟨N, ?_⟩
  intro i hi j x hx
  by_contra hw
  have htile : x ∈ euclideanTile := euclideanInside_union_boundary.subset (Or.inl (bu j hx.1))
  exact hx.2 (interior_mono (mono hi) (hN ⟨htile, hw⟩))

/-- Applied to the outputs of original_labelled_levels, this gives a
strong deformation retraction of every sufficiently late actual shell.
Its endpoint uses the common exact labels, and its physical displacement
and the label reconstruction error have one uniform strict budget. -/
theorem late_shell_tracks (f : ℕ → C(StandardSphere, Space3)) (B : ℕ → Set Space3)
    (closed : ∀ n, IsClosed (B n)) (fr : ∀ n, frontier (B n) = range (f n))
    (bu : ∀ n, B n ⊆ euclideanInside)
    (nest : ∀ n, B n ⊆ interior (B (n + 1)))
    (cof : ∀ K : Set Space3, IsCompact K → K ⊆ euclideanInside → ∃ n, K ⊆ interior (B n))
    (rate : ∀ n p, dist (f n p) (boundaryEmbedding p) < (1 / 2 : ℝ)^n)
    {V : Set Space3} (vo : IsOpen V) (he : range boundaryEmbedding ⊆ V)
    (L : C(↥V, StandardSphere)) (Le : ∀ p, L ⟨boundaryEmbedding p, he ⟨p, rfl⟩⟩ = p)
    (Lf : ∀ n p (hx : f n p ∈ V), L ⟨f n p, hx⟩ = p)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∀ i j, N ≤ i → i < j →
      ∃ (sub : B j \ interior (B i) ⊆ V)
        (H : C(unitInterval × ↥(B j \ interior (B i)), Space3)),
        (∀ z, H z ∈ B j \ interior (B i)) ∧ (∀ x, H (0, x) = x.val) ∧
        (∀ x, H (1, x) = f i (L ⟨x.val, sub x.property⟩)) ∧
        (∀ x, x.val ∈ range (f i) → ∀ t, H (t, x) = x.val) ∧
        (∀ z, dist (H z) z.2.val < ε) ∧
        ∀ x : ↥(B j \ interior (B i)), dist (boundaryEmbedding (L ⟨x.val, sub x.property⟩)) x.val < ε := by
  classical
  obtain ⟨r, hr, large⟩ := label_tube vo he L Le (show 0 < ε / 8 by linarith)
  let a := min (ε / 8) (r / 4)
  have ha : 0 < a := lt_min (by linarith) (by linarith)
  have haε : a ≤ ε / 8 := min_le_left _ _
  have har : a ≤ r / 4 := min_le_right _ _
  obtain ⟨s, hs, small⟩ := label_tube vo he L Le (half_pos ha)
  let S := range boundaryEmbedding
  obtain ⟨N₀, htube⟩ := tail_in_window B bu nest cof
    (isOpen_thickening.inter isOpen_thickening :
      IsOpen (thickening s S ∩ thickening (r / 4) S))
    (subset_inter (self_subset_thickening hs S) (self_subset_thickening (by linarith) S))
  have decay : Filter.Tendsto (fun n : ℕ => (1 / 2 : ℝ)^n) Filter.atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  obtain ⟨N₁, hN₁⟩ := Filter.eventually_atTop.mp (decay.eventually (gt_mem_nhds (half_pos ha)))
  refine ⟨max N₀ N₁, ?_⟩
  intro i j hi hij
  have hi₀ := (le_max_left N₀ N₁).trans hi
  have hi₁ := (le_max_right N₀ N₁).trans hi
  have hj₁ := hi₁.trans hij.le
  let M := B j \ interior (B i)
  have sub : M ⊆ V := fun x hx => (small x (htube i hi₀ j hx).1).choose
  have xe (x : M) : dist (boundaryEmbedding (L ⟨x.val, sub x.property⟩)) x.val < a / 2 :=
    (small x.val (htube i hi₀ j x.property).1).choose_spec
  have expanded (x : M) (y : Space3) (hy : dist y x.val ≤ a) : y ∈ thickening r S := by
    obtain ⟨q, hq, hdist⟩ := mem_thickening_iff.mp (htube i hi₀ j x.property).2
    exact mem_thickening_iff.mpr ⟨q, hq, (dist_triangle y x.val q).trans_lt (by linarith)⟩
  have mono : Monotone B := monotone_nat_of_le_succ (fun n => (nest n).trans interior_subset)
  have inside : B i ⊆ interior (B j) :=
    (nest i).trans (interior_mono (mono (Nat.succ_le_of_lt hij)))
  obtain ⟨R, rM, rfix, rdist⟩ := shell_retraction (closed i) (closed j) inside
    (f i) (f j) (fr i) (fr j) L (Lf i) (Lf j)
  let inclusion : C(↥M, ↥V) := ⟨Set.inclusion sub, continuous_inclusion sub⟩
  let target := (f i).comp (L.comp inclusion)
  have tar (x : M) : target x = f i (L ⟨x.val, sub x.property⟩) := rfl
  have tm (x : M) : target x ∈ M := by
    have hfr : target x ∈ frontier (B i) := (fr i).symm.subset ⟨L (inclusion x), rfl⟩
    exact ⟨interior_subset (inside ((closed i).frontier_subset hfr)), hfr.2⟩
  have near (x : M) : dist (target x) x.val ≤ a := by
    let p := L (inclusion x)
    apply (dist_triangle (target x) (boundaryEmbedding p) x.val).trans
    have h₁ : dist (target x) (boundaryEmbedding p) < a / 2 := (rate i p).trans (hN₁ i hi₁)
    have h₂ : dist (boundaryEmbedding p) x.val < a / 2 := xe x
    linarith
  have room (x : M) : closedBall x.val a ⊆ V := fun y hy =>
    (large y (expanded x y (mem_closedBall.mp hy))).choose
  have budget (x : M) (y : V) (hy : dist y.val x.val ≤ a) : dist (R y) y.val ≤ ε / 4 := by
    have hdist : dist (boundaryEmbedding (L y)) y.val < ε / 8 :=
      (large y.val (expanded x y.val hy)).choose_spec
    have cost (n : ℕ) (hn : N₁ ≤ n) : dist (f n (L y)) y.val ≤ ε / 4 := by
      apply (dist_triangle _ (boundaryEmbedding (L y)) _).trans
      have hb : dist (f n (L y)) (boundaryEmbedding (L y)) < a / 2 :=
        (rate n (L y)).trans (hN₁ n hn)
      linarith
    exact (rdist y).trans (max_le (cost i hi₁) (cost j hj₁))
  obtain ⟨H, hM, h0, h1, hfixed, hsmall⟩ :=
    retract_segments target tm R rM rfix near room budget
  refine ⟨sub, H, hM, h0, (fun x => (h1 x).trans (tar x)), ?_, ?_, ?_⟩
  · rintro x ⟨p, hp⟩ t
    apply hfixed x _ t
    rw [tar]
    have hv : f i p ∈ V := hp.symm ▸ sub x.property
    have hx : (⟨x.val, sub x.property⟩ : V) = ⟨f i p, hv⟩ := Subtype.ext hp.symm
    rw [hx, Lf i p hv, hp]
  · intro z
    exact (hsmall z).trans_lt (by linarith)
  · intro x
    exact (xe x).trans (by linarith)

private theorem source_label_modulus {η : ℝ} (hη : 0 < η) :
    ∃ d > 0, ∀ p q : StandardSphere,
      dist (boundaryEmbedding p) (boundaryEmbedding q) < d → dist p q < η := by
  let S := range boundaryEmbedding
  letI : CompactSpace ↥S := isCompact_iff_compactSpace.mp (isCompact_range boundaryEmbedding.continuous)
  let s := boundaryEmbedding_isClosedEmbedding.isEmbedding.toHomeomorph
  obtain ⟨d, hd, hk⟩ := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous s.symm.continuous) η hη
  refine ⟨d, hd, ?_⟩
  intro p q hpq
  have h : dist (s p) (s q) < d := hpq
  simpa only [s.symm_apply_apply] using hk h

/-- The analytic part of the original bridge, stated directly from its
single-scale input. Both the ambient point and its original source label
move less than ε throughout the actual shell deformation. -/
theorem original_small_shells
    (approx : ∀ d : ℝ, 0 < d → ∃ h : C(StandardSphere, Space3), MarkedPL h ∧
      range h ⊆ euclideanInside ∧ ∀ p, dist (h p) (boundaryEmbedding p) < d) :
    ∃ (f : ℕ → C(StandardSphere, Space3)) (B : ℕ → Set Space3) (V : Set Space3)
      (he : range boundaryEmbedding ⊆ V) (inc : ∀ n, range (f n) ⊆ V) (L : C(↥V, StandardSphere)),
      IsOpen V ∧
      (∀ n, MarkedPL (f n) ∧ IsPLBall 3 (B n) ∧ frontier (B n) = range (f n) ∧
        B n ⊆ euclideanInside ∧ ∀ p, dist (f n p) (boundaryEmbedding p) < (1 / 2 : ℝ)^n) ∧
      (∀ n, B n ⊆ interior (B (n + 1))) ∧
      (∀ K : Set Space3, IsCompact K → K ⊆ euclideanInside → ∃ n, K ⊆ interior (B n)) ∧
      (∀ p, L ⟨boundaryEmbedding p, he ⟨p, rfl⟩⟩ = p) ∧
      (∀ n p, L ⟨f n p, inc n ⟨p, rfl⟩⟩ = p) ∧
      ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ i j, N ≤ i → i < j →
        ∃ (sub : B j \ interior (B i) ⊆ V)
          (H : C(unitInterval × ↥(B j \ interior (B i)), ↥(B j \ interior (B i)))),
          (∀ x, H (0, x) = x) ∧ (∀ x, (H (1, x)).val = f i (L ⟨x.val, sub x.property⟩)) ∧
          (∀ x, x.val ∈ range (f i) → ∀ t, H (t, x) = x) ∧
          (∀ z, dist (H z).val z.2.val < ε) ∧
          (∀ x : ↥(B j \ interior (B i)), dist (boundaryEmbedding (L ⟨x.val, sub x.property⟩))
            x.val < ε) ∧
          ∀ z, dist (L ⟨(H z).val, sub (H z).property⟩) (L ⟨z.2.val, sub z.2.property⟩) < ε := by
  obtain ⟨f, B, V, vo, he, inc, L, rows, nest, cof, Le, Lf⟩ := original_labelled_levels approx
  refine ⟨f, B, V, he, inc, L, vo, rows, nest, cof, Le, Lf, ?_⟩
  intro ε hε
  obtain ⟨d, hd, labels⟩ := source_label_modulus hε
  let a := min (ε / 2) (d / 4)
  have ha : 0 < a := lt_min (half_pos hε) (by linarith)
  have haε : a < ε := (min_le_left _ _).trans_lt (half_lt_self hε)
  have had : a ≤ d / 4 := min_le_right _ _
  obtain ⟨N, good⟩ := late_shell_tracks f B (fun n => (rows n).2.1.isPolyhedron.isCompact.isClosed)
    (fun n => (rows n).2.2.1) (fun n => (rows n).2.2.2.1) nest cof
    (fun n => (rows n).2.2.2.2) vo he L Le (fun n p _ => Lf n p) ha
  refine ⟨N, ?_⟩
  intro i j hi hij
  obtain ⟨sub, G, gm, g0, g1, fixed, track, recon⟩ := good i j hi hij
  let M := B j \ interior (B i)
  let H : C(unitInterval × ↥M, ↥M) := ⟨fun z => ⟨G z, gm z⟩, G.continuous.subtype_mk _⟩
  let l (x : M) := L ⟨x.val, sub x.property⟩
  refine ⟨sub, H, fun x => Subtype.ext (g0 x), g1,
    (fun x hx t => Subtype.ext (fixed x hx t)), (fun z => (track z).trans haε),
    (fun x => (recon x).trans haε), ?_⟩
  intro z
  apply labels (l (H z)) (l z.2)
  have h := dist_triangle (boundaryEmbedding (l (H z))) (G z) (boundaryEmbedding (l z.2))
  have h' := dist_triangle (G z) z.2.val (boundaryEmbedding (l z.2))
  have h₁ : dist (boundaryEmbedding (l (H z))) (G z) < a := recon (H z)
  have h₂ := track z
  have h₃ : dist z.2.val (boundaryEmbedding (l z.2)) < a := (dist_comm ..).trans_lt (recon z.2)
  linarith

/-- The finite crossing calculation used in the wall argument. A
relatively isolated box with exactly two boundary marks on a transverse
one-manifold contains an actual PL arc component with just those ends.
Circle components elsewhere in the box are permitted. -/
theorem crossing_box_arc (K : Geometry.SimplicialComplex ℝ Space3) [Finite K.faces]
    (hK : IsCombinatorialManifoldWithBoundary 1 K) {W Z : Set Space3}
    (hW : IsOpen W) (hZ : IsOpen Z) (sep : Disjoint W Z) (cover : K.space ⊆ W ∪ Z)
    {a b : Space3} (marks : (boundaryComplex 1 K).space ∩ W = {a, b}) :
    ∃ c : (SimplicialComplex.edgeGraph K).ConnectedComponent,
      IsPLBall 1 (graphComponentComplex K c).space ∧ (graphComponentComplex K c).space ⊆ W ∧
      (boundaryComplex 1 (graphComponentComplex K c)).space = {a, b} ∧
      ∀ d, a ∈ (graphComponentComplex K d).space → d = c := by
  classical
  have ha : a ∈ (boundaryComplex 1 K).space ∩ W := marks.symm.subset (by simp)
  have va : a ∈ K.vertices :=
    ((mem_boundaryComplex_one_space_iff K (fun t ht => hK.card_le K ht)).mp ha.1).1
  let v : K.vertices := ⟨a, va⟩
  let c := (SimplicialComplex.edgeGraph K).connectedComponentMk v
  let w : c.supp := ⟨v, SimpleGraph.ConnectedComponent.connectedComponentMk_mem⟩
  let C := graphComponentComplex K c
  letI : Finite C.faces := (graphComponentComplex_faces_finite K c).to_subtype
  have cm : IsCombinatorialManifoldWithBoundary 1 C := graphComponentComplex_isManifoldWithBoundary K hK c
  have degree : ((SimplicialComplex.edgeGraph C).neighborSet (graphComponentVertex K c w)).ncard = 1 :=
    (graphComponentEdgeGraph_neighborSet_ncard K c w).trans
      ((hK.mem_boundaryComplex_one_space_iff_degree_eq_one K v).mp ha.1)
  have enda : a ∈ (boundaryComplex 1 C).space :=
    (cm.mem_boundaryComplex_one_space_iff_degree_eq_one C (graphComponentVertex K c w)).mpr degree
  have ina := boundaryComplex_space_subset 1 C enda
  have cs : C.space ⊆ W := by
    rcases (graphComponentComplex_space_isConnected K c).isPreconnected.subset_or_subset hW hZ sep
      ((graphComponentComplex_space_subset K c).trans cover) with h | h
    · exact h
    · exact False.elim (disjoint_left.mp sep ha.2 (h ina))
  have bdsub : (boundaryComplex 1 C).space ⊆ (boundaryComplex 1 K).space := by
    intro x hx
    let u : C.vertices := ⟨x, ((mem_boundaryComplex_one_space_iff C
      (fun t ht => cm.card_le C ht)).mp hx).1⟩
    obtain ⟨z, hzu⟩ := graphComponentVertex_surjective K c u
    have d₀ := (cm.mem_boundaryComplex_one_space_iff_degree_eq_one C u).mp hx
    have dz : ((SimplicialComplex.edgeGraph K).neighborSet z.1).ncard = 1 :=
      (graphComponentEdgeGraph_neighborSet_ncard K c z).symm.trans (by rw [hzu]; exact d₀)
    have hz := (hK.mem_boundaryComplex_one_space_iff_degree_eq_one K z.1).mpr dz
    have heq : (z.1 : Space3) = x := congrArg (fun u : C.vertices => (u : Space3)) hzu
    exact heq ▸ hz
  have only : (boundaryComplex 1 C).space ⊆ {a,b} := fun x hx =>
    marks.subset ⟨bdsub hx, cs (boundaryComplex_space_subset 1 C hx)⟩
  have endb : b ∈ (boundaryComplex 1 C).space := by
    by_contra hn
    apply cm.boundaryComplex_one_space_ne_singleton C a
    refine Subset.antisymm ?_ (singleton_subset_iff.mpr enda)
    intro x hx
    rcases mem_insert_iff.mp (only hx) with h | h
    · exact mem_singleton_iff.mpr h
    · exact False.elim (hn ((mem_singleton_iff.mp h) ▸ hx))
  refine ⟨c, isPLBall_one_of_edgeGraph_connected_of_exists_degree_one C cm
    (edgeGraph_graphComponentComplex_connected K c) ⟨_, degree⟩, cs, Subset.antisymm only ?_, ?_⟩
  · intro x hx
    rcases mem_insert_iff.mp hx with h | h
    · exact h.symm ▸ enda
    · exact (mem_singleton_iff.mp h).symm ▸ endb
  · intro d had
    by_contra hd
    exact disjoint_left.mp (pairwise_disjoint_graphComponentComplex_space K hd) had ina

/-- One bounded Schoenflies ball works simultaneously for every metric
ball containing the prism boundary. -/
theorem ball_in_all_containing_closedBalls {P : Set Space3} (hp : IsPLSphere 2 P) :
    ∃ E : Set Space3, IsPLBall 3 E ∧ frontier E = P ∧
      ∀ (q : Space3) (r : ℝ), P ⊆ closedBall q r → E ⊆ closedBall q r := by
  obtain ⟨E, hE, hfr, hb, _, _, _, _, _⟩ := hp.exists_isPLBall_complement_components
  have hdim : 1 < Module.rank ℝ Space3 := by
    rw [← Module.finrank_eq_rank]
    norm_num [Space3]
  refine ⟨E, hE, hfr, ?_⟩
  intro q r hP
  exact subset_closure.trans (BingOriginalInsideEuclidean.bounded_closure_subset_of_frontier_subset
    Metric.isBounded_closedBall (isPathConnected_compl_closedBall hdim q r).isConnected hb
    (hfr.symm ▸ hP))

end RauzyN4.HomeomorphicApproximationCapture
end
end OriginBingHomeomorphicApproximationGeometry
/- END BingHomeomorphicApproximationGeometry -/
