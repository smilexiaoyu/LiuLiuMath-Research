import RauzyN4.BingPairedStageLimit
import RauzyN4.BingOriginalLabelDegree
import RauzyN4.BingNestedOrientationTest

noncomputable section
open Set Metric Topology ContinuousMap
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear
open DifferentialGeometry.LocalDegree DifferentialGeometry.Homology
open scoped unitInterval

namespace RauzyN4.BingAnchorChartDegree
open BingOriginalSphereRetraction BingActualPairedStage R148ActualEuclideanBoundarySphere

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1200000

abbrev Puncture (a : E) := ↥({a}ᶜ : Set E)

/-- Translate the actual puncture before radially retracting to the parameter sphere. -/
def radialEquiv (a : E) : Puncture a ≃ₕ S2 :=
  (((Homeomorph.subRight a : E ≃ₜ E).subtype (p := fun x => x ∈ ({a}ᶜ : Set E))
    (q := fun x => x ∈ ({0}ᶜ : Set E)) (fun x => by
      change x ≠ a ↔ x - a ≠ 0
      exact sub_ne_zero.symm)).toHomotopyEquiv).trans (DifferentialGeometry.Topology.puncturedSpaceSphereHomotopyEquiv E)

def originalAt {a : E} (ha : a ∈ euclideanInside) : C(S2,Puncture a) :=
  ⟨fun p => ⟨e p, fun he => actualComplementPair.left_subset_compl ha
     (he ▸ boundaryEmbedding_range.subset (mem_range_self p))⟩, e.continuous.subtype_mk _⟩

def winding {a : E} (f : C(S2,Puncture a)) : ℤ :=
  euclideanSphereDegree ((radialEquiv a).toFun.comp f)

theorem original_winding_unit {a : E} (ha : a ∈ euclideanInside) :
    IsUnit (winding (originalAt ha)) := by
  obtain ⟨s⟩ := BingOriginalSeparatingStage.exists_separating_stage a ha (ε := 1) one_pos
  exact (BingOriginalLabelDegree.original_degrees s (BingOriginalLabelDegree.sphereChart s)).2.1

def chartBoundary {a : E} {W : Set E} (s : Stage {a} W) : C(S2,Puncture a) := by
  refine ⟨fun p => ⟨s.chart p.val, ?_⟩, (s.chart.continuous.comp continuous_subtype_val).subtype_mk _⟩
  change s.chart p.val ≠ a
  intro he
  exact (s.boundary.subset (mem_image_of_mem s.chart p.property)).2
    (he.symm ▸ s.core (mem_singleton a))

def chartWinding {a : E} {W : Set E} (s : Stage {a} W) : ℤ := winding (chartBoundary s)

theorem chart_winding_unit {a : E} {W : Set E} (s : Stage {a} W) : IsUnit (chartWinding s) := by
  have ha := s.core (mem_singleton a)
  have hout : a ∉ frontier s.carrier := fun h => h.2 ha
  have hsub' : connectedComponentIn (frontier s.carrier)ᶜ a ⊆ interior s.carrier := by
    apply isPreconnected_connectedComponentIn.subset_left_of_subset_union isOpen_interior
      s.pl.isPolyhedron.isClosed.isOpen_compl (disjoint_left.mpr fun _ hx ho => ho (interior_subset hx)) _
      ⟨a, mem_connectedComponentIn hout, ha⟩
    intro x hx
    by_cases hi : x ∈ interior s.carrier
    · exact Or.inl hi
    · exact Or.inr (fun hc => (connectedComponentIn_subset _ _ hx) ⟨subset_closure hc, hi⟩)
  have hsub := hsub'.trans interior_subset
  let chart : S2 ≃ₜ ↥(frontier s.carrier) := (s.chart.image _).trans (Homeomorph.setCongr s.boundary)
  exact BingSeparatingPLRadial.radial_degree_isUnit s.pl.isPLSphere_frontier hout
    (s.pl.isPolyhedron.isCompact.isBounded.subset hsub) chart

/-- The action on the degree of every parameterized sphere is the same
integer multiplier. This holds for any self map of the punctured space. -/
private theorem winding_comp {a : E} (M : C(Puncture a,Puncture a)) (f : C(S2,Puncture a)) :
    winding (M.comp f) =
      euclideanSphereDegree (((radialEquiv a).toFun.comp M).comp (radialEquiv a).invFun) * winding f := by
  let R := radialEquiv a
  obtain ⟨K⟩ := R.left_inv
  let L := (ContinuousMap.Homotopy.refl (R.toFun.comp M)).comp (K.compContinuousMap f)
  change euclideanSphereDegree ((R.toFun.comp M).comp f) = _
  calc
    _ = euclideanSphereDegree (((R.toFun.comp M).comp R.invFun).comp (R.toFun.comp f)) :=
      (euclideanSphereDegree_eq_of_homotopy L).symm
    _ = _ := euclideanSphereDegree_comp _ _

/-- A genuine paid step preserves the winding around the protected original
anchor. The physical correction fixes the original boundary, whose degree is a unit. -/
theorem advance_preserves_winding {a : E} {W Ω : Set E} {s t : Stage {a} W} {α β : ℝ}
    (step : Advance Ω s t α β) : chartWinding t = chartWinding s := by
  obtain ⟨H,J,_,_,hH,_,_,_,ht⟩ := step.1
  have ha := s.inside (interior_subset (s.core (mem_singleton a)))
  have hHa : H a = a := hH (fun h => h.2 (mem_singleton a))
  let M : C(Puncture a,Puncture a) :=
    ⟨fun x => ⟨H x.val, fun h => x.property (H.injective (h.trans hHa.symm))⟩,
      (H.continuous.comp continuous_subtype_val).subtype_mk _⟩
  have hfix : M.comp (originalAt ha) = originalAt ha := by
    apply ContinuousMap.ext
    intro p
    apply Subtype.ext
    exact hH (fun h => actualComplementPair.left_subset_compl h.1.1
      (boundaryEmbedding_range.subset (mem_range_self p)))
  have hunit := original_winding_unit ha
  have hone := winding_comp M (originalAt ha)
  rw [hfix] at hone
  have hsign : euclideanSphereDegree (((radialEquiv a).toFun.comp M).comp (radialEquiv a).invFun) = 1 := by
    rcases Int.isUnit_iff.mp hunit with h | h <;> rw [h] at hone <;> omega
  have hm : chartBoundary t = M.comp (chartBoundary s) := by
    apply ContinuousMap.ext
    intro p
    exact Subtype.ext (ht (sphere_subset_closedBall p.property))
  unfold chartWinding
  rw [hm,winding_comp,hsign,one_mul]

/-- Reverse the incoming parameterization of the very same PL ball. -/
def reflected {a : E} {W : Set E} (s : Stage {a} W) : Stage {a} W :=
  { s with
    chart := (Homeomorph.neg E).trans s.chart
    boundary := by
      change (s.chart ∘ (fun x : E => -x)) '' _ = _
      rw [Set.image_comp, show (fun x : E => -x) '' sphere 0 1 = sphere 0 1 by
        ext x
        simp]
      exact s.boundary }

theorem reflected_winding {a : E} {W : Set E} (s : Stage {a} W) :
    chartWinding (reflected s) = -chartWinding s := by
  change euclideanSphereDegree (((radialEquiv a).toFun.comp (chartBoundary s)).comp
    (unitSphereAntipodal E)) = -chartWinding s
  rw [euclideanSphereDegree_comp,euclideanSphereDegree_antipodal 2]
  change chartWinding s * (-1 : ℤ) ^ 3 = _
  ring

/-- The actual seed can be oriented with the original sign while preserving its
carrier and all precision data. The other actual parameterization has the opposite sign. -/
theorem oriented_seeds {a : E} {W : Set E} (s : Stage {a} W) :
    ∃ good bad : Stage {a} W, good.carrier = s.carrier ∧ bad.carrier = s.carrier ∧
      chartWinding good = winding (originalAt (s.inside (interior_subset (s.core (mem_singleton a))))) ∧
      chartWinding bad = -chartWinding good := by
  let d := winding (originalAt (s.inside (interior_subset (s.core (mem_singleton a)))))
  have hu : IsUnit d := original_winding_unit _
  by_cases h : chartWinding s = d
  · exact ⟨s, reflected s, rfl, rfl, h, reflected_winding s⟩
  refine ⟨reflected s, s, rfl, rfl, ?_, by rw [reflected_winding, neg_neg]⟩
  change chartWinding (reflected s) = d
  rw [reflected_winding]
  rcases Int.isUnit_iff.mp hu with hp | hp <;>
    rcases Int.isUnit_iff.mp (chart_winding_unit s) with hs | hs <;> omega

end RauzyN4.BingAnchorChartDegree
