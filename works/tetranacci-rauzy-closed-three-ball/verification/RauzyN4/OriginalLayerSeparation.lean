import RauzyN4.OriginalLayerRootGerm
import RauzyN4.OriginalClosedSideGeometry

/-! Exact separation away from the fixed early root, and one fixed root
window for arbitrary whole-layer enlargements. No end-product or group
faithfulness assertion is used. -/
noncomputable section
open Set Topology Classical
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear
namespace RauzyN4.OriginalLayerSeparation
open SphericalCoreDomains OriginalPLSurfaceCore OriginalSurfaceCoreExhaustion
open OriginalComplementComponents OriginalCompactLayer OriginalLayerPolyhedron
open OriginalRelativeLayerSource OriginalIncompressibleEndSurfaces
open OriginalRegionLayerGeometry OriginalClosedSideGeometry
set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
variable {O : Set SphereThree} {hO : ControlledDomain O} {p : SphereThree}

/-- The only boundary that persists when a later original layer is enlarged
strictly is the fixed early root. The old late boundary becomes interior. -/
theorem original_away_root_inside_later
    (C D F : EndSurfaceCore O hO p)
    (hDF : D.carrier ⊆ interior F.carrier) (i : Index O) :
    carrier C D i \ surface C i ⊆ interior (carrier C F i) := by
  intro x hx
  rw [carrier_interior]
  have hC : x ∈ regionOf C i ∪ surface C i :=
    (region_closure C i) ▸ hx.1.1
  exact ⟨hC.resolve_right hx.2,
    fun hF => hx.1.2 (later_ambient_closure_inside D F hDF i hF)⟩

/-- Literal coordinate version, retaining the same original chart and root. -/
theorem coordinate_away_root_inside_later
    (C D F : EndSurfaceCore O hO p)
    (hDF : D.carrier ⊆ interior F.carrier) (i : Index O) :
    coordinateCarrier C D i \ rootCoordinates C i ⊆
      interior (coordinateCarrier C F i) := by
  intro x hx
  have hn : coordinateChart p x ∉ surface C i := by
    rintro ⟨y, hy, he⟩
    exact hx.2 ((coordinateChart_open p).injective he ▸ hy)
  have hi := original_away_root_inside_later C D F hDF i ⟨hx.1, hn⟩
  change x ∈ interior (coordinateChart p ⁻¹' carrier C F i)
  rw [← (coordinateChart_open p).isOpenMap.preimage_interior_eq_interior_preimage
    (coordinateChart_open p).continuous]
  exact hi

/-- A fixed open coordinate window determined only by the original late
core; it is independent of every subsequent enlargement. -/
def rootWindow (D : EndSurfaceCore O hO p) : Set R3Coordinates :=
  coordinateChart p ⁻¹' interior D.carrier

theorem rootWindow_open (D : EndSurfaceCore O hO p) : IsOpen (rootWindow D) :=
  isOpen_interior.preimage (coordinateChart_open p).continuous

theorem rootWindow_contains_root (C D : EndSurfaceCore O hO p)
    (hCD : C.carrier ⊆ interior D.carrier) (i : Index O) :
    rootCoordinates C i ⊆ rootWindow D := by
  intro x hx
  exact hCD (surface_subset_core C i ⟨x, hx, rfl⟩)

/-- Every actual carrier between the whole original layer and its fixed
original closed end agrees with that end in the SAME fixed window. -/
theorem coordinate_expansion_fixed_window
    (C D : EndSurfaceCore O hO p) (i : Index O) (A : Set R3Coordinates)
    (hAU : A ⊆ endCoordinates C i) (hWA : coordinateCarrier C D i ⊆ A) :
    A ∩ rootWindow D = endCoordinates C i ∩ rootWindow D := by
  ext x
  constructor
  · rintro ⟨hx, hv⟩
    exact ⟨hAU hx, hv⟩
  · rintro ⟨hu, hv⟩
    change coordinateChart p x ∈ closedEndBranch C i at hu
    rw [closedEndBranch_eq_original_relative_closure] at hu
    have hW : x ∈ coordinateCarrier C D i := by
      refine ⟨hu.1, ?_⟩
      intro hD
      exact connectedComponentIn_subset _ _ hD (interior_subset hv)
    exact ⟨hWA hW, hv⟩

/-- The upper capture of one enlargement and the lower whole-layer
containment of the next give strict nesting away from the SAME root. -/
theorem enlargements_away_root_strict
    (C D F : EndSurfaceCore O hO p)
    (hDF : D.carrier ⊆ interior F.carrier) (i : Index O)
    (A B : Set R3Coordinates)
    (hA : A ⊆ coordinateCarrier C D i)
    (hB : coordinateCarrier C F i ⊆ B) :
    A \ rootCoordinates C i ⊆ interior B := by
  intro x hx
  exact interior_mono hB
    (coordinate_away_root_inside_later C D F hDF i ⟨hA hx.1, hx.2⟩)

/-- Root points need a relative, not ambient, neighborhood. One fixed root
window and strict ambient nesting off the root give a genuine interior
inclusion in the same original closed end. -/
theorem relative_interior_of_root_window
    {X : Type*} [TopologicalSpace X] (E A B S V : Set X)
    (hSV : S ⊆ V) (hV : IsOpen V)
    (haway : A \ S ⊆ interior B) (hwindow : E ∩ V ⊆ B) :
    (Subtype.val : E → X) ⁻¹' A ⊆
      interior ((Subtype.val : E → X) ⁻¹' B) := by
  have hopen : IsOpen ((Subtype.val : E → X) ⁻¹' (V ∪ interior B)) :=
    (hV.union isOpen_interior).preimage continuous_subtype_val
  have hsub : (Subtype.val : E → X) ⁻¹' (V ∪ interior B) ⊆
      (Subtype.val : E → X) ⁻¹' B := by
    intro x hx
    rcases hx with hv | hb
    · exact hwindow ⟨x.property, hv⟩
    · exact (interior_subset : interior B ⊆ B) hb
  intro x hx
  have hxopen : x ∈ (Subtype.val : E → X) ⁻¹' (V ∪ interior B) := by
    by_cases hs : x.val ∈ S
    · exact Or.inl (hSV hs)
    · exact Or.inr (haway ⟨hx, hs⟩)
  exact interior_maximal hsub hopen hxopen

end RauzyN4.OriginalLayerSeparation
