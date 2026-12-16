import RauzyN4.OriginalRelativeLayerSource
import RauzyN4.OriginalLayerExhaustion

/-! Same early root, later compact source: a literal germ and chart capture.
These statements do not move the root or claim interior capture at the root. -/
noncomputable section
open Set Topology Classical
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear
namespace RauzyN4.OriginalLayerRootGerm
open SphericalCoreDomains OriginalPLSurfaceCore OriginalSurfaceCoreExhaustion
open OriginalComplementComponents OriginalCompactLayer OriginalLayerPolyhedron
open OriginalRelativeLayerSource OriginalIncompressibleEndSurfaces
set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
variable {O : Set SphereThree} {hO : ControlledDomain O} {p : SphereThree}

theorem original_germ (C D F : EndSurfaceCore O hO p)
    (hDF : D.carrier ⊆ F.carrier) (i : Index O) :
    carrier C D i ∩ interior D.carrier = carrier C F i ∩ interior D.carrier := by
  ext x
  constructor
  · rintro ⟨hx, hxD⟩
    refine ⟨⟨hx.1, ?_⟩, hxD⟩
    intro hF
    exact connectedComponentIn_subset _ _ hF (hDF (interior_subset hxD))
  · rintro ⟨hx, hxD⟩
    refine ⟨⟨hx.1, ?_⟩, hxD⟩
    intro hD
    exact connectedComponentIn_subset _ _ hD (interior_subset hxD)

theorem coordinate_germ (C D F : EndSurfaceCore O hO p)
    (hCD : C.carrier ⊆ interior D.carrier) (hDF : D.carrier ⊆ F.carrier) (i : Index O) :
    ∃ V : Set R3Coordinates, IsOpen V ∧ rootCoordinates C i ⊆ V ∧
      coordinateCarrier C D i ∩ V = coordinateCarrier C F i ∩ V := by
  refine ⟨coordinateChart p ⁻¹' interior D.carrier,
    isOpen_interior.preimage (coordinateChart_open p).continuous, ?_, ?_⟩
  · intro x hx
    exact hCD (surface_subset_core C i ⟨x, hx, rfl⟩)
  · change (coordinateChart p ⁻¹' carrier C D i) ∩ _ =
      (coordinateChart p ⁻¹' carrier C F i) ∩ _
    rw [← preimage_inter, ← preimage_inter, original_germ C D F hDF i]

theorem coordinate_compact_capture (O : Set SphereThree) (hO : ControlledDomain O)
    (p : SphereThree) (hp : p ∉ O) (m : ℕ) (i : Index O) (K : Set R3Coordinates)
    (hK : IsCompact K)
    (hKB : coordinateChart p '' K ⊆ closedEndBranch (sequence O hO p hp m) i) :
    ∃ n : ℕ, m < n ∧ K ⊆ coordinateCarrier
      (sequence O hO p hp m) (sequence O hO p hp n) i := by
  obtain ⟨n, hmn, hn⟩ := OriginalLayerExhaustion.compact_capture O hO p hp m i
    (coordinateChart p '' K) (hK.image (coordinateChart_open p).continuous) hKB
  exact ⟨n, hmn, fun x hx => hn ⟨x, hx, rfl⟩⟩

theorem coordinate_compact_capture_after (O : Set SphereThree) (hO : ControlledDomain O)
    (p : SphereThree) (hp : p ∉ O) (m n₀ : ℕ) (i : Index O) (K : Set R3Coordinates)
    (hK : IsCompact K)
    (hKB : coordinateChart p '' K ⊆ closedEndBranch (sequence O hO p hp m) i) :
    ∃ k : ℕ, n₀ ≤ k ∧ m < k ∧ K ⊆ coordinateCarrier
      (sequence O hO p hp m) (sequence O hO p hp k) i := by
  obtain ⟨n, hmn, hn⟩ := coordinate_compact_capture O hO p hp m i K hK hKB
  refine ⟨max n n₀, le_max_right _ _,
    lt_of_lt_of_le hmn (le_max_left _ _), ?_⟩
  intro x hx
  exact OriginalLayerExhaustion.layer_mono_later O hO p hp m (le_max_left n n₀) i (hn hx)

end RauzyN4.OriginalLayerRootGerm
