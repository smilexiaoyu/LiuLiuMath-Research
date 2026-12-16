import RauzyN4.R148ActualSphereCompactification

/-! The actual two sides and the actual exhaustion complements in S³.
The open window is the image of the original metric ball, so the existing
two-sided H0 maps apply without replacing the metric or assuming the
fractal boundary is already a sphere. -/

noncomputable section
open Set Topology
open DifferentialGeometry.Topology
namespace RauzyN4.R148ActualSphereSides
open BoundaryPunctureExhaustion R148ActualSphereCompactification
set_option autoImplicit false
set_option maxHeartbeats 4000000

theorem originalPlaneTile_isCompact : IsCompact (planeTranslate 0) := by
  have h : IsCompact (Subtype.val ⁻¹' originalTile : Set stablePlane) := by
    apply _root_.Topology.IsInducing.subtypeVal.isCompact_preimage' originalTile_isCompact
    intro x hx
    exact ⟨⟨x, originalTile_subset_plane hx⟩, rfl⟩
  simpa only [planeTranslate, translatedTile_zero, Set.preimage] using h

def sphereTile : Set SphereThree := planeToSphere '' planeTranslate 0

theorem sphereTile_isCompact : IsCompact sphereTile :=
  originalPlaneTile_isCompact.image planeToSphere.continuous

theorem sphereTile_isClosed : IsClosed sphereTile := sphereTile_isCompact.isClosed

theorem sphereTile_preimage : planeToSphere ⁻¹' sphereTile = planeTranslate 0 :=
  preimage_image_eq _ planeToSphere_injective

theorem sphereTile_frontier_preimage :
    planeToSphere ⁻¹' frontier sphereTile = frontier (planeTranslate 0) := by
  rw [planeToSphere_isOpenEmbedding.isOpenMap.preimage_frontier_eq_frontier_preimage
    planeToSphere.continuous, sphereTile_preimage]

theorem actualSphereBoundary_eq_frontier : actualSphereBoundary = frontier sphereTile := by
  ext y
  constructor
  · rintro ⟨x, rfl⟩
    change planeToSphere x.val ∈ frontier sphereTile
    change x.val ∈ planeToSphere ⁻¹' frontier sphereTile
    rw [sphereTile_frontier_preimage]
    exact x.property
  · intro hy
    obtain ⟨x, _, rfl⟩ := sphereTile_isClosed.frontier_subset hy
    have hx : x ∈ frontier (planeTranslate 0) := by
      rw [← sphereTile_frontier_preimage]
      exact hy
    exact ⟨⟨x, hx⟩, rfl⟩

theorem sphereTile_interior_image :
    interior sphereTile = planeToSphere '' interior (planeTranslate 0) := by
  apply Subset.antisymm
  · intro y hy
    obtain ⟨x, _, rfl⟩ := interior_subset hy
    refine ⟨x, ?_, rfl⟩
    have h := planeToSphere_isOpenEmbedding.isOpenMap.preimage_interior_eq_interior_preimage
      planeToSphere.continuous sphereTile
    rw [sphereTile_preimage] at h
    rw [← h]
    exact hy
  · exact planeToSphere_isOpenEmbedding.isOpenMap.image_interior_subset _

def inside : Set SphereThree := planeToSphere '' interior (planeTranslate 0)
def outside : Set SphereThree := sphereTileᶜ
def omega : Set SphereThree := actualSphereBoundaryᶜ

theorem inside_isOpen : IsOpen inside :=
  planeToSphere_isOpenEmbedding.isOpenMap _ isOpen_interior

theorem outside_isOpen : IsOpen outside := sphereTile_isClosed.isOpen_compl
theorem omega_isOpen : IsOpen omega := actualSphereBoundary_isClosed.isOpen_compl

theorem omega_eq_inside_union_outside : omega = inside ∪ outside := by
  change actualSphereBoundaryᶜ =
    (planeToSphere '' interior (planeTranslate 0)) ∪ sphereTileᶜ
  rw [actualSphereBoundary_eq_frontier, ← sphereTile_interior_image,
    frontier, sphereTile_isClosed.closure_eq]
  ext y
  simp only [mem_compl_iff, mem_diff, mem_union]
  tauto

theorem inside_disjoint_outside : Disjoint inside outside := by
  rw [disjoint_left]
  intro y hy hi
  have hy' : y ∈ interior sphereTile := by
    rw [sphereTile_interior_image]
    exact hy
  exact hi (interior_subset hy')

theorem infinity_mem_outside : infinity ∈ outside := by
  rintro ⟨x, _, hx⟩
  exact planeToSphere_ne_infinity x hx

theorem inside_preimage : planeToSphere ⁻¹' inside = interior (planeTranslate 0) :=
  preimage_image_eq _ planeToSphere_injective

theorem outside_preimage : planeToSphere ⁻¹' outside = (planeTranslate 0)ᶜ := by
  change planeToSphere ⁻¹' sphereTileᶜ = (planeTranslate 0)ᶜ
  rw [preimage_compl, sphereTile_preimage]

theorem outside_eq_image_union_infinity :
    outside = planeToSphere '' (planeTranslate 0)ᶜ ∪ {infinity} := by
  ext y
  constructor
  · intro hy
    by_cases hi : y = infinity
    · exact Or.inr hi
    · have hr : y ∈ Set.range planeToSphere := by
        rw [planeToSphere_range]
        exact hi
      obtain ⟨x, rfl⟩ := hr
      refine Or.inl ⟨x, ?_, rfl⟩
      change x ∈ (planeTranslate 0)ᶜ
      rw [← outside_preimage]
      exact hy
  · rintro (⟨x, hx, rfl⟩ | rfl)
    · change x ∈ planeToSphere ⁻¹' outside
      rw [outside_preimage]
      exact hx
    · exact infinity_mem_outside

/-- Image of the unchanged plane ball used in the accepted H0 pro-system. -/
def window (p : BoundarySpace) (n : ℕ) : Set SphereThree :=
  planeToSphere '' Metric.ball p.val (εn n)

theorem window_isOpen (p : BoundarySpace) (n : ℕ) : IsOpen (window p n) :=
  planeToSphere_isOpenEmbedding.isOpenMap _ Metric.isOpen_ball

theorem window_preimage (p : BoundarySpace) (n : ℕ) :
    planeToSphere ⁻¹' window p n = Metric.ball p.val (εn n) :=
  preimage_image_eq _ planeToSphere_injective

theorem window_antitone (p : BoundarySpace) : Antitone (window p) := by
  intro n m hnm
  exact image_mono (Metric.ball_subset_ball (εn_antitone hnm))

/-- The open two-cover used by Alexander/Mayer--Vietoris is the literal
complement of the actual compact boundary stage. -/
theorem complement_closedStage (p : BoundarySpace) (n : ℕ) :
    (sphereClosedStage p n)ᶜ = omega ∪ window p n := by
  ext y
  constructor
  · intro hy
    by_cases hb : y ∈ actualSphereBoundary
    · obtain ⟨x, rfl⟩ := hb
      have hx : x ∉ An p n := by
        intro hx
        exact hy ⟨x, hx, rfl⟩
      have hd : dist x p < εn n := lt_of_not_ge hx
      exact Or.inr ⟨x.val, hd, rfl⟩
    · exact Or.inl hb
  · rintro (hy | ⟨x, hx, rfl⟩)
    · exact fun h => hy (sphereClosedStage_subset_boundary p n h)
    · rintro ⟨a, ha, heq⟩
      have hav : a.val = x := planeToSphere_injective heq
      have hd : εn n ≤ dist a p := ha
      change dist x p.val < εn n at hx
      change εn n ≤ dist a.val p.val at hd
      rw [hav] at hd
      exact (not_lt_of_ge hd) hx

/-- The two local side sets are precisely the original side/ball sets. -/
theorem inside_window_preimage (p : BoundarySpace) (n : ℕ) :
    planeToSphere ⁻¹' (inside ∩ window p n) =
      interior (planeTranslate 0) ∩ Metric.ball p.val (εn n) := by
  rw [preimage_inter, inside_preimage, window_preimage]

theorem outside_window_preimage (p : BoundarySpace) (n : ℕ) :
    planeToSphere ⁻¹' (outside ∩ window p n) =
      (planeTranslate 0)ᶜ ∩ Metric.ball p.val (εn n) := by
  rw [preimage_inter, outside_preimage, window_preimage]

end RauzyN4.R148ActualSphereSides
