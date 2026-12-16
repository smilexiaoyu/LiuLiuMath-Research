import RauzyN4.WalledArcTransverseDisk
import RauzyN4.TwoEndpointOneManifold
import RauzyN4.WalledSeamCircleElimination
import RauzyN4.WalledArcDiskFromClean

/-!
The actual marked spanning disk is produced from the original walled
boundary arc.  The partial double, relative transverse disk, unique
interval component, finite circle family, finite circle eliminations,
first-side disk and original-space marked parameter are all internal.
No spanning disk, hierarchy step or terminal-completion premise is
supplied.
-/
noncomputable section
open Set Topology Classical
open scoped Manifold
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear
open RauzyN4.WalledSurfaceCobordism RauzyN4.WalledArcPartialDouble

namespace RauzyN4.WalledArcDiskProducer

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3600000

local instance : DecidableEq E3 := Classical.decEq _
local instance : DecidableEq DoubleSpace := Classical.decEq _

theorem of_actual_partial_double
    (D : WalledSurfaceCobordism.Data) {A : Set E3} {γ : ℝ → E3}
    (B : WalledArcBoundary.Data D A γ) (R : WalledArcPartialDouble.Data D B) :
    Nonempty (WalledArcDiskMarking.Data D B) := by
  letI : Finite R.double.complex.faces := R.double.complex_finite.to_subtype
  letI : Finite R.double.seam.faces := R.double.seam_finite.to_subtype
  obtain ⟨V⟩ := WalledArcTransverseDisk.exists_actual_transverse_disk D B R
  letI : Finite V.intersection.faces := V.finite_intersection.to_subtype
  obtain ⟨T⟩ := TwoEndpointOneManifold.exists_actual_decomposition V.intersection
    V.intersection_manifold R.endpoints_distinct V.intersection_boundary
  let parts : ConnectedComponents V.intersection.space → Set DoubleSpace :=
    fun c => (connectedComponentComplex V.intersection c).space
  let H := parts T.arcComponent
  let circles : Set (Set DoubleSpace) := parts '' (T.circles : Set (ConnectedComponents V.intersection.space))
  have hfinite : circles.Finite := T.circles.finite_toSet.image parts
  have hHsub : H ⊆ V.intersection.space := fun x hx => T.cover.subset (Or.inl hx)
  have hCsub (c : ConnectedComponents V.intersection.space) (hc : c ∈ T.circles) :
      parts c ⊆ V.intersection.space := by
    intro x hx
    exact T.cover.subset (Or.inr (mem_iUnion.mpr ⟨c, mem_iUnion.mpr ⟨hc, hx⟩⟩))
  have h0H : R.endpoint0 ∈ H :=
    T.zero ▸ T.embedding.bijOn.mapsTo (show (0 : ℝ) ∈ Icc (0 : ℝ) 1 from ⟨le_rfl, zero_le_one⟩)
  have h1H : R.endpoint1 ∈ H :=
    T.one ▸ T.embedding.bijOn.mapsTo (show (1 : ℝ) ∈ Icc (0 : ℝ) 1 from ⟨zero_le_one, le_rfl⟩)
  have hendsH : ({R.endpoint0, R.endpoint1} : Set DoubleSpace) ⊆ H := by
    rintro x (rfl | rfl)
    · exact h0H
    · exact h1H
  have hrim : V.parameter '' stdSimplexBoundary 2 = R.firstArc ∪ R.secondArc :=
    V.rim_fixed.image_eq.trans R.rim_arcs
  have hCdis : circles.PairwiseDisjoint id := by
    rintro S ⟨c, hc, rfl⟩ W ⟨d, hd, rfl⟩ hne
    exact T.pairwise_disjoint (fun hcd => hne (congrArg parts hcd))
  have hcircle : ∀ J ∈ circles, IsPLSphere 1 J := by
    rintro J ⟨c, hc, rfl⟩
    exact T.circle_sphere c hc
  have hHC : ∀ J ∈ circles, Disjoint H J := by
    rintro J ⟨c, hc, rfl⟩
    exact (T.circles_disjoint_arc c hc).symm
  have hCBd : ∀ J ∈ circles, Disjoint J (boundaryComplex 2 R.double.seam).space := by
    rintro J ⟨c, hc, rfl⟩
    apply disjoint_left.mpr
    intro x hxC hxB
    have hxQF := V.intersection_space.subset (hCsub c hc hxC)
    have hxNB := (R.seam_proper.symm.subset hxB).2
    have hxrim := hrim.subset (V.proper.subset ⟨hxQF.1, hxNB⟩)
    have hxend : x ∈ ({R.endpoint0, R.endpoint1} : Set DoubleSpace) := by
      rcases hxrim with hxf | hxs
      · exact R.first_seam.subset ⟨hxf, hxQF.2⟩
      · exact R.second_seam.subset ⟨hxs, hxQF.2⟩
    exact disjoint_left.mp (T.circles_disjoint_arc c hc) hxC (hendsH hxend)
  have hsUnion : ⋃₀ circles = ⋃ c ∈ T.circles, parts c := by
    ext x
    constructor
    · intro hx
      obtain ⟨S, hSC, hxS⟩ := mem_sUnion.mp hx
      obtain ⟨c, hc, rfl⟩ := hSC
      exact mem_iUnion.mpr ⟨c, mem_iUnion.mpr ⟨hc, hxS⟩⟩
    · intro hx
      obtain ⟨c, hx⟩ := mem_iUnion.mp hx
      obtain ⟨hc, hx⟩ := mem_iUnion.mp hx
      exact mem_sUnion.mpr ⟨parts c, ⟨c, hc, rfl⟩, hx⟩
  have hintersection : V.disk ∩ R.double.seam.space = H ∪ ⋃₀ circles := by
    rw [← V.intersection_space, hsUnion]
    exact T.cover.symm
  have hcross : WalledSeamCircleElimination.HasCircleCrossings R V.disk circles := by
    let _ := combinatorialChartedSpace (double 3 R.double.complex)
      (isCombinatorialManifold_double_succ_succ R.double.complex R.double.manifold)
    rintro J ⟨c, hc, rfl⟩ y hy
    obtain ⟨x, hxC, hxy⟩ := hy
    have hx0 : x ≠ R.endpoint0 := fun hx =>
      disjoint_left.mp (T.circles_disjoint_arc c hc) hxC (hx.symm ▸ h0H)
    have hx1 : x ≠ R.endpoint1 := fun hx =>
      disjoint_left.mp (T.circles_disjoint_arc c hc) hxC (hx.symm ▸ h1H)
    exact V.crossings x (hCsub c hc hxC) hx0 hx1 y hxy.symm
  let S : WalledSeamCircleElimination.Data R H := {
    disk := V.disk
    parameter := V.parameter
    product := V.embedding
    subset := V.subset
    proper := V.proper
    circles := circles
    finite_circles := hfinite
    circles_sphere := hcircle
    circles_disjoint := hCdis
    circles_interior := hCBd
    arc_connected := T.arc_ball.isConnected.isPreconnected
    arc_closed := T.arc_closed
    arc_disjoint := hHC
    arc_anchor := ⟨R.endpoint0, h0H, R.endpoint0_boundary⟩
    intersection := hintersection
    crossings := hcross }
  obtain ⟨Q, q, hq, hQN, hfix, hQproper, hQseam⟩ := S.exists_actual_circle_free_disk
  have hqproper : Q ∩ (boundaryComplex 3 R.double.complex).space =
      q '' stdSimplexBoundary 2 := hQproper.trans hfix.image_eq.symm
  have hqrim : q '' stdSimplexBoundary 2 = R.firstArc ∪ R.secondArc :=
    hfix.image_eq.trans hrim
  exact WalledArcDiskFromClean.of_actual_clean_disk D B R hq hQN hqproper hqrim
    T.embedding T.zero T.one hQseam

/-- The unconditional actual marked spanning-disk producer. -/
theorem exists_actual_disk
    (D : WalledSurfaceCobordism.Data) {A : Set E3} {γ : ℝ → E3}
    (B : WalledArcBoundary.Data D A γ) : Nonempty (WalledArcDiskMarking.Data D B) := by
  obtain ⟨R⟩ := WalledArcPartialDouble.exists_actual_double_disk D B
  exact of_actual_partial_double D B R

end RauzyN4.WalledArcDiskProducer
