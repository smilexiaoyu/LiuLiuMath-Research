import RauzyN4.WalledAnnularCutBoundary
import RauzyN4.WalledAnnulusProducer

/-!
The complete annular branch starts from the current actual walled
cobordism.  It internally chooses the detected late circle and the
proper embedded annulus, constructs its small actual neighborhood
away from the old wall, constructs the entire marked neighborhood
product, and performs the same actual quarter cut.  Horizontal trace
labels follow from connectedness, avoidance of the whole wall, and
the original endpoint witnesses.
-/

noncomputable section
open Set Topology Classical
open scoped ContinuousMap
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear

namespace RauzyN4.WalledAnnularCutFactory

open WalledAnnularCutTopology

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000000

local instance : DecidableEq E3 := Classical.decEq _

private theorem subset_left_of_connected_closed_partition
    {X : Type*} [TopologicalSpace X] {S A B : Set X}
    (hS : IsPreconnected S) (hA : IsClosed A) (hB : IsClosed B)
    (hAB : Disjoint A B) (hcover : S ⊆ A ∪ B) (hSA : (S ∩ A).Nonempty) :
    S ⊆ A := by
  intro x hx
  rcases hcover hx with hxA | hxB
  · exact hxA
  · obtain ⟨y, _, hyA, hyB⟩ :=
      isPreconnected_closed_iff.mp hS A B hA hB hcover hSA ⟨x, hx, hxB⟩
    exact False.elim (disjoint_left.mp hAB hyA hyB)

/-- Both whole trace annuli belong to the specified old horizontal
faces.  An endpoint alone is not used to infer this: connectedness
and the actual closed, disjoint partition after removing the old
wall provide the inference. -/
theorem actual_trace_labels
    (D : WalledSurfaceCobordism.Data) (A : WalledAnnulusProducer.Data D)
    (C : RelativeAnnulusCutCore.Data D.carrier (A.map '' Cylinder) D.wallsᶜ)
    (S : RelativeAnnulusSeam.Coordinates C) :
    S.trace0.space ⊆ D.early.space ∧ S.trace1.space ⊆ D.late.space ∧
      Disjoint S.trace0.space (boundaryComplex 2 D.early).space ∧
      Disjoint S.trace1.space (boundaryComplex 2 D.late).space := by
  letI : Finite D.early.faces := D.finite_early.to_subtype
  letI : Finite D.late.faces := D.finite_late.to_subtype
  have hCircle : IsPLSphere 1 Circle := circle_space ▸ circle_sphere
  have h₀conn : IsPreconnected S.trace0.space := by
    rw [← S.trace0_product.image_eq]
    exact ((hCircle.isConnected.prod (isConnected_Icc zero_le_one)).image S.trace0Map
      S.trace0_product.isPiecewiseAffineOn.continuousOn).isPreconnected
  have h₁conn : IsPreconnected S.trace1.space := by
    rw [← S.trace1_product.image_eq]
    exact ((hCircle.isConnected.prod (isConnected_Icc zero_le_one)).image S.trace1Map
      S.trace1_product.isPiecewiseAffineOn.continuousOn).isPreconnected
  have h₀W : S.trace0.space ⊆ C.neighborhood.space :=
    fun _ hx => boundaryComplex_space_subset 3 C.neighborhood (S.trace0_boundary hx).1
  have h₁W : S.trace1.space ⊆ C.neighborhood.space :=
    fun _ hx => boundaryComplex_space_subset 3 C.neighborhood (S.trace1_boundary hx).1
  have h₀avoid : S.trace0.space ⊆ D.wallsᶜ := fun _ hx =>
    (C.neighborhood_region (h₀W hx)).2
  have h₁avoid : S.trace1.space ⊆ D.wallsᶜ := fun _ hx =>
    (C.neighborhood_region (h₁W hx)).2
  have h₀cover : S.trace0.space ⊆ D.early.space ∪ D.late.space := by
    intro x hx
    rcases D.boundary_cover.symm.subset (S.trace0_boundary hx).2 with hfaces | hwall
    · exact hfaces
    · exact False.elim (h₀avoid hx hwall)
  have h₁cover : S.trace1.space ⊆ D.late.space ∪ D.early.space := by
    intro x hx
    rcases D.boundary_cover.symm.subset (S.trace1_boundary hx).2 with hfaces | hwall
    · exact hfaces.elim Or.inr Or.inl
    · exact False.elim (h₁avoid hx hwall)
  obtain ⟨z, hz⟩ := hCircle.nonempty
  have hz₀ : A.map (z, 0) ∈ S.trace0.space := by
    have hm : A.map (z, 0) ∈ A.map '' (WalledAnnularCutTopology.Circle ×ˢ {(0 : ℝ)}) :=
      ⟨(z, 0), ⟨hz, rfl⟩, rfl⟩
    obtain ⟨p, hp, he⟩ := S.core0_eq.symm.subset hm
    have ht : p.2 = S.core0Level := hp.2
    have hpI : p.2 ∈ I := ht.symm ▸
      ⟨S.core0Level_mem.1.le, S.core0Level_mem.2.le⟩
    exact he ▸ S.trace0_product.bijOn.mapsTo ⟨hp.1, hpI⟩
  have hz₁ : A.map (z, 1) ∈ S.trace1.space := by
    have hm : A.map (z, 1) ∈ A.map '' (WalledAnnularCutTopology.Circle ×ˢ {(1 : ℝ)}) :=
      ⟨(z, 1), ⟨hz, rfl⟩, rfl⟩
    obtain ⟨p, hp, he⟩ := S.core1_eq.symm.subset hm
    have ht : p.2 = S.core1Level := hp.2
    have hpI : p.2 ∈ I := ht.symm ▸
      ⟨S.core1Level_mem.1.le, S.core1Level_mem.2.le⟩
    exact he ▸ S.trace1_product.bijOn.mapsTo ⟨hp.1, hpI⟩
  have h₀ : S.trace0.space ⊆ D.early.space :=
    subset_left_of_connected_closed_partition h₀conn
      (isPolyhedron_space D.early).isClosed (isPolyhedron_space D.late).isClosed
      D.disjoint_faces h₀cover
      ⟨A.map (z, 0), hz₀,
        (A.early_face (show (z, (0 : ℝ)) ∈ WalledAnnularCutTopology.Circle ×ˢ {(0 : ℝ)} from
          ⟨hz, rfl⟩)).1⟩
  have h₁ : S.trace1.space ⊆ D.late.space :=
    subset_left_of_connected_closed_partition h₁conn
      (isPolyhedron_space D.late).isClosed (isPolyhedron_space D.early).isClosed
      D.disjoint_faces.symm h₁cover
      ⟨A.map (z, 1), hz₁, (A.late_fixed z hz).symm ▸
        A.circle_late (A.parameter_product.bijOn.mapsTo hz)⟩
  refine ⟨h₀, h₁, ?_, ?_⟩
  · exact disjoint_left.mpr (fun _ hx hbd =>
      h₀avoid hx (D.wall_early.symm.subset hbd).1)
  · exact disjoint_left.mpr (fun _ hx hbd =>
      h₁avoid hx (D.wall_late.symm.subset hbd).1)

/-- This is the full annular branch of the actual hierarchy.  Every
circle, annulus, neighborhood, meridian, product, cut, wall and group
comparison is produced internally from the current walled data.
The returned boundary has two different actual components, so the
proper-arc branch can follow immediately. -/
theorem exists_actual_successor
    (D : WalledSurfaceCobordism.Data)
    (hbd : IsPreconnected (boundaryComplex 2 D.late).space)
    (hnot : ¬ IsPLBall 2 D.late.space) :
    ∃ T : WalledSurfaceCobordism.Data,
      ¬ IsPreconnected (boundaryComplex 2 T.late).space ∧
      T.lateEuler = D.lateEuler ∧ (T.HasMarkedProduct → D.HasMarkedProduct) := by
  letI : Finite D.carrier.faces := D.finite_carrier.to_subtype
  letI : Finite D.early.faces := D.finite_early.to_subtype
  letI : Finite (boundaryComplex 2 D.early).faces :=
    (boundaryComplex_faces_finite 2 D.early).to_subtype
  obtain ⟨A⟩ := WalledAnnulusProducer.exists_actual_annulus D hbd hnot
  have hwallpoly : IsPolyhedron D.walls := by
    rw [← D.wall_product.image_eq]
    exact D.wall_product.isPiecewiseAffineOn.isPolyhedron_image
      ((isPolyhedron_space (boundaryComplex 2 D.early)).prod isHPolytope_Icc.isPolyhedron)
  have hAU : A.map '' Cylinder ⊆ D.wallsᶜ :=
    fun _ hx hw => disjoint_left.mp A.avoids_old_walls hx hw
  obtain ⟨C, _, _, _⟩ := RelativeAnnulusCutCore.exists_of_actual_proper_annulus
    D.carrier D.manifold A.map A.embedding A.mapsTo_carrier A.proper
    hwallpoly.isClosed.isOpen_compl hAU
  obtain ⟨Z, _, hZcard, hKZ⟩ := exists_affineIndependent_openSimplex_superset 3
    (by simp [WalledSurfaceCobordism.E3]) (isPolyhedron_space D.carrier).isCompact.isBounded
  have hor : IsOrientable 3 D.carrier :=
    isOrientable_of_space_subset_convexHull D.carrier D.manifold Z hZcard
      (hKZ.trans (openSimplex_subset_convexHull Z))
  obtain ⟨S, ⟨P⟩⟩ := ActualCenteredAnnulusProduct.exists_actual_centered_product
    D.carrier D.manifold hor (by simp [WalledSurfaceCobordism.E3]) C A.embedding A.proper
  obtain ⟨h₀, h₁, h₀b, h₁b⟩ := actual_trace_labels D A C S
  have heN : ActualAnnulusDetectorTransfer.originalLateMap C A.embedding =
      (ContinuousMap.inclusion D.late_subset).comp
        (WalledAnnulusProducer.lateMap D A.parameter_product A.circle_late) := by
    apply ContinuousMap.ext
    intro z
    apply Subtype.ext
    change A.map ((z : Fin 3 → ℝ), 1) = A.parameter (z : Fin 3 → ℝ)
    exact A.late_fixed z z.property
  have heL : (ContinuousMap.inclusion h₁).comp
        (ActualAnnulusHomologyTransfer.originalLateTraceMap C A.embedding S) =
      WalledAnnulusProducer.lateMap D A.parameter_product A.circle_late := by
    apply ContinuousMap.ext
    intro z
    apply Subtype.ext
    change A.map ((z : Fin 3 → ℝ), 1) = A.parameter (z : Fin 3 → ℝ)
    exact A.late_fixed z z.property
  have hdet : ∀ z : WalledAnnularCutTopology.Circle, Function.Injective (FundamentalGroup.map
      (ActualAnnulusDetectorTransfer.originalLateMap C A.embedding) z) := by
    intro z
    exact Eq.mpr (congrArg (fun m : C(WalledAnnularCutTopology.Circle, D.carrier.space) =>
      Function.Injective (FundamentalGroup.map m z)) heN) (A.carrier_injective z)
  have hq : fieldLoopHomologyClass (k := ℚ) (A.loop.map
      ((ContinuousMap.inclusion h₁).comp
        (ActualAnnulusHomologyTransfer.originalLateTraceMap C A.embedding S)).continuous) ≠ 0 := by
    exact Eq.mpr (congrArg (fun m : C(WalledAnnularCutTopology.Circle, D.late.space) =>
      fieldLoopHomologyClass (k := ℚ) (A.loop.map m.continuous) ≠ 0) heL)
      A.homology_detector
  exact WalledAnnularCut.exists_actual_successor_with_two_boundary_components
    A.embedding P h₀ h₁ h₀b h₁b hbd hdet A.loop hq

end RauzyN4.WalledAnnularCutFactory
