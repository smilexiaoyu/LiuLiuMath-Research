import DifferentialGeometry.Topology.PiecewiseLinear.GeneralPosition
import DifferentialGeometry.Topology.PiecewiseLinear.OneManifoldComponents
import DifferentialGeometry.Topology.PiecewiseLinear.ManifoldInvariance
import DifferentialGeometry.Topology.PiecewiseLinear.FrontierBoundary
import DifferentialGeometry.Topology.PiecewiseLinear.Mesh
import Mathlib.Topology.MetricSpace.Thickening

/-!
A continuous disk whose entire boundary avoids an actual PL sphere admits a
small PL approximation with a finite, complete circle preimage. The actual
general-position perturbation, the absence of endpoints, and the finite
circle decomposition are proved internally. The whole straight homotopy
stays in the specified open ambient set, and its whole boundary avoids the
sphere. This does not assume or construct an innermost essential circle.
-/

noncomputable section
open Set Metric Topology
open DifferentialGeometry.Topology
open DifferentialGeometry.Topology.PiecewiseLinear
open scoped ContinuousMap

namespace RauzyN4.BingDiskSurfaceGeneralPosition

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2000000

private abbrev E2 := EuclideanSpace ℝ (Fin 2)
private abbrev E3 := EuclideanSpace ℝ (Fin 3)

private theorem circle_of_closed_graph_component
    (G : Geometry.SimplicialComplex ℝ E2) [Finite G.faces]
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

/-- Produce the complete finite circle preimage from a continuous disk, with
uniform pointwise control and a full boundary-avoiding ambient homotopy. -/
theorem exists_small_pl_disk_with_finite_circle_preimage
    (K : Geometry.SimplicialComplex ℝ E2) [Finite K.faces]
    (hK : IsPLBall 2 K.space) {S U : Set E3}
    (hS : IsPLSphere 2 S) (hU : IsOpen U)
    (f : E2 → E3) (hf : ContinuousOn f K.space)
    (hfU : MapsTo f K.space U)
    (hfB : Disjoint (f '' frontier K.space) S)
    {epsilon : ℝ} (hepsilon : 0 < epsilon) :
    ∃ (g : E2 → E3) (n : ℕ) (J : Fin n → Set E2)
      (H : C(unitInterval × ↥K.space, E3)),
      IsPiecewiseAffineOn g K.space ∧ MapsTo g K.space U ∧
      (∀ x ∈ K.space, dist (g x) (f x) < epsilon) ∧
      Disjoint (g '' frontier K.space) S ∧
      (∀ i, IsPLSphere 1 (J i)) ∧
      (Pairwise fun i j => Disjoint (J i) (J j)) ∧
      (∀ i, J i ⊆ interior K.space) ∧
      K.space ∩ g ⁻¹' S = ⋃ i, J i ∧
      (∀ x : K.space, H (0, x) = f x) ∧
      (∀ x : K.space, H (1, x) = g x) ∧
      (∀ z, H z ∈ U) ∧
      (∀ (t : unitInterval) (x : K.space),
        x.val ∈ frontier K.space → H (t, x) ∉ S) ∧
      (∀ z, dist (H z) (f z.2) < epsilon) := by
  classical
  have hcompact : IsCompact K.space := hK.isPolyhedron.isCompact
  have hfront : frontier K.space ⊆ K.space := hcompact.isClosed.frontier_subset
  have hfrontCompact : IsCompact (frontier K.space) :=
    hcompact.of_isClosed_subset isClosed_frontier hfront
  have himage : IsCompact (f '' K.space) := hcompact.image_of_continuousOn hf
  have hboundaryImage : IsCompact (f '' frontier K.space) :=
    hfrontCompact.image_of_continuousOn (hf.mono hfront)
  obtain ⟨etaU, hetaU, hthickU⟩ :=
    himage.exists_thickening_subset_open hU hfU.image_subset
  obtain ⟨etaB, hetaB, hthickB⟩ :=
    hboundaryImage.exists_thickening_subset_open hS.isPolyhedron.isClosed.isOpen_compl
      (fun y hy => Set.disjoint_left.mp hfB hy)
  let eta : ℝ := min epsilon (min etaU etaB)
  have heta : 0 < eta := lt_min hepsilon (lt_min hetaU hetaB)
  have hetaE : eta ≤ epsilon := min_le_left _ _
  have hetaU' : eta ≤ etaU := (min_le_right _ _).trans (min_le_left _ _)
  have hetaB' : eta ≤ etaB := (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨delta, hdelta, hcont⟩ := Metric.uniformContinuousOn_iff.mp
    (hcompact.uniformContinuousOn_of_continuous hf) (eta / 2) (half_pos heta)
  have hKm : IsCombinatorialManifoldWithBoundary 2 K :=
    hK.isCombinatorialManifoldWithBoundary
  obtain ⟨T, hTK, hTfin, -, hTdiam⟩ := exists_isSubdivision_diam_lt K
    (N := 2) (fun s hs => hKm.card_le K hs) hdelta
  letI : Finite T.faces := hTfin.to_subtype
  have hTspace : T.space = K.space := hTK.space_eq
  have hTm : IsCombinatorialManifoldWithBoundary 2 T := hKm.of_isSubdivision hTK
  have happrox : ∀ x ∈ K.space, dist (simplicialMap T f x) (f x) < eta / 2 := by
    intro x hx
    have hxT : x ∈ T.space := hTspace.symm ▸ hx
    obtain ⟨s, hs, hxs⟩ := T.mem_space_iff.mp hxT
    have hball : convexHull ℝ ((s.image f : Finset E3) : Set E3) ⊆
        ball (f x) (eta / 2) := by
      apply convexHull_min ?_ (convex_ball (f x) (eta / 2))
      intro y hy
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hy
      have hvs : v ∈ convexHull ℝ (s : Set E2) := subset_convexHull ℝ _ hv
      apply hcont v (hTspace.subset (T.convexHull_subset_space hs hvs)) x hx
      exact (dist_le_diam_of_mem (s.finite_toSet.isCompact_convexHull ℝ).isBounded
        hvs hxs).trans_lt (hTdiam s hs)
    exact hball (simplicialMap_mem_convexHull_image T f hs hxs)
  obtain ⟨L, hLfin, hLspace⟩ := hS.isPolyhedron.exists_simplicialComplex
  letI : Finite L.faces := hLfin.to_subtype
  have hLsphere : IsPLSphere 2 L.space := hLspace.symm ▸ hS
  have hLm : IsCombinatorialManifold 2 L := hLsphere.isCombinatorialManifold
  let B : Geometry.SimplicialComplex ℝ E2 := ⊥
  have hBT : B.faces ⊆ T.faces := Set.empty_subset _
  obtain ⟨R, phi, G, hRT, hRfin, -, hpl, hpert, -, -, hGfin, hGspace, hGb, hdeg⟩ :=
    exists_small_simplicialMap_preimage_manifold_relative T B L hBT
      hTm hLm (m := 1) (n := 1) (by simp) f
      (by intro s hs; exact (Set.notMem_empty s hs).elim) (half_pos heta)
  letI : Finite R.faces := hRfin.to_subtype
  letI : Finite G.faces := hGfin.to_subtype
  let g : E2 → E3 := simplicialMap R phi
  have hgpl : IsPiecewiseAffineOn g K.space := by
    simpa only [hTspace] using hpl
  have hclose : ∀ x ∈ K.space, dist (g x) (f x) < eta := by
    intro x hx
    have hxT : x ∈ T.space := hTspace.symm ▸ hx
    have hfirst : dist (g x) (simplicialMap T f x) < eta / 2 := hpert x hxT
    have hsecond := happrox x hx
    exact (dist_triangle (g x) (simplicialMap T f x) (f x)).trans_lt (by linarith)
  have hgU : MapsTo g K.space U := by
    intro x hx
    exact hthickU (mem_thickening_iff.mpr
      ⟨f x, ⟨x, hx, rfl⟩, (hclose x hx).trans_le hetaU'⟩)
  have hgB : Disjoint (g '' frontier K.space) S := by
    apply Set.disjoint_left.mpr
    rintro y ⟨x, hx, rfl⟩ hyS
    exact (hthickB (mem_thickening_iff.mpr
      ⟨f x, ⟨x, hx, rfl⟩, (hclose x (hfront hx)).trans_le hetaB'⟩)) hyS
  have hGspace' : G.space = K.space ∩ g ⁻¹' S := by
    simpa only [hTspace, hLspace] using hGspace
  have hRspace : R.space = K.space := hRT.space_eq.trans hTspace
  have hRm : IsCombinatorialManifoldWithBoundary 2 R := hTm.of_isSubdivision hRT
  have hG : IsCombinatorialManifold 1 G := by
    apply (isCombinatorialManifold_one_iff G).mpr
    refine ⟨fun s hs => hGb.card_le G hs, fun x hx => ?_⟩
    rcases hdeg x hx with ⟨hxboundary, _⟩ | ⟨_, htwo⟩
    · exfalso
      have hxG : x ∈ G.space := G.subset_space hx (Finset.mem_singleton_self x)
      have hxS : g x ∈ S := (hGspace'.subset hxG).2
      have hxR : x ∈ frontier R.space :=
        (frontier_space_eq_boundaryComplex_space hRm).symm ▸ hxboundary
      have hxK : x ∈ frontier K.space := by simpa only [hRspace] using hxR
      exact Set.disjoint_left.mp hgB ⟨x, hxK, rfl⟩ hxS
    · exact htwo
  have hGinterior : G.space ⊆ interior K.space := by
    intro x hx
    have hxK : x ∈ K.space := (hGspace'.subset hx).1
    have hxS : g x ∈ S := (hGspace'.subset hx).2
    by_contra hn
    have hxfront : x ∈ frontier K.space := ⟨subset_closure hxK, hn⟩
    exact Set.disjoint_left.mp hgB ⟨x, hxfront, rfl⟩ hxS
  letI : Finite G.vertices := (SimplicialComplex.finite_vertices G).to_subtype
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin
    (SimplicialComplex.edgeGraph G).ConnectedComponent
  let J : Fin n → Set E2 := fun i => (graphComponentComplex G (e.symm i)).space
  have hJ : ∀ i, IsPLSphere 1 (J i) :=
    fun i => circle_of_closed_graph_component G hG (e.symm i)
  have hJdis : Pairwise fun i j => Disjoint (J i) (J j) := by
    intro i j hij
    exact pairwise_disjoint_graphComponentComplex_space G
      (fun heq => hij (e.symm.injective heq))
  have hJinterior : ∀ i, J i ⊆ interior K.space := fun i =>
    (graphComponentComplex_space_subset G (e.symm i)).trans hGinterior
  have hJspace : K.space ∩ g ⁻¹' S = ⋃ i, J i := by
    rw [← hGspace', space_eq_iUnion_graphComponentComplex G]
    exact e.symm.surjective.iUnion_comp
      (fun c => (graphComponentComplex G c).space) |>.symm
  let fK : C(↥K.space, E3) :=
    ⟨fun x => f x, continuousOn_iff_continuous_restrict.mp hf⟩
  let gK : C(↥K.space, E3) :=
    ⟨fun x => g x, continuousOn_iff_continuous_restrict.mp hgpl.continuousOn⟩
  let H : C(unitInterval × ↥K.space, E3) :=
    { toFun := fun z => (1 - (z.1 : ℝ)) • fK z.2 + (z.1 : ℝ) • gK z.2
      continuous_toFun :=
        ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).smul
          (fK.continuous.comp continuous_snd)).add
          ((continuous_subtype_val.comp continuous_fst).smul
            (gK.continuous.comp continuous_snd)) }
  have hHclose : ∀ z, dist (H z) (f z.2) < eta := by
    intro z
    change (1 - (z.1 : ℝ)) • f z.2 + (z.1 : ℝ) • g z.2 ∈ ball (f z.2) eta
    exact (convex_ball (f z.2) eta) (mem_ball_self heta) (hclose z.2 z.2.property)
      (sub_nonneg.mpr z.1.property.2) z.1.property.1 (sub_add_cancel 1 (z.1 : ℝ))
  refine ⟨g, n, J, H, hgpl, hgU, fun x hx => (hclose x hx).trans_le hetaE,
    hgB, hJ, hJdis, hJinterior, hJspace, ?_, ?_, ?_, ?_, ?_⟩
  · intro x
    change (1 - (0 : ℝ)) • f x + (0 : ℝ) • g x = f x
    simp
  · intro x
    change (1 - (1 : ℝ)) • f x + (1 : ℝ) • g x = g x
    simp
  · intro z
    exact hthickU (mem_thickening_iff.mpr
      ⟨f z.2, ⟨z.2, z.2.property, rfl⟩, (hHclose z).trans_le hetaU'⟩)
  · intro t x hx
    exact hthickB (mem_thickening_iff.mpr
      ⟨f x, ⟨x, hx, rfl⟩, (hHclose (t, x)).trans_le hetaB'⟩)
  · intro z
    exact (hHclose z).trans_le hetaE

end RauzyN4.BingDiskSurfaceGeneralPosition
