import RauzyN4.BingActualSphereSimplicialMap
import DifferentialGeometry.Topology.PiecewiseLinear.OneManifoldComponents
import DifferentialGeometry.Topology.PiecewiseLinear.ManifoldInvariance
import DifferentialGeometry.Topology.PiecewiseLinear.GeneralPosition

noncomputable section
open Set Metric Topology Classical
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear
open scoped ContinuousMap

namespace RauzyN4.BingWholeSurfaceLevel
open BingOriginalSphereRetraction BingOriginalFineSideFaces BingR148PullbackFaces
open BingActualSphereSimplicialMap

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2400000

variable {δ : ℝ} {s : Stage δ} {A : AdjacentFaces} {g : C(s.P.space, S2)}

/-- The input is the vertex map of the actual approximation, so avoidance on target vertices
automatically avoids every vertex of the source surface. -/
theorem regular_of_target (D : Approximation s A g) (ℓ : SourceSpace →ₗ[ℝ] ℝ) (r : ℝ)
    (h : ∀ w ∈ A.R.vertices, ℓ w ≠ r) : ∀ v ∈ D.R.vertices, ℓ (D.φ v) ≠ r := by
  intro v hv
  exact h _ (D.vertexMap ⟨v,hv⟩).property

/-- Take the graph of the piecewise affine height using precisely the simplices of the given
approximation. The level is the transverse intersection with a single horizontal hyperplane.
Projection brings its entire one-manifold triangulation back into the physical source space. -/
theorem exists_seam_complex (D : Approximation s A g) (ℓ : SourceSpace →ₗ[ℝ] ℝ) (r : ℝ)
    (hr : ∀ v ∈ D.R.vertices, ℓ (D.φ v) ≠ r) :
    ∃ (K : Geometry.SimplicialComplex ℝ E) (hf : K.faces.Finite),
      letI := hf.to_subtype
      IsCombinatorialManifold 1 K ∧
      K.space = s.P.space ∩ {x | ℓ (simplicialMap D.R D.φ x) = r} := by
  let : Finite D.R.faces := D.finiteFaces.to_subtype
  let h (x : E) := ℓ (simplicialMap D.R D.φ x)
  let Γ (x : E) : E × ℝ := (x, h x)
  have ha (u : Finset E) (hu : u ∈ D.R.faces) :
      ∃ B : E →ᵃ[ℝ] E × ℝ, EqOn Γ B (convexHull ℝ (u : Set E)) := by
    obtain ⟨B, hB⟩ := exists_affineMap_eqOn_simplicialMap D.R D.φ hu
    exact ⟨(AffineMap.id ℝ E).prod (ℓ.toAffineMap.comp B), fun x hx =>
      Prod.ext rfl (congrArg ℓ (hB hx))⟩
  have hΓ : InjOn Γ D.R.space := fun _ _ _ _ he => congrArg Prod.fst he
  obtain ⟨L, hLfin, hLspace, hLfaces, hPL⟩ :=
    exists_simplicialComplex_image_of_affineOn_faces D.R ha hΓ
  let : Finite L.faces := hLfin.to_subtype
  have hRs : IsPLSphere 2 D.R.space := D.subdivision.space_eq.symm ▸ s.pl_sphere
  have hLman : IsCombinatorialManifold 2 L :=
    (IsPLSphere.isCombinatorialManifold (n := 1) hRs).of_isPLHomeomorphOn hPL
  let snd := LinearMap.snd ℝ E ℝ
  have hreg (v : E × ℝ) (hv : {v} ∈ L.faces) : snd v ≠ r := by
    obtain ⟨u, hu, he⟩ := (hLfaces {v}).mp hv
    have hvm : v ∈ u.image Γ := he ▸ Finset.mem_singleton_self v
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hvm
    have hwR : w ∈ D.R.vertices :=
      D.R.down_closed hu (Finset.singleton_subset_iff.mpr hw) (Finset.singleton_nonempty _)
    change ℓ (simplicialMap D.R D.φ w) ≠ r
    rw [simplicialMap_vertex D.R D.φ hwR]
    exact hr _ hwR
  have hsnd : snd ≠ 0 := by
    intro he
    have h₁ := DFunLike.congr_fun he ((0 : E), (1 : ℝ))
    have hbad : (1 : ℝ) = 0 := h₁
    exact one_ne_zero hbad
  obtain ⟨M, hMf, hMsp, hMman⟩ :=
    exists_isCombinatorialManifold_fiber L hLman (n := 2)
      (by simp [Module.finrank_prod, BingOriginalSphereRetraction.E]) snd hsnd hreg
  let : Finite M.faces := hMf.to_subtype
  let π := (LinearMap.fst ℝ E ℝ).toAffineMap
  have hs (z : E × ℝ) (hz : z ∈ M.space) : z.2 = r := (hMsp.subset hz).2
  have hπ : InjOn π M.space := fun z hz w hw he => Prod.ext he ((hs z hz).trans (hs w hw).symm)
  obtain ⟨K, hKf, hKsp, _, hKpl⟩ := exists_simplicialComplex_image_of_affineOn_faces M
    (fun _ _ => ⟨π, fun _ _ => rfl⟩) hπ
  let : Finite K.faces := hKf.to_subtype
  refine ⟨K, hKf, hMman.of_isPLHomeomorphOn hKpl, ?_⟩
  rw [hKsp, hMsp, hLspace, ← D.subdivision.space_eq]
  ext x
  constructor
  · rintro ⟨z, ⟨⟨w, hw, rfl⟩, hr'⟩, rfl⟩
    exact ⟨hw, hr'⟩
  · rintro ⟨hx, hr'⟩
    exact ⟨Γ x, ⟨⟨x,hx,rfl⟩, hr'⟩, rfl⟩

private theorem closed_graph_circles (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces]
    (hK : IsCombinatorialManifold 1 K) :
    ∃ C : Set (Set E), C.Finite ∧ C.PairwiseDisjoint id ∧
      (∀ S ∈ C, IsPLSphere 1 S) ∧ K.space = ⋃₀ C := by
  let : Finite K.vertices := (SimplicialComplex.finite_vertices K).to_subtype
  let F (c : (SimplicialComplex.edgeGraph K).ConnectedComponent) :=
    (graphComponentComplex K c).space
  refine ⟨range F, Set.finite_range _, ?_, ?_, ?_⟩
  · rintro S ⟨c,rfl⟩ T ⟨d,rfl⟩ hne
    exact pairwise_disjoint_graphComponentComplex_space K (fun h => hne (congrArg F h))
  · rintro S ⟨c, rfl⟩
    let : Finite (graphComponentComplex K c).faces := (graphComponentComplex_faces_finite K c).to_subtype
    apply isPLSphere_one_of_edgeGraph_connected (graphComponentComplex K c) _
      (edgeGraph_graphComponentComplex_connected K c)
    apply (isCombinatorialManifold_one_iff _).mpr
    refine ⟨fun u hu => hK.card_le K hu.1, ?_⟩
    intro x hx
    let v : (graphComponentComplex K c).vertices := ⟨x,hx⟩
    let w := (graphComponentVertexEquiv K c).symm v
    have hvw : graphComponentVertex K c w = v := (graphComponentVertexEquiv K c).apply_symm_apply v
    have htransfer := graphComponentEdgeGraph_neighborSet_ncard K c w
    rw [hvw, SimplicialComplex.ncard_neighborSet_edgeGraph,
      SimplicialComplex.ncard_neighborSet_edgeGraph] at htransfer
    exact Set.ncard_eq_two.mp (htransfer.trans (Set.ncard_eq_two.mpr
      (((isCombinatorialManifold_one_iff K).mp hK).2 w.1 w.1.property)))
  · simpa only [sUnion_range] using space_eq_iUnion_graphComponentComplex K

/-- Every connected component of the full level of the original simplicial map is a closed
polygonal circle. The empty level is allowed. -/
theorem exists_seam_family (D : Approximation s A g) (ℓ : SourceSpace →ₗ[ℝ] ℝ) (r : ℝ)
    (hr : ∀ v ∈ D.R.vertices, ℓ (D.φ v) ≠ r) :
    ∃ C : Set (Set E), C.Finite ∧ C.PairwiseDisjoint id ∧ (∀ S ∈ C, IsPLSphere 1 S) ∧
      s.P.space ∩ {x | ℓ (simplicialMap D.R D.φ x) = r} = ⋃₀ C := by
  obtain ⟨K, hf, hm, he⟩ := exists_seam_complex D ℓ r hr
  let : Finite K.faces := hf.to_subtype
  exact he ▸ closed_graph_circles K hm

theorem exists_seam_family_of_regular_values (D : Approximation s A g) (ℓ : SourceSpace →ₗ[ℝ] ℝ) (r : ℝ)
    (hr : ∀ v ∈ D.R.vertices, ℓ (simplicialMap D.R D.φ v) ≠ r) :
    ∃ C : Set (Set E), C.Finite ∧ C.PairwiseDisjoint id ∧ (∀ S ∈ C, IsPLSphere 1 S) ∧
      s.P.space ∩ {x | ℓ (simplicialMap D.R D.φ x) = r} = ⋃₀ C := by
  apply exists_seam_family D ℓ r
  intro v hv
  simpa only [simplicialMap_vertex D.R D.φ hv] using hr v hv

/-- Every component off the extracted curves has one consistent strict sign. -/
theorem component_sign (D : Approximation s A g) (ℓ : SourceSpace →ₗ[ℝ] ℝ) (r : ℝ)
    {B : Set s.P.space} (hc : IsPreconnected B)
    (hreg : ∀ x ∈ B, ℓ (D.Q x).val ≠ r) :
    B ⊆ {x | ℓ (D.Q x).val < r} ∨ B ⊆ {x | r < ℓ (D.Q x).val} := by
  have hh := ℓ.continuous_of_finiteDimensional.comp (continuous_subtype_val.comp D.Q.continuous)
  have hdis : Disjoint {x : s.P.space | ℓ (D.Q x).val < r} {x : s.P.space | r < ℓ (D.Q x).val} := by
    refine Set.disjoint_left.mpr ?_
    intro x hx hy
    change ℓ (D.Q x).val < r at hx
    change r < ℓ (D.Q x).val at hy
    exact (not_lt_of_gt hx) hy
  exact hc.subset_or_subset (isOpen_lt hh continuous_const) (isOpen_lt continuous_const hh) hdis
    (fun x hx => (hreg x hx).lt_or_gt)

end RauzyN4.BingWholeSurfaceLevel
