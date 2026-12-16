import RauzyN4.ActualBoundarySurgery

/-!
# Actual affected and unchanged boundary components

The entire wall of the same compression record lies in the selected original
boundary component.  All other original boundary components are retained,
and the new frontier is their disjoint union with the actual capped surface.
Essentiality is used only in the separating surface branch, to pay positivity
of both capped descendants.  Neither descendant is discarded.
-/

noncomputable section
open Set Topology Classical
open scoped ContinuousMap
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear

namespace RauzyN4.ActualBoundarySurgery

set_option autoImplicit false
set_option Elab.async false

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E]
variable {N : Geometry.SimplicialComplex ℝ E} [Finite N.faces]
    {D U : Set E} {r : (Fin 3 → ℝ) → E}

def affectedSurface (d : CompressionData (N := N) (D := D) (U := U) (r := r))
    (c : ConnectedComponents (boundaryComplex 3 N).space) : Set E :=
  closure ((connectedComponentComplex (boundaryComplex 3 N) c).space \ d.wall) ∪
    cap d (-1) ∪ cap d 1

theorem wall_subset_selected_boundary_component
    (hN : IsCombinatorialManifoldWithBoundary 3 N) (hdim : Module.finrank ℝ E = 3)
    (d : CompressionData (N := N) (D := D) (U := U) (r := r))
    (c : ConnectedComponents (boundaryComplex 3 N).space)
    (hboundary : r '' stdSimplexBoundary 2 ⊆
      (connectedComponentComplex (boundaryComplex 3 N) c).space) :
    d.wall ⊆ (connectedComponentComplex (boundaryComplex 3 N) c).space := by
  obtain ⟨hJ, ρ, hρ, hzero, himage⟩ := exists_centered_boundary_collar d
  obtain ⟨A, hAfin, hA, hAc, hAspace, hAbd⟩ :=
    hρ.exists_annulus_complex hJ (by norm_num : (-1 : ℝ) < 1)
  have hWc : IsConnected d.wall := hAspace ▸ hAc
  have hWF : d.wall ⊆ (boundaryComplex 3 N).space := by
    rw [← frontier_space_eq_boundaryComplex_space_of_finrank hdim N hN]
    exact fun _ hx => (d.boundary_trace.symm.subset hx).2
  obtain ⟨x, hx⟩ := hJ.isConnected.nonempty
  have hxW : x ∈ d.wall := by
    rw [← hzero x hx]
    exact hρ.bijOn.mapsTo ⟨hx, by norm_num⟩
  rw [connectedComponentComplex_space_eq_connectedComponentIn
    (boundaryComplex 3 N) c (hboundary hx)]
  exact hWc.isPreconnected.subset_connectedComponentIn hxW hWF

/-- Exact carrier decomposition: the complement of the selected old component
is retained verbatim, and is disjoint from the actual capped replacement. -/
theorem actual_frontier_eq_unchanged_union_affected
    (hN : IsCombinatorialManifoldWithBoundary 3 N) (hdim : Module.finrank ℝ E = 3)
    (d : CompressionData (N := N) (D := D) (U := U) (r := r))
    (c : ConnectedComponents (boundaryComplex 3 N).space)
    (hboundary : r '' stdSimplexBoundary 2 ⊆
      (connectedComponentComplex (boundaryComplex 3 N) c).space) :
    frontier d.cut.space =
      (frontier N.space \ (connectedComponentComplex (boundaryComplex 3 N) c).space) ∪
        affectedSurface d c ∧
    Disjoint (frontier N.space \ (connectedComponentComplex (boundaryComplex 3 N) c).space)
      (affectedSurface d c) := by
  let F := boundaryComplex 3 N
  let S := connectedComponentComplex F c
  letI : Finite F.faces := (boundaryComplex_faces_finite 3 N).to_subtype
  letI : Finite S.faces := (connectedComponentComplex_faces_finite F c).to_subtype
  have hFspace : frontier N.space = F.space :=
    frontier_space_eq_boundaryComplex_space_of_finrank hdim N hN
  have hSF : S.space ⊆ frontier N.space := by
    rw [hFspace]
    exact fun _ hx => (iUnion_connectedComponentComplex_space F).subset (mem_iUnion.mpr ⟨c, hx⟩)
  have hWS : d.wall ⊆ S.space := wall_subset_selected_boundary_component hN hdim d c hboundary
  have hrest : IsClosed (frontier N.space \ S.space) := by
    rw [hFspace]
    exact ExteriorCompressionGeometry.isClosed_sdiff_connectedComponentComplex F c
  have hdiff : frontier N.space \ d.wall =
      (frontier N.space \ S.space) ∪ (S.space \ d.wall) := by
    ext x
    constructor
    · rintro ⟨hxF, hxW⟩
      by_cases hxS : x ∈ S.space
      · exact Or.inr ⟨hxS, hxW⟩
      · exact Or.inl ⟨hxF, hxS⟩
    · rintro (⟨hxF, hxS⟩ | ⟨hxS, hxW⟩)
      · exact ⟨hxF, fun hxW => hxS (hWS hxW)⟩
      · exact ⟨hSF hxS, hxW⟩
  have hclosure : closure (frontier N.space \ d.wall) =
      (frontier N.space \ S.space) ∪ closure (S.space \ d.wall) := by
    rw [hdiff, closure_union, hrest.closure_eq]
  have hcaps : d.prism '' (stdSimplex ℝ (Fin 3) ×ˢ ({-1, 1} : Set ℝ)) =
      cap d (-1) ∪ cap d 1 := by
    simp only [cap, ← image_union, ← prod_union, singleton_union]
  constructor
  · change frontier d.cut.space = (frontier N.space \ S.space) ∪
      (closure (S.space \ d.wall) ∪ cap d (-1) ∪ cap d 1)
    rw [d.frontier_eq, hclosure, hcaps]
    simp only [union_assoc]
  · apply disjoint_left.mpr
    rintro x ⟨hxF, hxS⟩ ((hxR | hx₀) | hx₁)
    · exact hxS (closure_minimal sdiff_subset (isPolyhedron_space S).isClosed hxR)
    · exact hxS (hWS (d.boundary_trace.subset ⟨cap_subset_ball d (-1) (by norm_num) hx₀, hxF⟩))
    · exact hxS (hWS (d.boundary_trace.subset ⟨cap_subset_ball d 1 (by norm_num) hx₁, hxF⟩))

/-- The untouched term is exactly the union of ALL other original boundary
components, not an unspecified residual subset. -/
theorem unchanged_boundary_eq_all_other_components
    (hN : IsCombinatorialManifoldWithBoundary 3 N) (hdim : Module.finrank ℝ E = 3)
    (c : ConnectedComponents (boundaryComplex 3 N).space) :
    frontier N.space \ (connectedComponentComplex (boundaryComplex 3 N) c).space =
      ⋃ j : {j : ConnectedComponents (boundaryComplex 3 N).space // j ≠ c},
        (connectedComponentComplex (boundaryComplex 3 N) j.val).space := by
  rw [frontier_space_eq_boundaryComplex_space_of_finrank hdim N hN]
  ext x
  constructor
  · rintro ⟨hxF, hxc⟩
    obtain ⟨j, hxj⟩ := mem_iUnion.mp
      ((iUnion_connectedComponentComplex_space (boundaryComplex 3 N)).symm.subset hxF)
    exact mem_iUnion.mpr ⟨⟨j, fun h => hxc (h ▸ hxj)⟩, hxj⟩
  · intro hx
    obtain ⟨j, hxj⟩ := mem_iUnion.mp hx
    exact ⟨(iUnion_connectedComponentComplex_space (boundaryComplex 3 N)).subset
      (mem_iUnion.mpr ⟨j.val, hxj⟩),
      disjoint_left.mp (pairwise_disjoint_connectedComponentComplex_space
        (boundaryComplex 3 N) j.property) hxj⟩

structure ConnectedActualCapping
    (d : CompressionData (N := N) (D := D) (U := U) (r := r))
    (c : ConnectedComponents (boundaryComplex 3 N).space) where
  surface : Geometry.SimplicialComplex ℝ E
  finite_faces : surface.faces.Finite
  manifold : IsCombinatorialManifold 2 surface
  connected : IsConnected surface.space
  orientable :
    letI : Finite surface.faces := finite_faces.to_subtype
    IsOrientable 2 surface
  space_eq : surface.space = affectedSurface d c
  betti_eq : DifferentialGeometry.Homology.bettiOne surface.space + 2 =
    DifferentialGeometry.Homology.bettiOne (connectedComponentComplex (boundaryComplex 3 N) c).space
  square_lt : DifferentialGeometry.Homology.bettiOne surface.space * DifferentialGeometry.Homology.bettiOne surface.space <
    DifferentialGeometry.Homology.bettiOne (connectedComponentComplex (boundaryComplex 3 N) c).space *
      DifferentialGeometry.Homology.bettiOne (connectedComponentComplex (boundaryComplex 3 N) c).space

structure SeparatingActualCapping
    (d : CompressionData (N := N) (D := D) (U := U) (r := r))
    (c : ConnectedComponents (boundaryComplex 3 N).space) where
  left : Geometry.SimplicialComplex ℝ E
  right : Geometry.SimplicialComplex ℝ E
  left_finite : left.faces.Finite
  right_finite : right.faces.Finite
  left_manifold : IsCombinatorialManifold 2 left
  right_manifold : IsCombinatorialManifold 2 right
  left_connected : IsConnected left.space
  right_connected : IsConnected right.space
  left_orientable :
    letI : Finite left.faces := left_finite.to_subtype
    IsOrientable 2 left
  right_orientable :
    letI : Finite right.faces := right_finite.to_subtype
    IsOrientable 2 right
  left_nonsphere : ¬ IsPLSphere 2 left.space
  right_nonsphere : ¬ IsPLSphere 2 right.space
  disjoint : Disjoint left.space right.space
  space_eq : left.space ∪ right.space = affectedSurface d c
  betti_sum : DifferentialGeometry.Homology.bettiOne left.space + DifferentialGeometry.Homology.bettiOne right.space =
    DifferentialGeometry.Homology.bettiOne (connectedComponentComplex (boundaryComplex 3 N) c).space
  left_positive : 0 < DifferentialGeometry.Homology.bettiOne left.space
  right_positive : 0 < DifferentialGeometry.Homology.bettiOne right.space
  square_sum_lt :
    DifferentialGeometry.Homology.bettiOne left.space * DifferentialGeometry.Homology.bettiOne left.space +
      DifferentialGeometry.Homology.bettiOne right.space * DifferentialGeometry.Homology.bettiOne right.space <
    DifferentialGeometry.Homology.bettiOne (connectedComponentComplex (boundaryComplex 3 N) c).space *
      DifferentialGeometry.Homology.bettiOne (connectedComponentComplex (boundaryComplex 3 N) c).space

/-- From the actual essential boundary circle of this very `d`, obtain all
actual capped components and strict squared Betti decrease.  The separating
branch produces BOTH positive, nonspherical descendants. -/
theorem exists_actual_essential_capping_cases
    (hN : IsCombinatorialManifoldWithBoundary 3 N) (hdim : Module.finrank ℝ E = 3)
    (d : CompressionData (N := N) (D := D) (U := U) (r := r))
    (c : ConnectedComponents (boundaryComplex 3 N).space)
    (hboundary : r '' stdSimplexBoundary 2 ⊆
      (connectedComponentComplex (boundaryComplex 3 N) c).space)
    (hnon : ¬ (⟨Set.inclusion hboundary, continuous_inclusion hboundary⟩ :
      C(r '' stdSimplexBoundary 2,
        (connectedComponentComplex (boundaryComplex 3 N) c).space)).Nullhomotopic) :
    Nonempty (ConnectedActualCapping d c) ∨ Nonempty (SeparatingActualCapping d c) := by
  let F := boundaryComplex 3 N
  let S := connectedComponentComplex F c
  let J := r '' stdSimplexBoundary 2
  letI : Finite F.faces := (boundaryComplex_faces_finite 3 N).to_subtype
  letI : Finite S.faces := (connectedComponentComplex_faces_finite F c).to_subtype
  have hS : IsCombinatorialManifold 2 S :=
    (isCombinatorialManifold_boundaryComplex N hN).connectedComponentComplex c
  have hSc : IsConnected S.space := isConnected_connectedComponentComplex_space F c
  have hWS : d.wall ⊆ S.space := wall_subset_selected_boundary_component hN hdim d c hboundary
  have hSF : S.space ⊆ frontier N.space := by
    rw [frontier_space_eq_boundaryComplex_space_of_finrank hdim N hN]
    exact fun _ hx => (iUnion_connectedComponentComplex_space F).subset (mem_iUnion.mpr ⟨c, hx⟩)
  obtain ⟨hJ, ρ, hρ, hzero, himage⟩ := exists_centered_boundary_collar d
  obtain ⟨A, R, hAfin, hRfin, hA, hR, hAspace, hRspace, hAbd, hRbd, hAR, hAS⟩ :=
    hS.exists_annulus_complement S hJ (by norm_num : (-1 : ℝ) < 1) hρ hWS
  letI : Finite R.faces := hRfin.to_subtype
  have htrace : d.wall ∩ R.space = ρ '' (J ×ˢ ({-1, 1} : Set ℝ)) := by rwa [hAspace] at hAR
  have hcover : d.wall ∪ R.space = S.space := by rwa [hAspace] at hAS
  have hends : J ×ˢ ({-1, 1} : Set ℝ) ⊆ J ×ˢ Icc (-1 : ℝ) 1 := by
    rintro ⟨x, t⟩ ⟨hx, ht⟩
    refine ⟨hx, ?_⟩
    rcases ht with ht | ht <;> rw [ht] <;> norm_num
  have hJavoid : J ⊆ R.spaceᶜ := by
    intro x hx hxR
    have hxW : x ∈ d.wall := by
      rw [← hzero x hx]
      exact hρ.bijOn.mapsTo ⟨hx, by norm_num⟩
    obtain ⟨y, hy, hyx⟩ := htrace.subset ⟨hxW, hxR⟩
    have heq := hρ.bijOn.injOn (hends hy) ⟨hx, by norm_num⟩
      (hyx.trans (hzero x hx).symm)
    have ht : y.2 = 0 := congrArg Prod.snd heq
    have hbad : (0 : ℝ) ∈ ({-1, 1} : Set ℝ) := ht ▸ hy.2
    norm_num at hbad
  have hWnhds : d.wall ∈ 𝓝ˢ[S.space] J := by
    refine mem_nhdsSetWithin.mpr ⟨R.spaceᶜ, (isPolyhedron_space R).isClosed.isOpen_compl,
      hJavoid, ?_⟩
    exact fun x hx => (hcover.symm.subset hx.2).resolve_right hx.1
  have hbd (t : ℝ) : capMap d t '' stdSimplexBoundary 2 = ρ '' (J ×ˢ {t}) := by
    rw [himage]
    exact (rim_eq_image d t).symm
  have hRmeet (t : ℝ) (ht : t ∈ ({-1, 1} : Set ℝ)) :
      R.space ∩ cap d t = capMap d t '' stdSimplexBoundary 2 := by
    have htI : t ∈ Icc (-1 : ℝ) 1 := by
      rcases ht with ht | ht <;> rw [ht] <;> norm_num
    apply Subset.antisymm
    · rintro x ⟨hxR, hxD⟩
      have hxW : x ∈ d.wall := d.boundary_trace.subset
        ⟨cap_subset_ball d t htI hxD, hSF (hcover.subset (Or.inr hxR))⟩
      exact (rim_eq_image d t).subset ((wall_inter_cap d t htI).subset ⟨hxW, hxD⟩)
    · intro x hx
      have hxR : x ∈ R.space := by
        apply boundaryComplex_space_subset 2 R
        rw [hRbd]
        rw [hbd] at hx
        have hsub : J ×ˢ {t} ⊆ J ×ˢ ({-1, 1} : Set ℝ) :=
          fun z hz => ⟨hz.1, hz.2.symm ▸ ht⟩
        exact image_mono hsub hx
      exact ⟨hxR, ((wall_inter_cap d t htI).symm.subset ((rim_eq_image d t).symm.subset hx)).2⟩
  have hm₀ := hRmeet (-1) (by simp)
  have hm₁ := hRmeet 1 (by simp)
  have hr₀ := cap_homeomorph d (-1) (by norm_num)
  have hr₁ := cap_homeomorph d 1 (by norm_num)
  have hdis := InteriorCompressionGeometry.simplexPrism_caps_disjoint d.prism_homeomorph
  by_cases hcircle : IsPreconnected (S.space \ J)
  · have hRc := DifferentialGeometry.Topology.isConnected_complement_of_bicollar hJ.isConnected
      hJ.isPolyhedron.isCompact (isPolyhedron_space R).isClosed
      (by rwa [union_comm]) (by rwa [inter_comm])
      hρ.isPiecewiseAffineOn.continuousOn hρ.bijOn hzero hcircle
    obtain ⟨P, hPfin, hP, hPc, hPo, hPχ, hPβ, hPlt, hPspace⟩ :=
      hS.exists_capped_annulus_complement S R hSc hdim hR hRc hJ
        (by norm_num : (-1 : ℝ) < 1) hρ hcover htrace hRbd
        hr₀ hr₁ hdis hm₀ hm₁ (hbd (-1)) (hbd 1)
    refine Or.inl ⟨{
      surface := P
      finite_faces := hPfin
      manifold := hP
      connected := hPc
      orientable := hPo
      space_eq := ?_
      betti_eq := hPβ
      square_lt := ?_ }⟩
    · simpa only [affectedSurface, hRspace] using hPspace
    · rw [← hPβ]
      nlinarith
  · obtain ⟨P, Q, hPfin, hQfin, hP, hQ, hPc, hQc, hPo, hQo,
        hPs, hQs, hPQ, hχ, hsum, hPlt, hQlt, hPQspace⟩ :=
      hS.exists_capped_pair_of_separating_essential_annulus S R hSc hdim hR
        hJ hboundary hρ hzero hWnhds hcover htrace hRbd hcircle hnon
        hr₀ hr₁ hdis hm₀ hm₁ (hbd (-1)) (hbd 1)
    have hPpos : 0 < DifferentialGeometry.Homology.bettiOne P.space := by omega
    have hQpos : 0 < DifferentialGeometry.Homology.bettiOne Q.space := by omega
    refine Or.inr ⟨{
      left := P
      right := Q
      left_finite := hPfin
      right_finite := hQfin
      left_manifold := hP
      right_manifold := hQ
      left_connected := hPc
      right_connected := hQc
      left_orientable := hPo
      right_orientable := hQo
      left_nonsphere := hPs
      right_nonsphere := hQs
      disjoint := hPQ
      space_eq := ?_
      betti_sum := hsum
      left_positive := hPpos
      right_positive := hQpos
      square_sum_lt := ?_ }⟩
    · simpa only [affectedSurface, hRspace] using hPQspace
    · rw [← hsum]
      have hprod := Nat.mul_pos hPpos hQpos
      nlinarith

end RauzyN4.ActualBoundarySurgery
