import RauzyN4.PinnedLoopCompatible
import RauzyN4.PlanarAnnulusSource

/-!
An actual finite cut core for a proper embedded annulus.  A sufficiently
small derived neighborhood and its literal complementary subcomplex
are constructed inside the original manifold.  Both are finite PL
three-manifolds, their union is the original carrier, and the old
boundary cut and the new boundary are recorded exactly.

This module does not yet identify the new seam as two annuli.  It
supplies the finite carriers, the actual core retraction, the controlled
support, and the precise gluing interface needed for that next step.

The elementary mesh and complementary-neighborhood arguments are
adapted from DifferentialGeometry contributors (Apache 2.0), using only
the paid primitive imports exposed by PinnedLoopCompatible.
-/

noncomputable section
open Set Topology Classical
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear

namespace RauzyN4.RelativeAnnulusCutCore

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4500000

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]

private theorem boundaryComplex_eq_canonical
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (d : DecidableEq F) (n : ℕ) (K : Geometry.SimplicialComplex ℝ F) :
    @boundaryComplex F _ _ d n K = @boundaryComplex F _ _ (Classical.decEq F) n K := by
  exact congrArg (fun d' : DecidableEq F => @boundaryComplex F _ _ d' n K)
    (Subsingleton.elim d (Classical.decEq F))

private theorem face_meets_core_of_mem_derived_neighborhood
    {K A : Geometry.SimplicialComplex ℝ E} {x : E}
    (hx : x ∈ (derivedNeighborhood K A).space) :
    ∃ s ∈ K.faces, (convexHull ℝ (s : Set E) ∩ A.space).Nonempty ∧
      x ∈ convexHull ℝ (s : Set E) := by
  obtain ⟨u, hu, hxu⟩ := (derivedNeighborhood K A).mem_space_iff.mp hx
  obtain ⟨d, hd, hne, hA, rfl⟩ := (mem_derivedNeighborhood_faces_iff K A).mp hu
  obtain ⟨e, he, htop⟩ := hd.exists_top hne
  obtain ⟨t, ht, hte⟩ := hA e he
  obtain ⟨s, hs, hes⟩ :=
    (barycentricSubdivision_isSubdivision K).exists_face_subset (hd.mem_faces he)
  refine ⟨s, hs, ⟨t.centroid ℝ id,
    hes (subset_convexHull ℝ (e : Set E) (Finset.mem_coe.mpr hte)),
    A.convexHull_subset_space ht (t.centroid_mem_convexHull (A.nonempty_of_mem_faces ht))⟩, ?_⟩
  exact hes (convexHull_image_subset (barycentricSubdivision K)
    (centroid_mem_openSimplex_of_mem_faces _) hd htop hxu)

private theorem derived_neighborhood_subset_cthickening
    {K A : Geometry.SimplicialComplex ℝ E} {ε : ℝ}
    (hdiam : ∀ s ∈ K.faces, Metric.diam (convexHull ℝ (s : Set E)) < ε) :
    (derivedNeighborhood K A).space ⊆ Metric.cthickening ε A.space := by
  intro x hx
  obtain ⟨s, hs, ⟨y, hys, hyA⟩, hxs⟩ :=
    face_meets_core_of_mem_derived_neighborhood hx
  exact Metric.mem_cthickening_of_dist_le x y ε A.space hyA
    ((Metric.dist_le_diam_of_mem (s.finite_toSet.isCompact_convexHull ℝ).isBounded
      hxs hys).trans (hdiam s hs).le)

private theorem exists_small_compatible_subdivision
    (N : Geometry.SimplicialComplex ℝ E) [Finite N.faces]
    {P : Set E} (hP : IsPolyhedron P) (hPN : P ⊆ N.space)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ T : Geometry.SimplicialComplex ℝ E,
      T.faces.Finite ∧ IsSubdivision T N ∧ (restrict T P).space = P ∧
        ∀ s ∈ T.faces, Metric.diam (convexHull ℝ (s : Set E)) < ε := by
  obtain ⟨K, hKN, hKfin, hKP⟩ := exists_isSubdivision_restrict_space N hP hPN
  letI : Finite K.faces := hKfin.to_subtype
  obtain ⟨b, hb⟩ := ((Set.toFinite K.faces).image (fun s : Finset E => s.card)).bddAbove
  have hcard : ∀ s ∈ K.faces, s.card ≤ b + 1 :=
    fun s hs => (hb (mem_image_of_mem _ hs)).trans (Nat.le_succ b)
  obtain ⟨T, hTK, hTfin, _, hdiam⟩ := exists_isSubdivision_diam_lt K hcard hε
  have hTP : (restrict T P).space = P := by
    have h := (hTK.restrict (restrict K P) (restrict_faces_subset K P)).space_eq
    rwa [hKP] at h
  exact ⟨T, hTfin, hTK.trans hKN, hTP, hdiam⟩

/-- The complement is a genuine finite PL three-manifold.  Its
boundary trace is proved to be a PL two-manifold before applying the
actual complementary-subcomplex theorem. -/
private theorem derived_complement_manifold
    (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces]
    (hK : IsCombinatorialManifoldWithBoundary 3 K)
    (A : Geometry.SimplicialComplex ℝ E) :
    IsCombinatorialManifoldWithBoundary 3
        (subcomplexGeneratedBy (secondDerived K) (derivedNeighborhood K A).facesᶜ) ∧
      (subcomplexGeneratedBy (secondDerived K) (derivedNeighborhood K A).facesᶜ).space =
        closure (K.space \ (derivedNeighborhood K A).space) := by
  let M := secondDerived K
  let W := derivedNeighborhood K A
  let Bd := boundaryComplex 3 K
  let Q := derivedNeighborhood Bd A
  let D := restrict W (boundaryComplex 3 M).space
  letI : Finite W.faces := (derivedNeighborhood_faces_finite K A).to_subtype
  letI : Finite Bd.faces := (boundaryComplex_faces_finite 3 K).to_subtype
  letI : Finite Q.faces := (derivedNeighborhood_faces_finite Bd A).to_subtype
  letI : Finite D.faces := (restrict_faces_finite W (boundaryComplex 3 M).space).to_subtype
  have hM : IsCombinatorialManifoldWithBoundary 3 M :=
    hK.of_isSubdivision (secondDerived_isSubdivision K)
  have hW : IsCombinatorialManifoldWithBoundary 3 W := hK.derivedNeighborhood A
  have hWM : W.faces ⊆ M.faces := derivedNeighborhood_faces_subset K A
  have hBd : IsCombinatorialManifoldWithBoundary 2 Bd :=
    (isCombinatorialManifold_boundaryComplex (n := 2) K hK).isCombinatorialManifoldWithBoundary
  have hQ : IsCombinatorialManifoldWithBoundary 2 Q := hBd.derivedNeighborhood A
  have hDspace : D.space = Q.space := by
    change (restrict W (boundaryComplex 3 M).space).space = Q.space
    rw [restrict_space_eq_inter_of_faces_subset M W (boundaryComplex 3 M)
      hWM (boundaryComplex_faces_subset 3 M),
      boundaryComplex_space_of_isSubdivision K M hK (secondDerived_isSubdivision K)]
    exact derivedNeighborhood_space_inter_subcomplex K Bd A (boundaryComplex_faces_subset 3 K)
  have hid : IsPLHomeomorphOn (id : E → E) Q.space D.space := by
    rw [hDspace]
    exact (isPolyhedron_space Q).isPLHomeomorphOn_id
  have hD : IsCombinatorialManifoldWithBoundary 2 D := hQ.of_isPLHomeomorphOn hid
  refine ⟨hM.complement M W hW hWM hD, ?_⟩
  rw [← closure_space_sdiff_space_eq_subcomplexGeneratedBy M M W Subset.rfl hWM,
    (secondDerived_isSubdivision K).space_eq]

/-- Output data, with every carrier constructed in the original
ambient space.  The seam used for re-gluing is literally
`neighborhood.space ∩ remainder.space`. -/
structure Data (N : Geometry.SimplicialComplex ℝ E) (P U : Set E) where
  refined : Geometry.SimplicialComplex ℝ E
  core : Geometry.SimplicialComplex ℝ E
  neighborhood : Geometry.SimplicialComplex ℝ E
  remainder : Geometry.SimplicialComplex ℝ E
  boundaryTrace : Geometry.SimplicialComplex ℝ E
  finite_refined : refined.faces.Finite
  finite_core : core.faces.Finite
  finite_neighborhood : neighborhood.faces.Finite
  finite_remainder : remainder.faces.Finite
  finite_boundaryTrace : boundaryTrace.faces.Finite
  subdivision : IsSubdivision refined N
  core_space : core.space = P
  core_faces : core.faces ⊆ refined.faces
  neighborhood_eq : neighborhood = derivedNeighborhood refined core
  remainder_eq : remainder =
    subcomplexGeneratedBy (secondDerived refined) neighborhood.facesᶜ
  boundaryTrace_eq : boundaryTrace = derivedNeighborhood (boundaryComplex 3 refined) core
  neighborhood_manifold : IsCombinatorialManifoldWithBoundary 3 neighborhood
  remainder_manifold : IsCombinatorialManifoldWithBoundary 3 remainder
  boundaryTrace_manifold : IsCombinatorialManifoldWithBoundary 2 boundaryTrace
  neighborhood_region : neighborhood.space ⊆ N.space ∩ U
  neighborhood_nhds : ∀ x ∈ P, neighborhood.space ∈ 𝓝[N.space] x
  core_subset : P ⊆ neighborhood.space
  remainder_space : remainder.space = closure (N.space \ neighborhood.space)
  remainder_subset : remainder.space ⊆ N.space
  remainder_disjoint_core : Disjoint remainder.space P
  union_eq : neighborhood.space ∪ remainder.space = N.space
  boundary_trace : neighborhood.space ∩ (boundaryComplex 3 N).space = boundaryTrace.space
  old_boundary_cut : remainder.space ∩ (boundaryComplex 3 N).space =
    closure ((boundaryComplex 3 N).space \ boundaryTrace.space)
  remainder_boundary : (boundaryComplex 3 remainder).space =
    closure ((boundaryComplex 3 N).space \ neighborhood.space) ∪
      closure ((boundaryComplex 3 neighborhood).space \ (boundaryComplex 3 N).space)
  retract : Nonempty (DifferentialGeometry.Topology.Homotopy.StrongDeformationRetract
    (((↑) : neighborhood.space → E) ⁻¹' P))

/-- A neighborhood may be chosen in any prescribed open region around
the actual core.  Thus an already disjoint finite family can be avoided
by choosing the complement of its closed union as this region. -/
theorem exists_cut_core
    (N : Geometry.SimplicialComplex ℝ E) [Finite N.faces]
    (hN : IsCombinatorialManifoldWithBoundary 3 N)
    {P U : Set E} (hP : IsPolyhedron P) (hPN : P ⊆ N.space)
    (hU : IsOpen U) (hPU : P ⊆ U) :
    Nonempty (Data N P U) := by
  obtain ⟨ε, hε, hεU⟩ := hP.isCompact.exists_cthickening_subset_open hU hPU
  obtain ⟨T, hTfin, hTN, hTP, hdiam⟩ :=
    exists_small_compatible_subdivision N hP hPN hε
  letI : Finite T.faces := hTfin.to_subtype
  let A := restrict T P
  let W := derivedNeighborhood T A
  let R := subcomplexGeneratedBy (secondDerived T) W.facesᶜ
  let Bd := boundaryComplex 3 T
  let Q := derivedNeighborhood Bd A
  letI : Finite A.faces := (restrict_faces_finite T P).to_subtype
  letI : Finite W.faces := (derivedNeighborhood_faces_finite T A).to_subtype
  letI : Finite R.faces := (subcomplexGeneratedBy_faces_finite (secondDerived T) W.facesᶜ).to_subtype
  letI : Finite Bd.faces := (boundaryComplex_faces_finite 3 T).to_subtype
  letI : Finite Q.faces := (derivedNeighborhood_faces_finite Bd A).to_subtype
  have hAT : A.faces ⊆ T.faces := restrict_faces_subset T P
  have hAspace : A.space = P := hTP
  have hT : IsCombinatorialManifoldWithBoundary 3 T := hN.of_isSubdivision hTN
  have hW : IsCombinatorialManifoldWithBoundary 3 W := hT.derivedNeighborhood A
  obtain ⟨hR, hRsp⟩ := derived_complement_manifold T hT A
  change IsCombinatorialManifoldWithBoundary 3 R at hR
  change R.space = closure (T.space \ W.space) at hRsp
  rw [hTN.space_eq] at hRsp
  have hBdManifold : IsCombinatorialManifoldWithBoundary 2 Bd :=
    (isCombinatorialManifold_boundaryComplex (n := 2) T hT).isCombinatorialManifoldWithBoundary
  have hQ : IsCombinatorialManifoldWithBoundary 2 Q := hBdManifold.derivedNeighborhood A
  have hWN : W.space ⊆ N.space :=
    (derivedNeighborhood_space_subset T A).trans hTN.space_eq.subset
  have hWU : W.space ⊆ U := by
    have hs : W.space ⊆ Metric.cthickening ε A.space :=
      derived_neighborhood_subset_cthickening hdiam
    rw [hAspace] at hs
    exact hs.trans hεU
  have hWnhds : ∀ x ∈ P, W.space ∈ 𝓝[N.space] x := by
    intro x hx
    rw [← hTN.space_eq]
    exact derivedNeighborhood_mem_nhdsWithin hAT (hAspace.symm ▸ hx)
  have hPW : P ⊆ W.space :=
    fun x hx => mem_of_mem_nhdsWithin (hPN hx) (hWnhds x hx)
  have hRN : R.space ⊆ N.space := by
    rw [hRsp]
    exact closure_minimal Set.sdiff_subset (isPolyhedron_space N).isClosed
  have hRP : Disjoint R.space P := by
    apply Set.disjoint_left.mpr
    intro x hxR hxP
    rw [hRsp] at hxR
    obtain ⟨O, hO, hxO, hOW⟩ := mem_nhdsWithin.mp (hWnhds x hxP)
    obtain ⟨y, hyO, hy⟩ := mem_closure_iff.mp hxR O hO hxO
    exact hy.2 (hOW ⟨hyO, hy.1⟩)
  have hcover : W.space ∪ R.space = N.space := by
    apply Subset.antisymm (union_subset hWN hRN)
    intro x hx
    by_cases hxW : x ∈ W.space
    · exact Or.inl hxW
    · right
      rw [hRsp]
      exact subset_closure ⟨hx, hxW⟩
  have hBd : Bd.space = (boundaryComplex 3 N).space :=
    boundaryComplex_space_of_isSubdivision N T hN hTN
  have htrace : W.space ∩ (boundaryComplex 3 N).space = Q.space := by
    rw [← hBd]
    exact derivedNeighborhood_space_inter_subcomplex T Bd A (boundaryComplex_faces_subset 3 T)
  have hOld : R.space ∩ (boundaryComplex 3 N).space =
      closure ((boundaryComplex 3 N).space \ Q.space) := by
    rw [hRsp, inter_comm]
    have ht := space_inter_closure_sdiff_derivedNeighborhood_eq T A Bd
      (boundaryComplex_faces_subset 3 T)
    change Bd.space ∩ closure (T.space \ W.space) = closure (Bd.space \ Q.space) at ht
    rw [hTN.space_eq, hBd] at ht
    exact ht
  have hboundary := boundaryComplex_space_of_closure_sdiff N W R hN hW hWN hR hRsp
  have hRetract : Nonempty (DifferentialGeometry.Topology.Homotopy.StrongDeformationRetract
      (((↑) : W.space → E) ⁻¹' P)) := by
    have heq : (((↑) : W.space → E) ⁻¹' P) = derivedNeighborhoodSubcomplex T A := by
      ext x
      change (x : E) ∈ P ↔ (x : E) ∈ A.space
      rw [hAspace]
    rw [heq]
    exact ⟨derivedNeighborhoodStrongDeformationRetract hAT⟩
  exact ⟨{
    refined := T
    core := A
    neighborhood := W
    remainder := R
    boundaryTrace := Q
    finite_refined := hTfin
    finite_core := Set.toFinite A.faces
    finite_neighborhood := Set.toFinite W.faces
    finite_remainder := Set.toFinite R.faces
    finite_boundaryTrace := Set.toFinite Q.faces
    subdivision := hTN
    core_space := hAspace
    core_faces := hAT
    neighborhood_eq := rfl
    remainder_eq := rfl
    boundaryTrace_eq := rfl
    neighborhood_manifold := hW
    remainder_manifold := hR
    boundaryTrace_manifold := hQ
    neighborhood_region := fun x hx => ⟨hWN hx, hWU hx⟩
    neighborhood_nhds := hWnhds
    core_subset := hPW
    remainder_space := hRsp
    remainder_subset := hRN
    remainder_disjoint_core := hRP
    union_eq := hcover
    boundary_trace := htrace
    old_boundary_cut := hOld
    remainder_boundary := hboundary
    retract := hRetract }⟩

/-- The actual seam is the sole compatibility requirement for gluing
already produced PL maps of the two real pieces. -/
theorem Data.glue_maps
    {N : Geometry.SimplicialComplex ℝ E} {P U : Set E} (C : Data N P U)
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {Y Z : Set F} {f g : E → F}
    (hf : IsPLHomeomorphOn f C.neighborhood.space Y)
    (hg : IsPLHomeomorphOn g C.remainder.space Z)
    (hag : EqOn f g (C.neighborhood.space ∩ C.remainder.space))
    (hseam : SurjOn f (C.neighborhood.space ∩ C.remainder.space) (Y ∩ Z)) :
    ∃ H : E → F, IsPLHomeomorphOn H N.space (Y ∪ Z) ∧
      EqOn H f C.neighborhood.space ∧ EqOn H g C.remainder.space := by
  letI : Finite C.neighborhood.faces := C.finite_neighborhood.to_subtype
  letI : Finite C.remainder.faces := C.finite_remainder.to_subtype
  obtain ⟨H, hH, hHf, hHg⟩ := exists_isPLHomeomorphOn_union
    (isPolyhedron_space C.neighborhood) (isPolyhedron_space C.remainder) hf hg hag hseam
  rw [C.union_eq] at hH
  exact ⟨H, hH, hHf, hHg⟩

private abbrev Circle : Set (Fin 3 → ℝ) := stdSimplexBoundary 2
private abbrev Cylinder : Set ((Fin 3 → ℝ) × ℝ) := Circle ×ˢ Icc (0 : ℝ) 1
private abbrev Ends : Set ((Fin 3 → ℝ) × ℝ) := Circle ×ˢ ({0, 1} : Set ℝ)

/-- Consumer of the actual proper embedded annulus produced by the
preceding geometric construction.  Its exact image and exact two ends
become the finite core and its intrinsic boundary. -/
theorem exists_of_actual_proper_annulus
    (N : Geometry.SimplicialComplex ℝ E) [Finite N.faces]
    (hN : IsCombinatorialManifoldWithBoundary 3 N)
    (k : (Fin 3 → ℝ) × ℝ → E)
    (hk : IsPLHomeomorphOn k Cylinder (k '' Cylinder))
    (hkN : MapsTo k Cylinder N.space)
    (hproper : ∀ p ∈ Cylinder, k p ∈ (boundaryComplex 3 N).space ↔ p.2 = 0 ∨ p.2 = 1)
    {U : Set E} (hU : IsOpen U) (hkU : k '' Cylinder ⊆ U) :
    ∃ C : Data N (k '' Cylinder) U,
      IsCombinatorialManifoldWithBoundary 2 C.core ∧
      (boundaryComplex 2 C.core).space = k '' Ends ∧
      C.core.space ∩ (boundaryComplex 3 N).space = (boundaryComplex 2 C.core).space := by
  have hCircle : IsPLSphere 1 Circle := by
    change IsPLSphere 1 (stdSimplexBoundary 2)
    rw [← simplexBoundary_stdVertices_space 1]
    exact isPLSphere_simplexBoundary_std 1
  have hCylinder : IsPolyhedron Cylinder :=
    hCircle.isPolyhedron.prod isHPolytope_Icc.isPolyhedron
  have hP : IsPolyhedron (k '' Cylinder) :=
    hCylinder.image_of_isPiecewiseAffineOn hk.isPiecewiseAffineOn hk.bijOn.injOn
  have hPN : k '' Cylinder ⊆ N.space := by
    rintro x ⟨p, hp, rfl⟩
    exact hkN hp
  obtain ⟨C⟩ := exists_cut_core N hN hP hPN hU hkU
  letI : Finite C.core.faces := C.finite_core.to_subtype
  have hkC : IsPLHomeomorphOn k Cylinder C.core.space := C.core_space.symm ▸ hk
  obtain ⟨hC, hCbd⟩ :=
    PlanarAnnulusSource.finite_manifold_and_boundary_of_standard_annulus C.core hkC
  have hCbd' : (boundaryComplex 2 C.core).space = k '' Ends := by
    simpa only [boundaryComplex_eq_canonical] using hCbd
  refine ⟨C, hC, hCbd', ?_⟩
  rw [C.core_space, hCbd']
  apply Subset.antisymm
  · rintro x ⟨⟨p, hp, rfl⟩, hpb⟩
    exact ⟨p, ⟨hp.1, (hproper p hp).mp hpb⟩, rfl⟩
  · rintro x ⟨p, hp, rfl⟩
    have hpC : p ∈ Cylinder := by
      rcases hp.2 with h0 | h1
      · exact ⟨hp.1, h0.symm ▸ ⟨le_rfl, zero_le_one⟩⟩
      · exact ⟨hp.1, h1.symm ▸ ⟨zero_le_one, le_rfl⟩⟩
    exact ⟨⟨p, hpC, rfl⟩, (hproper p hpC).mpr hp.2⟩

end RauzyN4.RelativeAnnulusCutCore
