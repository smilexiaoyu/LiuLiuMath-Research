import RauzyN4.RelativeAnnulusCutBoundary
import RauzyN4.AnnulusEssentialLevels

/-!
The actual old-boundary trace of the cut-core neighborhood splits
into two disjoint finite PL annuli.  Their distinguished interior
levels are exactly the two original annulus ends.

The subcomplexes and annulus coordinates are constructed internally.
No bicollar or decomposition of the trace is supplied as an input.
The elementary restricted-core proof is adapted from
Section34BigonNeighborhoodTrace (DifferentialGeometry contributors),
using only the pinned primitive declarations.
-/

noncomputable section
open Set Topology Classical
open scoped ContinuousMap
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear

namespace RauzyN4.RelativeAnnulusBoundaryTrace

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4500000

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]

private abbrev Circle : Set (Fin 3 → ℝ) := stdSimplexBoundary 2
private abbrev Cylinder : Set ((Fin 3 → ℝ) × ℝ) := Circle ×ˢ Icc (0 : ℝ) 1

private theorem circle_isPLSphere : IsPLSphere 1 Circle := by
  change IsPLSphere 1 (stdSimplexBoundary 2)
  rw [← simplexBoundary_stdVertices_space 1]
  exact isPLSphere_simplexBoundary_std 1

private theorem boundaryComplex_eq_canonical
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (d : DecidableEq F) (n : ℕ) (K : Geometry.SimplicialComplex ℝ F) :
    @boundaryComplex F _ _ d n K = @boundaryComplex F _ _ (Classical.decEq F) n K := by
  exact congrArg (fun d' : DecidableEq F => @boundaryComplex F _ _ d' n K)
    (Subsingleton.elim d (Classical.decEq F))

private theorem restrict_derived_core
    (K S A : Geometry.SimplicialComplex ℝ E)
    (hS : S.faces ⊆ K.faces) (hA : A.faces ⊆ K.faces) :
    derivedNeighborhood S A = derivedNeighborhood S (restrict A S.space) := by
  ext u
  constructor
  · rintro ⟨d, hd, hne, hmeet, rfl⟩
    refine ⟨d, hd, hne, ?_, rfl⟩
    intro e he
    obtain ⟨s, hs, hse⟩ := hmeet e he
    have hcS : s.centroid ℝ id ∈ S.space :=
      (barycentricSubdivision_isSubdivision S).space_eq.subset
        ((barycentricSubdivision S).convexHull_subset_space (hd.mem_faces he)
          (subset_convexHull ℝ _ hse))
    have hsS : s ∈ S.faces :=
      mem_faces_of_mem_openSimplex_of_mem_space hS (hA hs)
        (centroid_mem_openSimplex (A.nonempty_of_mem_faces hs)) hcS
    exact ⟨s, ⟨hs, S.convexHull_subset_space hsS⟩, hse⟩
  · rintro ⟨d, hd, hne, hmeet, rfl⟩
    refine ⟨d, hd, hne, ?_, rfl⟩
    intro e he
    obtain ⟨s, hs, hse⟩ := hmeet e he
    exact ⟨s, hs.1, hse⟩

private theorem preconnected_subset_one_closed_piece
    {A S T : Set E} (hA : IsPreconnected A)
    (hS : IsClosed S) (hT : IsClosed T) (hST : Disjoint S T)
    (hsub : A ⊆ S ∪ T) : A ⊆ S ∨ A ⊆ T := by
  by_cases hAS : A ⊆ S
  · exact Or.inl hAS
  right
  intro x hx
  by_contra hxT
  have hxS := (hsub hx).resolve_right hxT
  obtain ⟨y, hy, hyS⟩ := not_subset.mp hAS
  have hyT := (hsub hy).resolve_left hyS
  obtain ⟨z, _, hzS, hzT⟩ := isPreconnected_closed_iff.mp hA S T hS hT hsub
    ⟨x, hx, hxS⟩ ⟨y, hy, hyT⟩
  exact disjoint_left.mp hST hzS hzT

private theorem split_complex_over_closed_disjoint_union
    (L : Geometry.SimplicialComplex ℝ E) {S T : Set E}
    (hS : IsClosed S) (hT : IsClosed T) (hST : Disjoint S T)
    (hspace : L.space = S ∪ T) :
    (restrict L S).space = S ∧ (restrict L T).space = T ∧
      L.faces = (restrict L S).faces ∪ (restrict L T).faces := by
  have hface (s : Finset E) (hs : s ∈ L.faces) :
      convexHull ℝ (s : Set E) ⊆ S ∨ convexHull ℝ (s : Set E) ⊆ T :=
    preconnected_subset_one_closed_piece (convex_convexHull ℝ _).isPreconnected hS hT hST
      (fun _ hx => hspace.subset (L.convexHull_subset_space hs hx))
  constructor
  · apply Subset.antisymm (restrict_space_subset L S)
    intro x hx
    obtain ⟨s, hs, hxs⟩ := L.mem_space_iff.mp (hspace.symm.subset (Or.inl hx))
    rcases hface s hs with hss | hst
    · exact (restrict L S).convexHull_subset_space ⟨hs, hss⟩ hxs
    · exact False.elim (disjoint_left.mp hST hx (hst hxs))
  constructor
  · apply Subset.antisymm (restrict_space_subset L T)
    intro x hx
    obtain ⟨s, hs, hxs⟩ := L.mem_space_iff.mp (hspace.symm.subset (Or.inr hx))
    rcases hface s hs with hss | hst
    · exact False.elim (disjoint_left.mp hST (hss hxs) hx)
    · exact (restrict L T).convexHull_subset_space ⟨hs, hst⟩ hxs
  · apply Subset.antisymm
    · intro s hs
      exact (hface s hs).imp (fun h => ⟨hs, h⟩) (fun h => ⟨hs, h⟩)
    · intro s hs
      exact hs.elim (fun h => h.1) (fun h => h.1)

private theorem neighborhood_union
    (K L L₀ L₁ : Geometry.SimplicialComplex ℝ E)
    (hL : L.faces ⊆ K.faces) (h₀ : L₀.faces ⊆ K.faces) (h₁ : L₁.faces ⊆ K.faces)
    (hfaces : L.faces = L₀.faces ∪ L₁.faces) :
    (derivedNeighborhood K L).space =
      (derivedNeighborhood K L₀).space ∪ (derivedNeighborhood K L₁).space := by
  rw [← iUnion_derivedNeighborhoodCell_space K L hL,
    ← iUnion_derivedNeighborhoodCell_space K L₀ h₀,
    ← iUnion_derivedNeighborhoodCell_space K L₁ h₁]
  ext x
  constructor
  · intro hx
    obtain ⟨s, hs, hxs⟩ := mem_iUnion₂.mp hx
    rcases hfaces.subset hs with hs₀ | hs₁
    · exact Or.inl (mem_iUnion₂.mpr ⟨s, hs₀, hxs⟩)
    · exact Or.inr (mem_iUnion₂.mpr ⟨s, hs₁, hxs⟩)
  · rintro (hx | hx)
    · obtain ⟨s, hs, hxs⟩ := mem_iUnion₂.mp hx
      exact mem_iUnion₂.mpr ⟨s, hfaces.symm.subset (Or.inl hs), hxs⟩
    · obtain ⟨s, hs, hxs⟩ := mem_iUnion₂.mp hx
      exact mem_iUnion₂.mpr ⟨s, hfaces.symm.subset (Or.inr hs), hxs⟩

private theorem neighborhood_disjoint
    (K L₀ L₁ : Geometry.SimplicialComplex ℝ E)
    (h₀ : L₀.faces ⊆ K.faces) (h₁ : L₁.faces ⊆ K.faces)
    (hdis : Disjoint L₀.space L₁.space) :
    Disjoint (derivedNeighborhood K L₀).space (derivedNeighborhood K L₁).space := by
  apply disjoint_left.mpr
  intro x hx₀ hx₁
  rw [← iUnion_derivedNeighborhoodCell_space K L₀ h₀] at hx₀
  rw [← iUnion_derivedNeighborhoodCell_space K L₁ h₁] at hx₁
  obtain ⟨s, hs, hxs⟩ := mem_iUnion₂.mp hx₀
  obtain ⟨t, ht, hxt⟩ := mem_iUnion₂.mp hx₁
  rcases subset_or_subset_of_nonempty_derivedNeighborhoodCell_inter K
      (h₀ hs) (h₁ ht) ⟨x, hxs, hxt⟩ with hst | hts
  · obtain ⟨v, hv⟩ := L₀.nonempty_of_mem_faces hs
    exact disjoint_left.mp hdis
      (L₀.convexHull_subset_space hs (subset_convexHull ℝ _ hv))
      (L₁.convexHull_subset_space ht (subset_convexHull ℝ _ (hst hv)))
  · obtain ⟨v, hv⟩ := L₁.nonempty_of_mem_faces ht
    exact disjoint_left.mp hdis
      (L₀.convexHull_subset_space hs (subset_convexHull ℝ _ (hts hv)))
      (L₁.convexHull_subset_space ht (subset_convexHull ℝ _ hv))

private theorem level_subset {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    Circle ×ˢ {t} ⊆ Cylinder := by
  rintro ⟨z, u⟩ ⟨hz, rfl⟩
  exact ⟨hz, ht⟩

private theorem level_isPLSphere
    {f : (Fin 3 → ℝ) × ℝ → E} {P : Set E}
    (hf : IsPLHomeomorphOn f Cylinder P) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    IsPLSphere 1 (f '' (Circle ×ˢ {t})) := by
  have hpl : IsPLHomeomorphOn (fun z => f (z, t)) Circle (f '' (Circle ×ˢ {t})) :=
    (circle_isPLSphere.isPolyhedron.isPLHomeomorphOn_prod_const t).trans
      (hf.restrict (isPolyhedron_prod_singleton circle_isPLSphere.isPolyhedron t)
        (level_subset ht))
  exact circle_isPLSphere.of_isPLHomeomorphOn hpl

private theorem core_disjoint_neighborhood_boundary
    (B L : Geometry.SimplicialComplex ℝ E) [Finite B.faces]
    (hB : IsCombinatorialManifold 2 B) (hLB : L.faces ⊆ B.faces) :
    Disjoint L.space (boundaryComplex 2 (derivedNeighborhood B L)).space := by
  let Q := derivedNeighborhood B L
  letI : Finite Q.faces := (derivedNeighborhood_faces_finite B L).to_subtype
  have hQ : IsCombinatorialManifoldWithBoundary 2 Q :=
    hB.isCombinatorialManifoldWithBoundary.derivedNeighborhood L
  apply disjoint_left.mpr
  intro x hx hxB
  have hxQ := subcomplex_space_subset_derivedNeighborhood hLB hx
  have h := (mem_boundaryComplex_space_iff_of_space_mem_nhdsWithin B Q
    hB.isCombinatorialManifoldWithBoundary hQ (derivedNeighborhood_space_subset B L)
    hxQ (derivedNeighborhood_mem_nhdsWithin hLB hx)).mp hxB
  obtain ⟨s, hs, _⟩ := (boundaryComplex 2 B).mem_space_iff.mp h
  rw [hB.boundaryComplex_faces_eq_empty B] at hs
  exact hs

private theorem coordinates_with_actual_core_level
    {N : Geometry.SimplicialComplex ℝ E} {U : Set E}
    {f : (Fin 3 → ℝ) × ℝ → E}
    (C : RelativeAnnulusCutCore.Data N (f '' Cylinder) U)
    (hf : IsPLHomeomorphOn f Cylinder (f '' Cylinder))
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    (Q : Geometry.SimplicialComplex ℝ E) [Finite Q.faces]
    (hQW : Q.space ⊆ C.neighborhood.space)
    (hcore : f '' (Circle ×ˢ {t}) ⊆ Q.space)
    (hdis : Disjoint (f '' (Circle ×ˢ {t})) (boundaryComplex 2 Q).space)
    {ψ : (Fin 3 → ℝ) × ℝ → E} (hψ : IsPLHomeomorphOn ψ Cylinder Q.space) :
    ∃ (φ : (Fin 3 → ℝ) × ℝ → E) (s : ℝ),
      IsPLHomeomorphOn φ Cylinder Q.space ∧ s ∈ Ioo (0 : ℝ) 1 ∧
        φ '' (Circle ×ˢ {s}) = f '' (Circle ×ˢ {t}) := by
  let Γ := f '' (Circle ×ˢ {t})
  have hΓ : IsPLSphere 1 Γ := level_isPLSphere hf ht
  obtain ⟨_, hbd⟩ := PlanarAnnulusSource.finite_manifold_and_boundary_of_standard_annulus Q hψ
  have hbd' : (boundaryComplex 2 Q).space =
      ψ '' (Circle ×ˢ ({0, 1} : Set ℝ)) := by
    simpa only [boundaryComplex_eq_canonical] using hbd
  have hin : Γ ⊆ Q.space \ (ψ '' (Circle ×ˢ {0}) ∪ ψ '' (Circle ×ˢ {1})) := by
    intro x hx
    refine ⟨hcore hx, ?_⟩
    intro he
    apply disjoint_left.mp hdis hx
    rw [hbd', ← singleton_union, prod_union, image_union]
    exact he
  have hess : ¬ ∃ (D : Set E) (r : (Fin 3 → ℝ) → E),
      IsPLHomeomorphOn r (stdSimplex ℝ (Fin 3)) D ∧ D ⊆ Q.space ∧
        r '' stdSimplexBoundary 2 = Γ := by
    rintro ⟨D, r, hr, hDQ, hrb⟩
    apply RelativeAnnulusCutBoundary.not_isPLBall_containing_level C hf ht
      (⟨r, hr⟩ : IsPLBall 2 D) (hDW := hDQ.trans hQW)
    intro x hx
    obtain ⟨z, hz, rfl⟩ := hrb.symm.subset hx
    exact hr.bijOn.mapsTo hz.1
  obtain ⟨φ, s, hφ, _, _, hlevels⟩ := AnnulusEssentialLevels.exists_essential_levels hψ
    (C := {Γ}) (finite_singleton Γ)
    (by intro c hc; rw [mem_singleton_iff] at hc; exact hc.symm ▸ hΓ)
    (by intro c hc; rw [mem_singleton_iff] at hc; exact hc.symm ▸ hin)
    (by intro c hc; rw [mem_singleton_iff] at hc; exact hc.symm ▸ hess)
    (subsingleton_singleton.pairwise _)
  obtain ⟨hs, hlevel⟩ := hlevels Γ (mem_singleton Γ)
  exact ⟨φ, s Γ, hφ, hs, hlevel⟩

/-- The two actual old-boundary trace components are constructed from
the two original ends.  Each is a finite PL annulus, and the specified
original end is an actual interior level of its produced coordinates. -/
theorem exists_two_actual_annular_traces
    (N : Geometry.SimplicialComplex ℝ E) [Finite N.faces]
    (hN : IsCombinatorialManifoldWithBoundary 3 N) (hNor : IsOrientable 3 N)
    {U : Set E} {f : (Fin 3 → ℝ) × ℝ → E}
    (C : RelativeAnnulusCutCore.Data N (f '' Cylinder) U)
    (hf : IsPLHomeomorphOn f Cylinder (f '' Cylinder))
    (hproper : ∀ p ∈ Cylinder,
      f p ∈ (boundaryComplex 3 N).space ↔ p.2 = 0 ∨ p.2 = 1) :
    ∃ Q₀ Q₁ : Geometry.SimplicialComplex ℝ E,
      Q₀.faces.Finite ∧ Q₁.faces.Finite ∧
      IsCombinatorialManifoldWithBoundary 2 Q₀ ∧
      IsCombinatorialManifoldWithBoundary 2 Q₁ ∧
      Disjoint Q₀.space Q₁.space ∧
      C.boundaryTrace.space = Q₀.space ∪ Q₁.space ∧
      Q₀.space ⊆ (boundaryComplex 3 C.neighborhood).space ∩ (boundaryComplex 3 N).space ∧
      Q₁.space ⊆ (boundaryComplex 3 C.neighborhood).space ∩ (boundaryComplex 3 N).space ∧
      ∃ (φ₀ φ₁ : (Fin 3 → ℝ) × ℝ → E) (s₀ s₁ : ℝ),
        IsPLHomeomorphOn φ₀ Cylinder Q₀.space ∧
        IsPLHomeomorphOn φ₁ Cylinder Q₁.space ∧
        s₀ ∈ Ioo (0 : ℝ) 1 ∧ s₁ ∈ Ioo (0 : ℝ) 1 ∧
        φ₀ '' (Circle ×ˢ {s₀}) = f '' (Circle ×ˢ {(0 : ℝ)}) ∧
        φ₁ '' (Circle ×ˢ {s₁}) = f '' (Circle ×ˢ {(1 : ℝ)}) := by
  letI : Finite C.refined.faces := C.finite_refined.to_subtype
  letI : Finite C.core.faces := C.finite_core.to_subtype
  letI : Finite C.neighborhood.faces := C.finite_neighborhood.to_subtype
  let B := boundaryComplex 3 C.refined
  let L := restrict C.core B.space
  let Γ₀ := f '' (Circle ×ˢ {(0 : ℝ)})
  let Γ₁ := f '' (Circle ×ˢ {(1 : ℝ)})
  let L₀ := restrict L Γ₀
  let L₁ := restrict L Γ₁
  let Q₀ := derivedNeighborhood B L₀
  let Q₁ := derivedNeighborhood B L₁
  letI : Finite B.faces := (boundaryComplex_faces_finite 3 C.refined).to_subtype
  letI : Finite L.faces := (restrict_faces_finite C.core B.space).to_subtype
  letI : Finite L₀.faces := (restrict_faces_finite L Γ₀).to_subtype
  letI : Finite L₁.faces := (restrict_faces_finite L Γ₁).to_subtype
  letI : Finite Q₀.faces := (derivedNeighborhood_faces_finite B L₀).to_subtype
  letI : Finite Q₁.faces := (derivedNeighborhood_faces_finite B L₁).to_subtype
  have hT := hN.of_isSubdivision C.subdivision
  have hB : IsCombinatorialManifold 2 B := isCombinatorialManifold_boundaryComplex C.refined hT
  have hBo : IsOrientable 2 B :=
    IsOrientable.boundary C.refined hT (hNor.subdivision hN C.subdivision)
  have hBN : B.space = (boundaryComplex 3 N).space :=
    boundaryComplex_space_of_isSubdivision N C.refined hN C.subdivision
  have hΓ₀ : IsPLSphere 1 Γ₀ := level_isPLSphere hf ⟨le_rfl, zero_le_one⟩
  have hΓ₁ : IsPLSphere 1 Γ₁ := level_isPLSphere hf ⟨zero_le_one, le_rfl⟩
  have hΓdis : Disjoint Γ₀ Γ₁ := by
    apply disjoint_left.mpr
    rintro x ⟨p, hp, rfl⟩ ⟨q, hq, hqp⟩
    have hpq := hf.bijOn.injOn (level_subset ⟨le_rfl, zero_le_one⟩ hp)
      (level_subset ⟨zero_le_one, le_rfl⟩ hq) hqp.symm
    exact zero_ne_one (hp.2.symm.trans ((congrArg Prod.snd hpq).trans hq.2))
  have hLB : L.faces ⊆ B.faces := by
    intro s hs
    exact ((mem_restrict_faces_iff_of_faces_subset C.refined C.core B C.core_faces
      (boundaryComplex_faces_subset 3 C.refined)).mp hs).2
  have hLspace : L.space = Γ₀ ∪ Γ₁ := by
    change (restrict C.core B.space).space = Γ₀ ∪ Γ₁
    rw [restrict_space_eq_inter_of_faces_subset C.refined C.core B C.core_faces
      (boundaryComplex_faces_subset 3 C.refined), C.core_space, hBN]
    apply Subset.antisymm
    · rintro x ⟨⟨p, hp, rfl⟩, hpb⟩
      rcases (hproper p hp).mp hpb with h0 | h1
      · exact Or.inl ⟨p, ⟨hp.1, h0⟩, rfl⟩
      · exact Or.inr ⟨p, ⟨hp.1, h1⟩, rfl⟩
    · rintro x (⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩)
      · have hpC := level_subset ⟨le_rfl, zero_le_one⟩ hp
        exact ⟨mem_image_of_mem f hpC, (hproper p hpC).mpr (Or.inl hp.2)⟩
      · have hpC := level_subset ⟨zero_le_one, le_rfl⟩ hp
        exact ⟨mem_image_of_mem f hpC, (hproper p hpC).mpr (Or.inr hp.2)⟩
  obtain ⟨hL₀space, hL₁space, hfaces⟩ := split_complex_over_closed_disjoint_union L
    hΓ₀.isPolyhedron.isClosed hΓ₁.isPolyhedron.isClosed hΓdis hLspace
  have hL₀B : L₀.faces ⊆ B.faces := (restrict_faces_subset L Γ₀).trans hLB
  have hL₁B : L₁.faces ⊆ B.faces := (restrict_faces_subset L Γ₁).trans hLB
  have hL₀ : IsPLSphere 1 L₀.space := hL₀space.symm ▸ hΓ₀
  have hL₁ : IsPLSphere 1 L₁.space := hL₁space.symm ▸ hΓ₁
  have hQ₀ : IsCombinatorialManifoldWithBoundary 2 Q₀ :=
    hB.isCombinatorialManifoldWithBoundary.derivedNeighborhood L₀
  have hQ₁ : IsCombinatorialManifoldWithBoundary 2 Q₁ :=
    hB.isCombinatorialManifoldWithBoundary.derivedNeighborhood L₁
  have hQdis : Disjoint Q₀.space Q₁.space := neighborhood_disjoint B L₀ L₁ hL₀B hL₁B
    (by rw [hL₀space, hL₁space]; exact hΓdis)
  have hQunion : C.boundaryTrace.space = Q₀.space ∪ Q₁.space := by
    rw [C.boundaryTrace_eq,
      restrict_derived_core C.refined B C.core (boundaryComplex_faces_subset 3 C.refined)
        C.core_faces]
    exact neighborhood_union B L L₀ L₁ hLB hL₀B hL₁B hfaces
  have hQ₀trace : Q₀.space ⊆ C.boundaryTrace.space :=
    fun _ hx => hQunion.symm.subset (Or.inl hx)
  have hQ₁trace : Q₁.space ⊆ C.boundaryTrace.space :=
    fun _ hx => hQunion.symm.subset (Or.inr hx)
  have htraceW : C.boundaryTrace.space ⊆ C.neighborhood.space :=
    fun _ hx => (C.boundary_trace.symm.subset hx).1
  have htraceN : C.boundaryTrace.space ⊆ (boundaryComplex 3 N).space :=
    fun _ hx => (C.boundary_trace.symm.subset hx).2
  have hWN : C.neighborhood.space ⊆ N.space := fun _ hx => (C.neighborhood_region hx).1
  have htraceB : C.boundaryTrace.space ⊆ (boundaryComplex 3 C.neighborhood).space :=
    fun _ hx => inter_boundaryComplex_space_subset_of_subset N C.neighborhood hN
      C.neighborhood_manifold hWN ⟨htraceW hx, htraceN hx⟩
  have hcore₀ : Γ₀ ⊆ Q₀.space := by
    rw [← hL₀space]
    exact subcomplex_space_subset_derivedNeighborhood hL₀B
  have hcore₁ : Γ₁ ⊆ Q₁.space := by
    rw [← hL₁space]
    exact subcomplex_space_subset_derivedNeighborhood hL₁B
  have hcore₀dis : Disjoint Γ₀ (boundaryComplex 2 Q₀).space := by
    rw [← hL₀space]
    exact core_disjoint_neighborhood_boundary B L₀ hB hL₀B
  have hcore₁dis : Disjoint Γ₁ (boundaryComplex 2 Q₁).space := by
    rw [← hL₁space]
    exact core_disjoint_neighborhood_boundary B L₁ hB hL₁B
  obtain ⟨ψ₀, hψ₀⟩ := exists_isPLHomeomorphOn_annulus_derivedNeighborhood_circle B L₀
    hB.isCombinatorialManifoldWithBoundary hL₀B hL₀.isCombinatorialManifold hL₀.isConnected hBo
  obtain ⟨ψ₁, hψ₁⟩ := exists_isPLHomeomorphOn_annulus_derivedNeighborhood_circle B L₁
    hB.isCombinatorialManifoldWithBoundary hL₁B hL₁.isCombinatorialManifold hL₁.isConnected hBo
  obtain ⟨φ₀, s₀, hφ₀, hs₀, hlevel₀⟩ := coordinates_with_actual_core_level C hf
    ⟨le_rfl, zero_le_one⟩ Q₀ (hQ₀trace.trans htraceW) hcore₀ hcore₀dis hψ₀
  obtain ⟨φ₁, s₁, hφ₁, hs₁, hlevel₁⟩ := coordinates_with_actual_core_level C hf
    ⟨zero_le_one, le_rfl⟩ Q₁ (hQ₁trace.trans htraceW) hcore₁ hcore₁dis hψ₁
  exact ⟨Q₀, Q₁, Set.toFinite Q₀.faces, Set.toFinite Q₁.faces, hQ₀, hQ₁, hQdis, hQunion,
    (fun _ hx => ⟨htraceB (hQ₀trace hx), htraceN (hQ₀trace hx)⟩),
    (fun _ hx => ⟨htraceB (hQ₁trace hx), htraceN (hQ₁trace hx)⟩),
    φ₀, φ₁, s₀, s₁, hφ₀, hφ₁, hs₀, hs₁, hlevel₀, hlevel₁⟩

end RauzyN4.RelativeAnnulusBoundaryTrace
