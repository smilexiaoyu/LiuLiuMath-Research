import RauzyN4.ProjectedPLAnnulus

/-!
Produce the actual two PL source circles of a disconnected double
circle preimage.  The source preimage is triangulated from its actual
PL equations; its two connected components are polyhedra.  The actual
map, restricted to either component, is a PL homeomorphism onto the
specified branch.  No disk-source branch structure is used.
-/

noncomputable section
open Set Topology Classical
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear

namespace RauzyN4.PLDoubleCircleSplit

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000

variable {S E : Type*}
  [NormedAddCommGroup S] [NormedSpace ℝ S] [FiniteDimensional ℝ S]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- Build the actual finite polyhedral preimage from the finite union
of target polytopes and the paid compact PL-preimage theorem. -/
theorem isPolyhedron_inter_preimage
    {P : Set S} (hP : IsPolyhedron P) {f : S → E}
    (hf : IsPiecewiseAffineOn f P) {Γ : Set E} (hΓ : IsPolyhedron Γ) :
    IsPolyhedron (P ∩ f ⁻¹' Γ) := by
  obtain ⟨ι, hι, C, hC, rfl⟩ := hΓ
  letI : Finite ι := hι
  rw [preimage_iUnion, inter_iUnion]
  apply IsPolyhedron.iUnion
  intro i
  apply isPolyhedron_inter_preimage_of_isCompact hf (hC i)
  exact hP.isCompact.of_isClosed_subset
    (hf.continuousOn.preimage_isClosed_of_isClosed hP.isClosed
      (hC i).isPolyhedron.isClosed) inter_subset_left

/-- A connected component of an actual finite polyhedron is itself
an actual finite polyhedron. -/
theorem isPolyhedron_image_connectedComponent
    {J : Set S} (hJ : IsPolyhedron J) (x : J) :
    IsPolyhedron (((↑) : J → S) '' connectedComponent x) := by
  rw [← connectedComponentIn_eq_image x.property]
  obtain ⟨K, hKfin, hKspace⟩ := hJ.exists_simplicialComplex
  letI : Finite K.faces := hKfin.to_subtype
  let R := PiecewiseLinear.restrict K (connectedComponentIn K.space (x : S))
  letI : Finite R.faces := (restrict_faces_finite K _).to_subtype
  have hR : IsPolyhedron (connectedComponentIn K.space (x : S)) := by
    simpa only [R, restrict_connectedComponentIn_space] using isPolyhedron_space R
  simpa only [hKspace] using hR

/-- The actual branch preimage is either connected or splits into
exactly two actual PL circles, each mapped degree one to the branch.
The alternative is produced internally by the actual covering map. -/
theorem connected_or_two_actual_pl_circles
    {P : Set S} (hP : IsPolyhedron P) {f : S → E}
    (hf : IsPiecewiseAffineOn f P)
    (hloc : IsLocallyInjective (P.domRestrict f))
    (hcard : ∀ y, (P ∩ f ⁻¹' {y}).encard ≤ 2)
    {Γ : Set E} (hΓ : IsPLSphere 1 Γ) (hΓD : Γ ⊆ doublePointSet f P) :
    ConnectedSpace ↥(P ∩ f ⁻¹' Γ) ∨
      ∃ C₀ C₁ : Set S,
        IsPLSphere 1 C₀ ∧ IsPLSphere 1 C₁ ∧ Disjoint C₀ C₁ ∧
        C₀ ⊆ P ∧ C₁ ⊆ P ∧ P ∩ f ⁻¹' Γ = C₀ ∪ C₁ ∧
        IsPLHomeomorphOn f C₀ Γ ∧ IsPLHomeomorphOn f C₁ Γ := by
  let J := P ∩ f ⁻¹' Γ
  let p : J → Γ := ProjectedPLAnnulus.branchProjection f P Γ
  have hJ : IsPolyhedron J := isPolyhedron_inter_preimage hP hf hΓ.isPolyhedron
  letI : CompactSpace J := isCompact_iff_compactSpace.mp hJ.isCompact
  letI : ConnectedSpace Γ := Subtype.connectedSpace (IsPLSphere.isConnected (n := 0) hΓ)
  have hp : IsCoveringMap p :=
    ProjectedPLAnnulus.isCoveringMap_branchProjection hP.isCompact hf.continuousOn
      hloc hcard hΓD
  have hp2 (y : Γ) : (p ⁻¹' {y}).encard = 2 :=
    ProjectedPLAnnulus.encard_fiber_branchProjection hcard hΓD y
  let y : Γ := Classical.arbitrary Γ
  obtain ⟨a, _, _, _⟩ := encard_eq_two.mp (hp2 y)
  letI : Nonempty J := ⟨a⟩
  rcases Covering.connectedSpace_or_exists_exactly_two_components
      hp hp.continuous.isClosedMap hp2 with hconn | hsplit
  · exact Or.inl hconn
  obtain ⟨a, b, hab, hcover, ⟨ea, hea⟩, ⟨eb, heb⟩⟩ := hsplit
  have hhomeo (x : J) (e : connectedComponent x ≃ₜ Γ)
      (he : ∀ z : connectedComponent x, e z = p z) :
      IsPLHomeomorphOn f (((↑) : J → S) '' connectedComponent x) Γ := by
    have hpoly := isPolyhedron_image_connectedComponent hJ x
    have hsub : ((↑) : J → S) '' connectedComponent x ⊆ P := by
      rintro z ⟨w, hw, rfl⟩
      exact w.property.1
    apply isPLHomeomorphOn_of_isPiecewiseAffineOn_of_bijOn hpoly
      (hf.mono_of_isPolyhedron hpoly hsub)
    refine ⟨?_, ?_, ?_⟩
    · rintro z ⟨w, hw, rfl⟩
      exact w.property.2
    · rintro z ⟨w, hw, rfl⟩ z' ⟨w', hw', rfl⟩ hww'
      have heq : (⟨w, hw⟩ : connectedComponent x) = ⟨w', hw'⟩ := by
        apply e.injective
        rw [he, he]
        exact Subtype.ext hww'
      exact congrArg Subtype.val (congrArg Subtype.val heq)
    · intro z hz
      let w := e.symm ⟨z, hz⟩
      refine ⟨((w : J) : S), ⟨(w : J), w.property, rfl⟩, ?_⟩
      have hw : p w = ⟨z, hz⟩ := (he w).symm.trans (e.apply_symm_apply ⟨z, hz⟩)
      exact congrArg Subtype.val hw
  let C₀ : Set S := ((↑) : J → S) '' connectedComponent a
  let C₁ : Set S := ((↑) : J → S) '' connectedComponent b
  have hf₀ : IsPLHomeomorphOn f C₀ Γ := hhomeo a ea hea
  have hf₁ : IsPLHomeomorphOn f C₁ Γ := hhomeo b eb heb
  have hdis : Disjoint C₀ C₁ := by
    apply disjoint_left.mpr
    rintro z ⟨w, hw, rfl⟩ ⟨w', hw', heq⟩
    have hw'eq : w' = w := Subtype.ext heq
    exact disjoint_left.mp hab hw (hw'eq ▸ hw')
  have h₀P : C₀ ⊆ P := by
    rintro z ⟨w, hw, rfl⟩
    exact w.property.1
  have h₁P : C₁ ⊆ P := by
    rintro z ⟨w, hw, rfl⟩
    exact w.property.1
  have hJcover : J = C₀ ∪ C₁ := by
    apply Subset.antisymm
    · intro z hz
      have hmem : (⟨z, hz⟩ : J) ∈ connectedComponent a ∪ connectedComponent b :=
        hcover.symm.subset (mem_univ _)
      rcases hmem with ha | hb
      · exact Or.inl ⟨⟨z, hz⟩, ha, rfl⟩
      · exact Or.inr ⟨⟨z, hz⟩, hb, rfl⟩
    · rintro z (⟨w, hw, rfl⟩ | ⟨w, hw, rfl⟩)
      · exact w.property
      · exact w.property
  exact Or.inr ⟨C₀, C₁, hΓ.of_isPLHomeomorphOn hf₀.symm,
    hΓ.of_isPLHomeomorphOn hf₁.symm, hdis, h₀P, h₁P, hJcover, hf₀, hf₁⟩

/-- A closed double branch disjoint from the target boundary has its
whole actual source preimage off the source boundary. -/
theorem branch_preimage_subset_interior_carrier
    {P B : Set S} {Bd Γ : Set E} {f : S → E}
    (hproper : ∀ x ∈ P, f x ∈ Bd ↔ x ∈ B) (hΓBd : Disjoint Γ Bd) :
    P ∩ f ⁻¹' Γ ⊆ P \ B := by
  intro x hx
  refine ⟨hx.1, ?_⟩
  intro hxB
  exact disjoint_left.mp hΓBd hx.2 ((hproper x hx.1).mpr hxB)

end RauzyN4.PLDoubleCircleSplit
