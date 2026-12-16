import RauzyN4.PLDoubleCircleSplit

/-!
An actual double branch that is an arc has exactly two actual PL arc
preimages.  The degree-two cover is constructed from the original map;
its connected alternative is ruled out by the actual contractible
base.  No source disk, source branch family, or splitting is assumed.
-/
noncomputable section
open Set Topology Classical
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear

namespace RauzyN4.PLDoubleArcSplit

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2600000

variable {S E : Type*}
  [NormedAddCommGroup S] [NormedSpace ℝ S] [FiniteDimensional ℝ S]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- The two actual arc sheets are mapped degree one onto the original
arc by the original target map. -/
theorem two_actual_pl_arcs
    {P : Set S} (hP : IsPolyhedron P) {f : S → E}
    (hf : IsPiecewiseAffineOn f P)
    (hloc : IsLocallyInjective (P.domRestrict f))
    (hcard : ∀ y, (P ∩ f ⁻¹' {y}).encard ≤ 2)
    {Γ : Set E} (hΓ : IsPLBall 1 Γ) (hΓD : Γ ⊆ doublePointSet f P) :
    ∃ C₀ C₁ : Set S,
        IsPLBall 1 C₀ ∧ IsPLBall 1 C₁ ∧ Disjoint C₀ C₁ ∧
        C₀ ⊆ P ∧ C₁ ⊆ P ∧ P ∩ f ⁻¹' Γ = C₀ ∪ C₁ ∧
        IsPLHomeomorphOn f C₀ Γ ∧ IsPLHomeomorphOn f C₁ Γ := by
  let J := P ∩ f ⁻¹' Γ
  let p : J → Γ := ProjectedPLAnnulus.branchProjection f P Γ
  have hJ : IsPolyhedron J := PLDoubleCircleSplit.isPolyhedron_inter_preimage hP hf hΓ.isPolyhedron
  letI : CompactSpace J := isCompact_iff_compactSpace.mp hJ.isCompact
  letI : ContractibleSpace Γ := hΓ.contractibleSpace
  letI : LocallyPathConnectedSpace Γ := hΓ.locallyPathConnectedSpace
  letI : ConnectedSpace Γ := Subtype.connectedSpace hΓ.isConnected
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
  · letI : ConnectedSpace J := hconn
    obtain ⟨a, b, hab, habset⟩ := encard_eq_two.mp (hp2 y)
    have ha : a ∈ p ⁻¹' {y} := habset.symm.subset (Or.inl rfl)
    have hb : b ∈ p ⁻¹' {y} := habset.symm.subset (Or.inr rfl)
    exact (hab (hp.injective_of_simplyConnected (ha.trans hb.symm))).elim
  obtain ⟨a, b, hab, hcover, ⟨ea, hea⟩, ⟨eb, heb⟩⟩ := hsplit
  have hhomeo (x : J) (e : connectedComponent x ≃ₜ Γ)
      (he : ∀ z : connectedComponent x, e z = p z) :
      IsPLHomeomorphOn f (((↑) : J → S) '' connectedComponent x) Γ := by
    have hpoly := PLDoubleCircleSplit.isPolyhedron_image_connectedComponent hJ x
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
  exact ⟨C₀, C₁, hΓ.of_isPLHomeomorphOn hf₀.symm,
    hΓ.of_isPLHomeomorphOn hf₁.symm, hdis, h₀P, h₁P, hJcover, hf₀, hf₁⟩


/-- Every actual arc sheet has a genuine source-boundary anchor when
the target arc meets the marked wall. -/
theorem exists_boundary_anchor
    {P A : Set S} {Γ Bd : Set E} {f : S → E}
    (hA : A ⊆ P) (hf : IsPLHomeomorphOn f A Γ)
    (hproper : P ∩ f ⁻¹' Bd = frontier P) (hΓBd : (Γ ∩ Bd).Nonempty) :
    ∃ a ∈ A, a ∈ frontier P := by
  obtain ⟨y, hyΓ, hyBd⟩ := hΓBd
  obtain ⟨a, ha, hay⟩ := hf.bijOn.surjOn hyΓ
  refine ⟨a, ha, hproper.subset ⟨hA ha, ?_⟩⟩
  change f a ∈ Bd
  rw [hay]
  exact hyBd

/-- The actual remaining source double locus is closed, obtained by
pulling back the actual isolated target branch complement. -/
theorem isClosed_remaining_double_preimage
    {P : Set S} (hP : IsPolyhedron P) {f : S → E}
    (hf : ContinuousOn f P) {Γ : Set E}
    (hrest : IsClosed (doublePointSet f P \ Γ)) :
    IsClosed (doublePointPreimage f P \ (P ∩ f ⁻¹' Γ)) := by
  have heq : doublePointPreimage f P \ (P ∩ f ⁻¹' Γ) =
      P ∩ f ⁻¹' (doublePointSet f P \ Γ) := by
    ext x
    change ((x ∈ P ∧ f x ∈ doublePointSet f P) ∧ ¬(x ∈ P ∧ f x ∈ Γ)) ↔
      (x ∈ P ∧ f x ∈ doublePointSet f P ∧ f x ∉ Γ)
    tauto
  rw [heq]
  exact hf.preimage_isClosed_of_isClosed hP.isClosed hrest

end RauzyN4.PLDoubleArcSplit
