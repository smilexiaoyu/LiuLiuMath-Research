import RauzyN4.PinnedLoopCompatible

/-!
Project an actual PL embedded carrier through an actual double cover.
All local injectivity and two-point-fiber facts are derived from the
embedding and covering map.  Restrictions to actual double branches
are then actual degree-two covering maps, with no disk-source adapter.
-/

noncomputable section
open Set Topology Classical
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear

namespace RauzyN4.ProjectedPLAnnulus

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000

section Projection

variable {S E F : Type*}
  [NormedAddCommGroup S] [NormedSpace ℝ S] [FiniteDimensional ℝ S]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

/-- The source may be the actual finite annulus at the top of the
tower.  Its projection automatically has at most two sheets and an
actual degree-two covering over its entire double-value set. -/
theorem projected_map_of_embedded_pl_carrier
    (A : Geometry.SimplicialComplex ℝ S) [Finite A.faces]
    {W Q : Set F} {R : Set E} {h : S → F}
    (hh : IsPLHomeomorphOn h A.space W) (hWQ : W ⊆ Q)
    {π : F → E} (hπ : IsPiecewiseAffineOn π Q) {q : Q → R}
    (hq : IsCoveringMap q) (hqπ : ∀ x : Q, (q x : E) = π x)
    (hcard : ∀ y : R, (q ⁻¹' {y}).encard = 2) :
    IsPiecewiseAffineOn (π ∘ h) A.space ∧
      MapsTo (π ∘ h) A.space R ∧
      IsLocallyInjective (A.space.domRestrict (π ∘ h)) ∧
      (∀ y, (A.space ∩ (π ∘ h) ⁻¹' {y}).encard ≤ 2) ∧
      IsCompact (doublePointSet (π ∘ h) A.space) ∧
      IsCompact (doublePointPreimage (π ∘ h) A.space) ∧
      IsCoveringMap (doublePointProjection (π ∘ h) A.space) ∧
      ∀ y : doublePointSet (π ∘ h) A.space,
        ((doublePointProjection (π ∘ h) A.space) ⁻¹' {y}).encard = 2 := by
  have hhQ : MapsTo h A.space Q := fun x hx => hWQ (hh.bijOn.mapsTo hx)
  have hpl : IsPiecewiseAffineOn (π ∘ h) A.space := by
    have hcomp := hπ.comp hh.isPiecewiseAffineOn
    have hdom : A.space ∩ h ⁻¹' Q = A.space := inter_eq_left.mpr hhQ
    rwa [hdom] at hcomp
  have hmap : MapsTo (π ∘ h) A.space R := by
    intro x hx
    have hy := (q ⟨h x, hhQ hx⟩).property
    rwa [hqπ] at hy
  obtain ⟨hloc, htwo⟩ := Covering.locally_injective_fiber_le_of_isCoveringMap_restrict
    hq hqπ hh.isPiecewiseAffineOn.continuousOn hh.bijOn.injOn hhQ (fun y => (hcard y).le)
  have hlocal : IsLocallyInjective (A.space.domRestrict (π ∘ h)) :=
    Covering.isLocallyInjective_domRestrict_iff.mpr hloc
  have hcompact : IsCompact A.space := (isPolyhedron_space A).isCompact
  exact ⟨hpl, hmap, hlocal, htwo,
    isCompact_doublePointSet_of_isLocallyInjective hcompact hpl.continuousOn hlocal,
    isCompact_doublePointPreimage_of_isLocallyInjective hcompact hpl.continuousOn hlocal,
    isCoveringMap_doublePointProjection_of_isLocallyInjective
      hcompact hpl.continuousOn hlocal htwo,
    encard_fiber_doublePointProjection htwo⟩

/-- Exact intrinsic boundary preimages descend through a covering that
preserves and reflects the indicated boundary carrier. -/
theorem projected_boundary_preimage
    {P BdP : Set S} {Q BdQ : Set F} {BdR : Set E}
    {h : S → F} {π : F → E} (hhQ : MapsTo h P Q)
    (hproper : P ∩ h ⁻¹' BdQ = BdP)
    (hboundary : ∀ x ∈ Q, π x ∈ BdR ↔ x ∈ BdQ) :
    P ∩ (π ∘ h) ⁻¹' BdR = BdP := by
  rw [← hproper]
  ext x
  constructor
  · rintro ⟨hx, hπx⟩
    exact ⟨hx, (hboundary (h x) (hhQ hx)).mp hπx⟩
  · rintro ⟨hx, hhx⟩
    exact ⟨hx, (hboundary (h x) (hhQ hx)).mpr hhx⟩

end Projection

section ActualBranches

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
  [T2Space X] [T2Space Y]

/-- The restriction of the original map to the actual preimage of a
branch, with no auxiliary branch coordinates. -/
def branchProjection (f : X → Y) (P : Set X) (Γ : Set Y) :
    ↥(P ∩ f ⁻¹' Γ) → Γ := fun x => ⟨f x, x.property.2⟩

private def branchSourceHomeomorph {f : X → Y} {P : Set X} {Γ : Set Y}
    (hΓ : Γ ⊆ doublePointSet f P) :
    ↥(P ∩ f ⁻¹' Γ) ≃ₜ
      ↥((doublePointProjection f P) ⁻¹'
        {y : doublePointSet f P | (y : Y) ∈ Γ}) :=
  { toFun := fun x => ⟨⟨x, x.property.1, hΓ x.property.2⟩, x.property.2⟩
    invFun := fun x => ⟨x.val.val, x.val.property.1, x.property⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl
    continuous_toFun := (continuous_subtype_val.subtype_mk _).subtype_mk _
    continuous_invFun :=
      (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _ }

private def branchTargetHomeomorph {f : X → Y} {P : Set X} {Γ : Set Y}
    (hΓ : Γ ⊆ doublePointSet f P) :
    {y : doublePointSet f P | (y : Y) ∈ Γ} ≃ₜ Γ :=
  { toFun := fun y => ⟨y.val.val, y.property⟩
    invFun := fun y => ⟨⟨y, hΓ y.property⟩, y.property⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl
    continuous_toFun :=
      (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
    continuous_invFun := (continuous_subtype_val.subtype_mk _).subtype_mk _ }

/-- The exact restriction to any actual double branch is a covering;
the proof transports the paid generic double-point covering through
explicit homeomorphisms of the actual subtypes. -/
theorem isCoveringMap_branchProjection
    {P : Set X} (hP : IsCompact P) {f : X → Y} (hf : ContinuousOn f P)
    (hloc : IsLocallyInjective (P.domRestrict f))
    (hcard : ∀ y, (P ∩ f ⁻¹' {y}).encard ≤ 2)
    {Γ : Set Y} (hΓ : Γ ⊆ doublePointSet f P) :
    IsCoveringMap (branchProjection f P Γ) := by
  have hp := isCoveringMap_doublePointProjection_of_isLocallyInjective hP hf hloc hcard
  have hr := hp.restrictPreimage {y : doublePointSet f P | (y : Y) ∈ Γ}
  have ht := hr.homeomorph_comp (branchTargetHomeomorph hΓ)
  have h := ht.comp_homeomorph (branchSourceHomeomorph hΓ)
  exact h

theorem encard_fiber_branchProjection
    {P : Set X} {f : X → Y}
    (hcard : ∀ y, (P ∩ f ⁻¹' {y}).encard ≤ 2)
    {Γ : Set Y} (hΓ : Γ ⊆ doublePointSet f P) (y : Γ) :
    ((branchProjection f P Γ) ⁻¹' {y}).encard = 2 := by
  let J := P ∩ f ⁻¹' Γ
  let fiber : Set J := (branchProjection f P Γ) ⁻¹' {y}
  have himage : Subtype.val '' fiber = P ∩ f ⁻¹' {(y : Y)} := by
    ext x
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact ⟨z.property.1, congrArg Subtype.val hz⟩
    · rintro ⟨hxP, hfx⟩
      have hxΓ : f x ∈ Γ := by
        change f x = (y : Y) at hfx
        rw [hfx]
        exact y.property
      exact ⟨⟨x, hxP, hxΓ⟩, Subtype.ext hfx, rfl⟩
  obtain ⟨a, ha, b, hb, hab, hay, hby⟩ := hΓ y.property
  calc
    fiber.encard = (Subtype.val '' fiber).encard :=
      (Subtype.val_injective.encard_image fiber).symm
    _ = (P ∩ f ⁻¹' {(y : Y)}).encard := congrArg Set.encard himage
    _ = 2 := by
      rw [fiber_eq_pair_of_encard_le_two f P ha hb hab hay hby (hcard y), encard_pair hab]

/-- A closed actual circle branch has a compact source preimage and,
in any chosen circle parameterization, an actual two-sheeted covering.
This supplies the covering input to the source-generic orientation
obstruction without assuming it as an additional branch axiom. -/
theorem actual_circle_branch_cover
    {P : Set X} (hP : IsCompact P) {f : X → Y} (hf : ContinuousOn f P)
    (hloc : IsLocallyInjective (P.domRestrict f))
    (hcard : ∀ y, (P ∩ f ⁻¹' {y}).encard ≤ 2)
    {Γ : Set Y} (hΓ : Γ ⊆ doublePointSet f P) (hΓclosed : IsClosed Γ)
    (e : Γ ≃ₜ loopCircle) :
    IsCompact (P ∩ f ⁻¹' Γ) ∧
      IsCoveringMap (e ∘ branchProjection f P Γ) ∧
      ∀ θ : loopCircle, ((e ∘ branchProjection f P Γ) ⁻¹' {θ}).encard = 2 := by
  refine ⟨hP.of_isClosed_subset
    (hf.preimage_isClosed_of_isClosed hP.isClosed hΓclosed) inter_subset_left,
    (isCoveringMap_branchProjection hP hf hloc hcard hΓ).homeomorph_comp e, ?_⟩
  intro θ
  have hfiber : (e ∘ branchProjection f P Γ) ⁻¹' {θ} =
      (branchProjection f P Γ) ⁻¹' {e.symm θ} := by
    ext x
    change e (branchProjection f P Γ x) = θ ↔ branchProjection f P Γ x = e.symm θ
    constructor
    · intro hx
      apply e.injective
      rw [hx, e.apply_symm_apply]
    · intro hx
      rw [hx, e.apply_symm_apply]
  rw [hfiber]
  exact encard_fiber_branchProjection hcard hΓ (e.symm θ)

end ActualBranches

end RauzyN4.ProjectedPLAnnulus
