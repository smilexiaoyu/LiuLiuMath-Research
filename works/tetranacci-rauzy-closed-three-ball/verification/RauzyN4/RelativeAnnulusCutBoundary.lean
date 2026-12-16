import RauzyN4.RelativeAnnulusCutCore

/-!
Actual boundary information for the finite neighborhood constructed
around a proper embedded annulus.  The annulus coordinates extend to
a continuous retraction of that actual neighborhood.  Its second
Betti number vanishes, and its boundary is a connected orientable
closed PL surface of Euler characteristic zero.

These conclusions concern the actual cut-core carrier and its actual
boundary.  They do not identify the three-dimensional neighborhood
with a product, and do not yet identify its complementary seam.
-/

noncomputable section
open Set Topology Classical
open scoped ContinuousMap
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear

namespace RauzyN4.RelativeAnnulusCutBoundary

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]

private abbrev Circle : Set (Fin 3 → ℝ) := stdSimplexBoundary 2
private abbrev Cylinder : Set ((Fin 3 → ℝ) × ℝ) := Circle ×ˢ Icc (0 : ℝ) 1

private theorem circle_isPLSphere : IsPLSphere 1 Circle := by
  change IsPLSphere 1 (stdSimplexBoundary 2)
  rw [← simplexBoundary_stdVertices_space 1]
  exact isPLSphere_simplexBoundary_std 1

private theorem cylinder_isConnected : IsConnected Cylinder :=
  circle_isPLSphere.isConnected.prod (isConnected_Icc zero_le_one)

private theorem bettiNumber_two_circle (k : Type) [Field k] :
    DifferentialGeometry.Homology.bettiNumber k (TopCat.of Circle) 2 = 0 := by
  let J := simplexBoundary (stdVertices 1) (stdVertices_affineIndependent 1)
  letI : Finite J.faces := (simplexBoundary_faces_finite _ _).to_subtype
  have hJ : IsPLSphere 1 J.space := isPLSphere_simplexBoundary_std 1
  have hzero := bettiNumber_eq_zero_of_card_le J k 2
    (fun s hs => hJ.isCombinatorialManifold.card_le J hs) 2 le_rfl
  have hJspace : J.space = Circle := simplexBoundary_stdVertices_space 1
  rw [hJspace] at hzero
  exact hzero

/-- The literal annulus has no second homology.  This follows by
contracting its interval factor and using the actual finite circle
complex, whose faces have at most two vertices. -/
theorem bettiNumber_two_actual_annulus
    (k : Type) [Field k] {P : Set E} {f : (Fin 3 → ℝ) × ℝ → E}
    (hf : IsPLHomeomorphOn f Cylinder P) :
    DifferentialGeometry.Homology.bettiNumber k (TopCat.of P) 2 = 0 := by
  let c : Icc (0 : ℝ) 1 := ⟨0, le_rfl, zero_le_one⟩
  let e : ContinuousMap.HomotopyEquiv P Circle :=
    hf.homeomorph.symm.toHomotopyEquiv.trans
      ((Homeomorph.Set.prod Circle (Icc (0 : ℝ) 1)).toHomotopyEquiv.trans
        (DifferentialGeometry.HomotopyEquiv.productConvex Circle (convex_Icc 0 1) c))
  exact (DifferentialGeometry.Homology.bettiNumber_eq_of_homotopyEquiv k
    (X := TopCat.of P) (Y := TopCat.of Circle) e 2).trans (bettiNumber_two_circle k)

local instance refinedFacesFinite
    {N : Geometry.SimplicialComplex ℝ E} {P U : Set E}
    (C : RelativeAnnulusCutCore.Data N P U) : Finite C.refined.faces :=
  C.finite_refined.to_subtype

local instance coreFacesFinite
    {N : Geometry.SimplicialComplex ℝ E} {P U : Set E}
    (C : RelativeAnnulusCutCore.Data N P U) : Finite C.core.faces :=
  C.finite_core.to_subtype

local instance neighborhoodFacesFinite
    {N : Geometry.SimplicialComplex ℝ E} {P U : Set E}
    (C : RelativeAnnulusCutCore.Data N P U) : Finite C.neighborhood.faces :=
  C.finite_neighborhood.to_subtype

local instance neighborhoodBoundaryFacesFinite
    {N : Geometry.SimplicialComplex ℝ E} {P U : Set E}
    (C : RelativeAnnulusCutCore.Data N P U) :
    Finite (boundaryComplex 3 C.neighborhood).faces :=
  (boundaryComplex_faces_finite 3 C.neighborhood).to_subtype

/-- A continuous retraction onto the actual core image.  Its values
are unchanged on every original point of that image. -/
def coreRetraction
    {N : Geometry.SimplicialComplex ℝ E} {P U : Set E}
    (C : RelativeAnnulusCutCore.Data N P U) : C(C.neighborhood.space, P) := by
  let r := Classical.choice C.retract
  exact ⟨fun x => ⟨(r.retraction x).val.val, (r.retraction x).property⟩,
    (continuous_subtype_val.comp
      (continuous_subtype_val.comp r.retraction.continuous)).subtype_mk _⟩

theorem coreRetraction_fixed
    {N : Geometry.SimplicialComplex ℝ E} {P U : Set E}
    (C : RelativeAnnulusCutCore.Data N P U) (x : C.neighborhood.space)
    (hx : (x : E) ∈ P) : (coreRetraction C x : E) = x := by
  let r := Classical.choice C.retract
  exact congrArg (fun z : C.neighborhood.space => (z : E)) (r.retraction_eq hx)

/-- The actual annulus coordinates extend continuously over the
whole constructed neighborhood, with no alteration of the original
parameterization.  This is a retraction, not a PL product claim. -/
def annulusRetraction
    {N : Geometry.SimplicialComplex ℝ E} {U : Set E}
    {f : (Fin 3 → ℝ) × ℝ → E}
    (C : RelativeAnnulusCutCore.Data N (f '' Cylinder) U)
    (hf : IsPLHomeomorphOn f Cylinder (f '' Cylinder)) :
    C(C.neighborhood.space, Cylinder) :=
  (⟨hf.homeomorph.symm, hf.homeomorph.symm.continuous⟩ :
    C(f '' Cylinder, Cylinder)).comp (coreRetraction C)

theorem annulusRetraction_fixed
    {N : Geometry.SimplicialComplex ℝ E} {U : Set E}
    {f : (Fin 3 → ℝ) × ℝ → E}
    (C : RelativeAnnulusCutCore.Data N (f '' Cylinder) U)
    (hf : IsPLHomeomorphOn f Cylinder (f '' Cylinder)) (p : Cylinder) :
    annulusRetraction C hf
      ⟨f p, C.core_subset (mem_image_of_mem f p.property)⟩ = p := by
  let x : C.neighborhood.space :=
    ⟨f p, C.core_subset (mem_image_of_mem f p.property)⟩
  have heq : coreRetraction C x = hf.homeomorph p := by
    apply Subtype.ext
    exact coreRetraction_fixed C x (mem_image_of_mem f p.property)
  change hf.homeomorph.symm (coreRetraction C x) = p
  rw [heq]
  exact hf.homeomorph.symm_apply_apply p

theorem neighborhood_second_betti_zero
    {N : Geometry.SimplicialComplex ℝ E} {P U : Set E}
    (C : RelativeAnnulusCutCore.Data N P U)
    (k : Type) [Field k] {f : (Fin 3 → ℝ) × ℝ → E}
    (hf : IsPLHomeomorphOn f Cylinder P) :
    DifferentialGeometry.Homology.bettiNumber k (TopCat.of C.neighborhood.space) 2 = 0 := by
  rw [C.neighborhood_eq, bettiNumber_derivedNeighborhood_eq k C.core_faces 2,
    C.core_space]
  exact bettiNumber_two_actual_annulus k hf

theorem neighborhood_euler_zero
    {N : Geometry.SimplicialComplex ℝ E} {P U : Set E}
    (C : RelativeAnnulusCutCore.Data N P U) {f : (Fin 3 → ℝ) × ℝ → E}
    (hf : IsPLHomeomorphOn f Cylinder P) : eulerChar C.neighborhood = 0 := by
  letI : Finite (derivedNeighborhood C.refined C.core).faces :=
    (derivedNeighborhood_faces_finite C.refined C.core).to_subtype
  let J := simplexBoundary (stdVertices 1) (stdVertices_affineIndependent 1)
  letI : Finite J.faces := (simplexBoundary_faces_finite _ _).to_subtype
  have hJ : IsPLSphere 1 J.space := isPLSphere_simplexBoundary_std 1
  have hJspace : J.space = Circle := simplexBoundary_stdVertices_space 1
  have hf' : IsPLHomeomorphOn f (J.space ×ˢ Icc (0 : ℝ) 1) C.core.space := by
    rw [hJspace, C.core_space]
    exact hf
  have hcore : eulerChar C.core = 0 :=
    eulerChar_eq_zero_of_isPLHomeomorphOn_prod_Icc J C.core hJ zero_le_one hf'
  rw [eulerChar_eq_singular C.neighborhood ℚ, C.neighborhood_eq,
    ← eulerChar_eq_singular (derivedNeighborhood C.refined C.core) ℚ]
  exact (eulerChar_derivedNeighborhood_eq C.core_faces).trans hcore

/-- A connected orientable finite PL three-manifold with a boundary
point and vanishing second Betti number has one actual connected
boundary carrier.  This uses the paid boundary-component rank bound,
not a guessed boundary decomposition. -/
theorem boundary_connected_of_second_betti_zero
    (W : Geometry.SimplicialComplex ℝ E) [Finite W.faces]
    (hW : IsCombinatorialManifoldWithBoundary 3 W)
    (hconn : IsConnected W.space) (hor : IsOrientable 3 W)
    (hne : (boundaryComplex 3 W).space.Nonempty)
    (hzero : DifferentialGeometry.Homology.bettiNumber ℚ (TopCat.of W.space) 2 = 0) :
    IsConnected (boundaryComplex 3 W).space := by
  let B := boundaryComplex 3 W
  letI : Finite B.faces := (boundaryComplex_faces_finite 3 W).to_subtype
  letI : Finite (ConnectedComponents B.space) := finite_connectedComponents_space B
  letI : Fintype (ConnectedComponents B.space) := Fintype.ofFinite _
  obtain ⟨x, hx⟩ := hne
  let c₀ : ConnectedComponents B.space := ConnectedComponents.mk ⟨x, hx⟩
  obtain ⟨o⟩ := hor
  have hbound := card_otherBoundaryComponent_le_bettiNumber_two
    (k := ℚ) W hW hconn o c₀
  rw [hzero] at hbound
  have hcard : Nat.card (OtherBoundaryComponent B c₀) = 0 := Nat.eq_zero_of_le_zero hbound
  have hempty : IsEmpty (OtherBoundaryComponent B c₀) :=
    (Nat.card_eq_zero.mp hcard).resolve_right (not_infinite_iff_finite.mpr inferInstance)
  have hall : ∀ c : ConnectedComponents B.space, c = c₀ := by
    intro c
    by_contra hc
    exact hempty.false ⟨c, hc⟩
  have hspace : (connectedComponentComplex B c₀).space = B.space := by
    rw [connectedComponentComplex_space]
    apply Subset.antisymm
    · rintro z ⟨y, _, rfl⟩
      exact y.property
    · intro z hz
      exact ⟨⟨z, hz⟩, hall (ConnectedComponents.mk ⟨z, hz⟩), rfl⟩
  change IsConnected B.space
  rw [← hspace]
  exact isConnected_connectedComponentComplex_space B c₀

/-- The actual neighborhood of the specified proper annulus has a
connected orientable closed PL boundary of Euler characteristic zero.
Orientability is inherited from the actual original three-manifold;
the boundary point comes from the original zero end of the annulus. -/
theorem actual_boundary_connected_orientable_euler_zero
    (N : Geometry.SimplicialComplex ℝ E) [Finite N.faces]
    (hN : IsCombinatorialManifoldWithBoundary 3 N) (hNor : IsOrientable 3 N)
    {U : Set E} {f : (Fin 3 → ℝ) × ℝ → E}
    (C : RelativeAnnulusCutCore.Data N (f '' Cylinder) U)
    (hf : IsPLHomeomorphOn f Cylinder (f '' Cylinder))
    (hproper : ∀ p ∈ Cylinder,
      f p ∈ (boundaryComplex 3 N).space ↔ p.2 = 0 ∨ p.2 = 1) :
    IsCombinatorialManifold 2 (boundaryComplex 3 C.neighborhood) ∧
      IsConnected (boundaryComplex 3 C.neighborhood).space ∧
      IsOrientable 2 (boundaryComplex 3 C.neighborhood) ∧
      eulerChar (boundaryComplex 3 C.neighborhood) = 0 := by
  have hWN : C.neighborhood.space ⊆ N.space :=
    fun _ hx => (C.neighborhood_region hx).1
  have hWo : IsOrientable 3 C.neighborhood :=
    IsOrientable.of_space_subset N C.neighborhood hWN hN C.neighborhood_manifold hNor
  have hPconn : IsConnected C.core.space := by
    rw [C.core_space]
    exact cylinder_isConnected.image f hf.isPiecewiseAffineOn.continuousOn
  have hWconn : IsConnected C.neighborhood.space := by
    rw [C.neighborhood_eq]
    exact isConnected_derivedNeighborhood_space C.core_faces hPconn
  obtain ⟨z, hz⟩ := circle_isPLSphere.isConnected.nonempty
  have hp : (z, (0 : ℝ)) ∈ Cylinder := ⟨hz, le_rfl, zero_le_one⟩
  have hpoint : f (z, 0) ∈ (boundaryComplex 3 C.neighborhood).space :=
    inter_boundaryComplex_space_subset_of_subset N C.neighborhood hN
      C.neighborhood_manifold hWN
      ⟨C.core_subset (mem_image_of_mem f hp), (hproper (z, 0) hp).mpr (Or.inl rfl)⟩
  have hzero := neighborhood_second_betti_zero C ℚ hf
  refine ⟨isCombinatorialManifold_boundaryComplex C.neighborhood C.neighborhood_manifold,
    boundary_connected_of_second_betti_zero C.neighborhood C.neighborhood_manifold
      hWconn hWo ⟨f (z, 0), hpoint⟩ hzero,
    IsOrientable.boundary C.neighborhood C.neighborhood_manifold hWo, ?_⟩
  rw [eulerChar_boundaryComplex_eq_two_mul C.neighborhood C.neighborhood_manifold,
    neighborhood_euler_zero C hf, mul_zero]

private theorem circle_not_contractible : ¬ ContractibleSpace Circle := by
  intro hc
  letI : ContractibleSpace Circle := hc
  let J := simplexBoundary (stdVertices 1) (stdVertices_affineIndependent 1)
  letI : Finite J.faces := (simplexBoundary_faces_finite _ _).to_subtype
  have hJ : IsPLSphere 1 J.space := isPLSphere_simplexBoundary_std 1
  have hJspace : J.space = Circle := simplexBoundary_stdVertices_space 1
  have hzero := eulerChar_of_isPLSphere_one J hJ
  rw [eulerChar_eq_singular J ℚ, hJspace] at hzero
  have hone : DifferentialGeometry.Homology.eulerChar ℚ (TopCat.of Circle) = 1 :=
    DifferentialGeometry.Homology.eulerChar_of_contractible ℚ
  omega

theorem id_stdCircle_not_nullhomotopic :
    ¬ (ContinuousMap.id (stdSimplexBoundary 2)).Nullhomotopic := by
  intro h
  exact circle_not_contractible ((contractible_iff_id_nullhomotopic Circle).mpr h)

/-- No level circle of the original annulus is contained in an actual
PL ball lying in its constructed neighborhood.  The proof restricts
the actual coordinate retraction to the alleged ball.  It requires
no incompressibility assumption about the original ambient manifold. -/
theorem not_isPLBall_containing_level
    {N : Geometry.SimplicialComplex ℝ E} {U : Set E}
    {f : (Fin 3 → ℝ) × ℝ → E}
    (C : RelativeAnnulusCutCore.Data N (f '' Cylinder) U)
    (hf : IsPLHomeomorphOn f Cylinder (f '' Cylinder))
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) {D : Set E} {n : ℕ}
    (hD : IsPLBall n D) (hLD : f '' (Circle ×ˢ {t}) ⊆ D)
    (hDW : D ⊆ C.neighborhood.space) : False := by
  letI : ContractibleSpace D := hD.contractibleSpace
  let level : C(Circle, Cylinder) :=
    ⟨fun z => ⟨((z : Fin 3 → ℝ), t), z.property, ht⟩,
      (continuous_subtype_val.prodMk continuous_const).subtype_mk _⟩
  let i : C(Circle, D) :=
    ⟨fun z => ⟨f (z, t), hLD ⟨(z, t), ⟨z.property, rfl⟩, rfl⟩⟩,
      (continuous_subtype_val.comp
        (hf.homeomorph.continuous.comp level.continuous)).subtype_mk _⟩
  let rW : C(C.neighborhood.space, Circle) :=
    ⟨fun x => ⟨(annulusRetraction C hf x).val.1,
      (annulusRetraction C hf x).property.1⟩,
      (continuous_fst.comp (continuous_subtype_val.comp
        (annulusRetraction C hf).continuous)).subtype_mk _⟩
  let r : C(D, Circle) := rW.comp (ContinuousMap.inclusion hDW)
  have hri : r.comp i = ContinuousMap.id Circle := by
    apply ContinuousMap.ext
    intro z
    apply Subtype.ext
    exact congrArg (fun p : Cylinder => p.val.1)
      (annulusRetraction_fixed C hf (level z))
  have hi : i.Nullhomotopic := by
    simpa only [ContinuousMap.id_comp] using (id_nullhomotopic D).comp_left i
  have hnull := hi.comp_right r
  rw [hri] at hnull
  exact circle_not_contractible ((contractible_iff_id_nullhomotopic Circle).mpr hnull)

/-- In particular, either original end circle, once regarded in the
actual boundary of the neighborhood, cannot bound a PL disk there.
The same statement holds for every level whose image lies there. -/
theorem level_does_not_bound_disk_in_neighborhood_boundary
    {N : Geometry.SimplicialComplex ℝ E} {U : Set E}
    {f : (Fin 3 → ℝ) × ℝ → E}
    (C : RelativeAnnulusCutCore.Data N (f '' Cylinder) U)
    (hf : IsPLHomeomorphOn f Cylinder (f '' Cylinder))
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    ¬ ∃ (D : Set E) (g : (Fin 3 → ℝ) → E),
      IsPLHomeomorphOn g (stdSimplex ℝ (Fin 3)) D ∧
        D ⊆ (boundaryComplex 3 C.neighborhood).space ∧
        g '' (stdSimplexBoundary 2) = f '' (Circle ×ˢ {t}) := by
  rintro ⟨D, g, hg, hDB, hgb⟩
  apply not_isPLBall_containing_level C hf ht (⟨g, hg⟩ : IsPLBall 2 D)
    (hDW := hDB.trans (boundaryComplex_space_subset 3 C.neighborhood))
  intro x hx
  obtain ⟨z, hz, rfl⟩ := hgb.symm.subset hx
  exact hg.bijOn.mapsTo hz.1

end RauzyN4.RelativeAnnulusCutBoundary
