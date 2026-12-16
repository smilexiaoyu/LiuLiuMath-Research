import RauzyN4.ActualAnnulusLongitudinalProduct
import RauzyN4.AnnularPrismFiberHomotopy
import RauzyN4.AnnularActualPrismLeftEdges

/-!
Changing to the internally produced centered annulus preserves the
actual fundamental-group detector.  The original late circle and the
new late circle are actual levels of two actual products on the same
trace annulus.  The level homotopy equivalences and the parameter
change are constructed internally; no new detector is assumed.
-/

noncomputable section
open Set Topology Classical
open scoped ContinuousMap
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear

namespace RauzyN4.ActualAnnulusDetectorTransfer

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]

private abbrev Circle : Set (Fin 3 → ℝ) := stdSimplexBoundary 2
private abbrev I : Set ℝ := Icc (0 : ℝ) 1
private abbrev Cylinder : Set ((Fin 3 → ℝ) × ℝ) := Circle ×ˢ I

private theorem circle_polyhedron : IsPolyhedron Circle := by
  have hC : IsPLSphere 1 Circle := by
    change IsPLSphere 1 (stdSimplexBoundary 2)
    rw [← simplexBoundary_stdVertices_space 1]
    exact isPLSphere_simplexBoundary_std 1
  exact hC.isPolyhedron

def annulusHomeomorph {Q : Set E} {φ : (Fin 3 → ℝ) × ℝ → E}
    (hφ : IsPLHomeomorphOn φ Cylinder Q) : (Circle × unitInterval) ≃ₜ Q :=
  (Homeomorph.Set.prod Circle I).symm.trans hφ.homeomorph

def levelMap {Q : Set E} {φ : (Fin 3 → ℝ) × ℝ → E}
    (hφ : IsPLHomeomorphOn φ Cylinder Q) (t : unitInterval) : C(Circle, Q) :=
  AnnularPrismFiberHomotopy.markedLevel (annulusHomeomorph hφ) t

def ambientLevelMap {Q W : Set E} {φ : (Fin 3 → ℝ) × ℝ → E}
    (hφ : IsPLHomeomorphOn φ Cylinder Q) (hQW : Q ⊆ W) (t : unitInterval) : C(Circle, W) :=
  (ContinuousMap.inclusion hQW).comp (levelMap hφ t)

private theorem map_injective_comp
    {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    (f : C(X, Y)) (g : C(Y, Z))
    (hf : ∀ x, Function.Injective (FundamentalGroup.map f x))
    (hg : ∀ y, Function.Injective (FundamentalGroup.map g y)) :
    ∀ x, Function.Injective (FundamentalGroup.map (g.comp f) x) := by
  intro x p q hpq
  apply hf x
  apply hg (f x)
  change Path.Homotopic.Quotient.map (Path.Homotopic.Quotient.map p f) g =
    Path.Homotopic.Quotient.map (Path.Homotopic.Quotient.map q f) g
  rw [← Path.Homotopic.Quotient.map_comp, ← Path.Homotopic.Quotient.map_comp]
  exact hpq

/-- One actual level detects the whole actual annulus inclusion. -/
theorem inclusion_injective_of_level
    {Q W : Set E} {φ : (Fin 3 → ℝ) × ℝ → E}
    (hφ : IsPLHomeomorphOn φ Cylinder Q) (hQW : Q ⊆ W) (t : unitInterval)
    (hdet : ∀ z : Circle, Function.Injective
      (FundamentalGroup.map (ambientLevelMap hφ hQW t) z)) :
    ∀ q : Q, Function.Injective
      (FundamentalGroup.map (ContinuousMap.inclusion hQW) q) := by
  let e := AnnularPrismFiberHomotopy.markedLevelHomotopyEquiv (annulusHomeomorph hφ) t
  apply AnnularActualPrismLeftEdges.map_injective_of_precomp_homotopyEquiv
    e (ContinuousMap.inclusion hQW)
  intro z
  have he : e.toFun = levelMap hφ t :=
    AnnularPrismFiberHomotopy.markedLevelHomotopyEquiv_toFun (annulusHomeomorph hφ) t
  exact Eq.mpr
    (congrArg (fun m : C(Circle, Q) =>
      Function.Injective (FundamentalGroup.map ((ContinuousMap.inclusion hQW).comp m) z)) he)
    (hdet z)

/-- Conversely, the actual annulus inclusion detects every one of
its specified levels, with its original parameter. -/
theorem level_injective_of_inclusion
    {Q W : Set E} {φ : (Fin 3 → ℝ) × ℝ → E}
    (hφ : IsPLHomeomorphOn φ Cylinder Q) (hQW : Q ⊆ W) (t : unitInterval)
    (hdet : ∀ q : Q, Function.Injective
      (FundamentalGroup.map (ContinuousMap.inclusion hQW) q)) :
    ∀ z : Circle, Function.Injective
      (FundamentalGroup.map (ambientLevelMap hφ hQW t) z) := by
  exact map_injective_comp (levelMap hφ t) (ContinuousMap.inclusion hQW)
    (fun z => (AnnularPrismFiberHomotopy.fundamentalGroup_markedLevel_bijective
      (annulusHomeomorph hφ) t z).1) hdet

/-- The equality is of the two actual level carriers.  Its circle
parameter change is produced from the two actual PL maps. -/
theorem inclusion_injective_of_same_actual_level
    {P Q W : Set E} {φ ψ : (Fin 3 → ℝ) × ℝ → E}
    (hφ : IsPLHomeomorphOn φ Cylinder P) (hψ : IsPLHomeomorphOn ψ Cylinder Q)
    (hPW : P ⊆ W) (hQW : Q ⊆ W) (u s : unitInterval)
    (hlevel : ψ '' (Circle ×ˢ {(s : ℝ)}) = φ '' (Circle ×ˢ {(u : ℝ)}))
    (hdet : ∀ z : Circle, Function.Injective
      (FundamentalGroup.map (ambientLevelMap hφ hPW u) z)) :
    ∀ q : Q, Function.Injective
      (FundamentalGroup.map (ContinuousMap.inclusion hQW) q) := by
  have hψs : IsPLHomeomorphOn (fun z => ψ (z, (s : ℝ))) Circle
      (φ '' (Circle ×ˢ {(u : ℝ)})) := by
    have h := (circle_polyhedron.isPLHomeomorphOn_prod_const (s : ℝ)).trans
      (hψ.restrict (circle_polyhedron.prod (isHPolytope_singleton (s : ℝ)).isPolyhedron)
        (by
          intro p hp
          exact ⟨hp.1, (show p.2 = (s : ℝ) from hp.2).symm ▸ s.property⟩))
    rwa [hlevel] at h
  have hφu : IsPLHomeomorphOn (fun z => φ (z, (u : ℝ))) Circle
      (φ '' (Circle ×ˢ {(u : ℝ)})) :=
    (circle_polyhedron.isPLHomeomorphOn_prod_const (u : ℝ)).trans
      (hφ.restrict (circle_polyhedron.prod (isHPolytope_singleton (u : ℝ)).isPolyhedron)
        (by
          intro p hp
          exact ⟨hp.1, (show p.2 = (u : ℝ) from hp.2).symm ▸ u.property⟩))
  obtain ⟨η, hη, hpair⟩ := AnnulusPairedCircleCoordinates.exists_actual_pairing hψs hφu
  let e := hη.homeomorph.toHomotopyEquiv
  have heq : (ambientLevelMap hψ hQW s).comp e.toFun = ambientLevelMap hφ hPW u := by
    apply ContinuousMap.ext
    intro z
    apply Subtype.ext
    exact hpair z z.property
  have hψdet : ∀ z : Circle, Function.Injective
      (FundamentalGroup.map (ambientLevelMap hψ hQW s) z) := by
    apply AnnularActualPrismLeftEdges.map_injective_of_precomp_homotopyEquiv
      e (ambientLevelMap hψ hQW s)
    intro z
    rw [heq]
    exact hdet z
  exact inclusion_injective_of_level hψ hQW s hψdet

variable {N : Geometry.SimplicialComplex ℝ E} {U : Set E}
  {f : (Fin 3 → ℝ) × ℝ → E}
  {C : RelativeAnnulusCutCore.Data N (f '' Cylinder) U}
  {S : RelativeAnnulusSeam.Coordinates C}

def originalCoreInN (C : RelativeAnnulusCutCore.Data N (f '' Cylinder) U) :
    f '' Cylinder ⊆ N.space := fun _ hx => (C.neighborhood_region (C.core_subset hx)).1

def neighborhoodInN (C : RelativeAnnulusCutCore.Data N (f '' Cylinder) U) :
    C.neighborhood.space ⊆ N.space := fun _ hx => (C.neighborhood_region hx).1

def trace1InN (S : RelativeAnnulusSeam.Coordinates C) : S.trace1.space ⊆ N.space :=
  fun _ hx => boundaryComplex_space_subset 3 N (S.trace1_boundary hx).2

def surfaceInN (P : ActualCenteredAnnulusProduct.Data S) : P.surface.space ⊆ N.space :=
  fun _ hx => (P.surface_region hx).1

def originalLateMap (C : RelativeAnnulusCutCore.Data N (f '' Cylinder) U)
    (hf : IsPLHomeomorphOn f Cylinder (f '' Cylinder)) : C(Circle, N.space) :=
  ambientLevelMap hf (originalCoreInN C) ⟨1, by norm_num⟩

def newLateMap (P : ActualCenteredAnnulusProduct.Data S) : C(Circle, N.space) :=
  ambientLevelMap P.parameter_product (surfaceInN P) ⟨1, by norm_num⟩

/-- The original late detector is transported to the whole literal
late trace before the newly constructed middle annulus is used. -/
theorem trace1_inclusion_injective
    (C : RelativeAnnulusCutCore.Data N (f '' Cylinder) U)
    (hf : IsPLHomeomorphOn f Cylinder (f '' Cylinder))
    (S : RelativeAnnulusSeam.Coordinates C)
    (hdet : ∀ z : Circle, Function.Injective (FundamentalGroup.map (originalLateMap C hf) z)) :
    ∀ q : S.trace1.space, Function.Injective
      (FundamentalGroup.map (ContinuousMap.inclusion (trace1InN S)) q) := by
  let s : unitInterval := ⟨S.core1Level, S.core1Level_mem.1.le, S.core1Level_mem.2.le⟩
  exact inclusion_injective_of_same_actual_level hf S.trace1_product
    (originalCoreInN C) (trace1InN S) ⟨1, by norm_num⟩ s S.core1_eq hdet

/-- The new late circle is a genuine detected circle in the original
three-manifold; its detector is not an extra cut hypothesis. -/
theorem new_late_injective
    (C : RelativeAnnulusCutCore.Data N (f '' Cylinder) U)
    (hf : IsPLHomeomorphOn f Cylinder (f '' Cylinder))
    {S : RelativeAnnulusSeam.Coordinates C} (P : ActualCenteredAnnulusProduct.Data S)
    (hdet : ∀ z : Circle, Function.Injective (FundamentalGroup.map (originalLateMap C hf) z)) :
    ∀ z : Circle, Function.Injective (FundamentalGroup.map (newLateMap P) z) := by
  let m : unitInterval := ⟨1 / 2, by norm_num⟩
  have htrace := trace1_inclusion_injective C hf S hdet
  have hm := level_injective_of_inclusion P.late_product (trace1InN S) m htrace
  have heq : newLateMap P = ambientLevelMap P.late_product (trace1InN S) m := by
    apply ContinuousMap.ext
    intro z
    apply Subtype.ext
    change P.parameter ((z : Fin 3 → ℝ), 1) =
      P.map (P.parameter ((z : Fin 3 → ℝ), 1), 1 / 2)
    exact (P.middle _ (P.parameter_product.bijOn.mapsTo ⟨z.property, by norm_num⟩)).symm
  intro z
  rw [heq]
  exact hm z

/-- Both the entire new middle annulus and the entire original
neighborhood retain injective inclusion into the original manifold. -/
theorem new_surface_and_neighborhood_injective
    (C : RelativeAnnulusCutCore.Data N (f '' Cylinder) U)
    (hf : IsPLHomeomorphOn f Cylinder (f '' Cylinder))
    {S : RelativeAnnulusSeam.Coordinates C} (P : ActualCenteredAnnulusProduct.Data S)
    (hdet : ∀ z : Circle, Function.Injective (FundamentalGroup.map (originalLateMap C hf) z)) :
    (∀ a : P.surface.space, Function.Injective
      (FundamentalGroup.map (ContinuousMap.inclusion (surfaceInN P)) a)) ∧
    ∀ w : C.neighborhood.space, Function.Injective
      (FundamentalGroup.map (ContinuousMap.inclusion (neighborhoodInN C)) w) := by
  have hA := inclusion_injective_of_level P.parameter_product (surfaceInN P)
    ⟨1, by norm_num⟩ (new_late_injective C hf P hdet)
  refine ⟨hA, ?_⟩
  let eW : (P.surface.space × unitInterval) ≃ₜ C.neighborhood.space :=
    (Homeomorph.Set.prod P.surface.space I).symm.trans P.product.homeomorph
  let e := AnnularPrismFiberHomotopy.markedLevelHomotopyEquiv eW ⟨1 / 2, by norm_num⟩
  let j : C(C.neighborhood.space, N.space) := ContinuousMap.inclusion (neighborhoodInN C)
  have heq : j.comp e.toFun = ContinuousMap.inclusion (surfaceInN P) := by
    apply ContinuousMap.ext
    intro a
    apply Subtype.ext
    exact P.middle a a.property
  apply AnnularActualPrismLeftEdges.map_injective_of_precomp_homotopyEquiv e j
  intro a
  rw [heq]
  exact hA a

end RauzyN4.ActualAnnulusDetectorTransfer
