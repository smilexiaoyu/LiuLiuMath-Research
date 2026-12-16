import RauzyN4.SurfaceCircleProductNeighborhood
import RauzyN4.ActualCurveCutBoundaryInjection

/-!
An actual interior nonseparating polygon has an actual finite connected
surface cut which includes injectively in the original surface.  Both
new boundary injections and the original core injection are conclusions,
not inputs.  All original boundary points remain actual boundary points.
-/

noncomputable section
open Set Topology Classical
open scoped ContinuousMap
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear
open DifferentialGeometry.Topology.VanKampen

namespace RauzyN4.SurfaceNonseparatingCut

open SurfaceBoundaryCircleInjection ActualSurfaceProductTopology
open AnnularPrismClosedCut AnnularPrismHalfCollars AnnularPrismFiberHomotopy
open ActualCurveCutBoundaryInjection

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000

private theorem map_comp {S T U : Type*}
    [TopologicalSpace S] [TopologicalSpace T] [TopologicalSpace U]
    (f : C(S, T)) (g : C(T, U)) (x : S) :
    (FundamentalGroup.map g (f x)).comp (FundamentalGroup.map f x) =
      FundamentalGroup.map (g.comp f) x := by
  apply MonoidHom.ext
  intro p
  change Path.Homotopic.Quotient.map
      (Path.Homotopic.Quotient.map p f) g = Path.Homotopic.Quotient.map p (g.comp f)
  rw [← Path.Homotopic.Quotient.map_comp]

private theorem homeomorph_bijective {S T : Type*}
    [TopologicalSpace S] [TopologicalSpace T] (e : S ≃ₜ T) (x : S) :
    Function.Bijective (FundamentalGroup.map (⟨e, e.continuous⟩ : C(S, T)) x) := by
  have h := fundamentalGroup_mapOfEq_bijective_of_homotopyEquiv
    e.toHomotopyEquiv x (e x) rfl
  change Function.Bijective
    (FundamentalGroup.mapOfEq (⟨e, e.continuous⟩ : C(S, T)) rfl) at h
  have hm : FundamentalGroup.mapOfEq (⟨e, e.continuous⟩ : C(S, T)) rfl =
      FundamentalGroup.map (⟨e, e.continuous⟩ : C(S, T)) x := by
    apply MonoidHom.ext
    intro p
    simp only [FundamentalGroup.mapOfEq_apply, Path.Homotopic.Quotient.cast_rfl_rfl]
    rfl
  rwa [hm] at h

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]

structure Data (K : Geometry.SimplicialComplex ℝ E) (J : Set E) (hJK : J ⊆ K.space) where
  remainder : Geometry.SimplicialComplex ℝ E
  finite_remainder : remainder.faces.Finite
  manifold : IsCombinatorialManifoldWithBoundary 2 remainder
  orientable : letI : Finite remainder.faces := finite_remainder.to_subtype
    IsOrientable 2 remainder
  connected : IsConnected remainder.space
  subset : remainder.space ⊆ K.space
  old_boundary : (boundaryComplex 2 K).space ⊆ (boundaryComplex 2 remainder).space
  remainder_injective : ∀ x : remainder.space,
    Function.Injective (FundamentalGroup.map (circleInclusion K subset) x)
  new_circle : Set E
  new_circle_sphere : IsPLSphere 1 new_circle
  new_circle_boundary : new_circle ⊆ (boundaryComplex 2 remainder).space
  new_circle_disjoint : Disjoint new_circle (boundaryComplex 2 K).space
  core_injective : ∀ x : J,
    Function.Injective (FundamentalGroup.map (circleInclusion K hJK) x)

/-- No collar, cut surface, or fundamental-group detector is supplied
by the caller.  The only curve condition is literal nonseparation. -/
theorem exists_actual_cut
    (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces]
    (hK : IsCombinatorialManifoldWithBoundary 2 K) (hor : IsOrientable 2 K)
    {J : Set E} (hJ : IsPLSphere 1 J) (hJK : J ⊆ K.space)
    (hBd : Disjoint J (boundaryComplex 2 K).space)
    (hnonsep : IsPreconnected (K.space \ J)) : Nonempty (Data K J hJK) := by
  obtain ⟨D⟩ := SurfaceCircleProductNeighborhood.exists_product_neighborhood K hK hor hJ hJK hBd
  letI : Finite D.source.faces := D.finite_source.to_subtype
  have hA : IsPLSphere 1 D.source.space := D.source_space.symm ▸ hJ
  have hWK : D.region ⊆ K.space := D.region_interior.trans sdiff_subset
  have hWB : Disjoint D.region (boundaryComplex 2 K).space :=
    disjoint_left.mpr (fun _ hx hb => (D.region_interior hx).2 hb)
  obtain ⟨T⟩ := ActualCurveProductTopology.exists_actual_cuts K hK D.source
    D.source_manifold D.product hWK hWB
  letI : Finite T.cut.remainder.faces := T.cut.finite_remainder.to_subtype
  let e := productWithinHomeomorph K D.source D.product hWK
  let mid : unitInterval := ⟨1 / 2, by norm_num⟩
  have hmid : level e (1 / 2) = ((↑) : K.space → E) ⁻¹' J := by
    rw [← preimage_productLevel K D.source D.product hWK (by norm_num : (1 / 2 : ℝ) ∈ Icc 0 1)]
    apply congrArg (fun S : Set E => ((↑) : K.space → E) ⁻¹' S)
    apply Subset.antisymm
    · rintro y ⟨⟨x, t⟩, ⟨hx, ht⟩, rfl⟩
      have ht' : t = (1 / 2 : ℝ) := ht
      subst t
      rw [D.middle x hx]
      exact D.source_space.subset hx
    · intro y hy
      have hyA := D.source_space.symm.subset hy
      exact ⟨(y, 1 / 2), ⟨hyA, rfl⟩, D.middle y hyA⟩
  have hcore : IsPreconnected (level e (1 / 2))ᶜ := by
    apply _root_.Topology.IsInducing.subtypeVal.isPreconnected_image.mp
    have himage : ((↑) : K.space → E) '' (level e (1 / 2))ᶜ = K.space \ J := by
      rw [hmid]
      ext x
      constructor
      · rintro ⟨y, hy, rfl⟩
        exact ⟨y.property, hy⟩
      · rintro ⟨hxK, hxJ⟩
        exact ⟨⟨x, hxK⟩, hxJ, rfl⟩
    rwa [himage]
  obtain ⟨a, ha⟩ := hA.nonempty
  let a0 : D.source.space := ⟨a, ha⟩
  have hRpath := T.remainder_pathConnected_of_nonseparating_core D.product hWK a0 hcore
  have hRinj := remainder_injective_of_nonseparating_core T D.product hWK hA a0 hcore
  have hseam : ∀ a : D.source.space, Function.Injective (FundamentalGroup.map
      (AnnularPrismBandMaps.levelMap e (seamTime false)) a) := by
    intro a
    let er := T.remainderHomeomorph D.product hWK
    let r : C(↥((band e (1 / 4) (3 / 4))ᶜ), T.cut.remainder.space) :=
      ⟨er.symm, er.symm.continuous⟩
    let s := CollaredSeamInjection.cutSeam e false
    have hi := (hRinj (r (s a))).comp
      ((homeomorph_bijective er.symm (s a)).1.comp
        (cut_seams_injective T D.product hWK hA hRpath.isConnected.isPreconnected false a))
    change Function.Injective ((FundamentalGroup.map
      (ActualCurveCutBoundaryInjection.remainderInclusion T) (r (s a))).comp
      ((FundamentalGroup.map r (s a)).comp (FundamentalGroup.map s a))) at hi
    rw [← MonoidHom.comp_assoc, map_comp, map_comp] at hi
    have heq : ((ActualCurveCutBoundaryInjection.remainderInclusion T).comp r).comp s =
        AnnularPrismBandMaps.levelMap e (seamTime false) := by
      apply ContinuousMap.ext
      intro x
      apply Subtype.ext
      rfl
    exact Eq.mp (congrArg (fun k : C(D.source.space, K.space) =>
      Function.Injective (FundamentalGroup.map k a)) heq) hi
  let incW : C((((↑) : K.space → E) ⁻¹' D.region), K.space) :=
    ⟨Subtype.val, continuous_subtype_val⟩
  have hWinj := AnnularActualPrismLeftEdges.map_injective_of_precomp_homotopyEquiv
    (markedLevelHomotopyEquiv e (seamTime false)) incW hseam
  have hAinj : ∀ a : D.source.space, Function.Injective (FundamentalGroup.map
      (circleInclusion K (D.source_space.subset.trans hJK)) a) := by
    intro a
    have hi := (hWinj (markedLevel e mid a)).comp
      (fundamentalGroup_markedLevel_bijective e mid a).1
    change Function.Injective ((FundamentalGroup.map incW (markedLevel e mid a)).comp
      (FundamentalGroup.map (markedLevel e mid) a)) at hi
    rw [map_comp] at hi
    have heq : incW.comp (markedLevel e mid) =
        circleInclusion K (D.source_space.subset.trans hJK) := by
      apply ContinuousMap.ext
      intro x
      apply Subtype.ext
      exact D.middle x x.property
    exact Eq.mp (congrArg (fun k : C(D.source.space, K.space) =>
      Function.Injective (FundamentalGroup.map k a)) heq) hi
  have hJinj : ∀ x : J, Function.Injective (FundamentalGroup.map (circleInclusion K hJK) x) := by
    intro x
    let ej : J ≃ₜ D.source.space := Homeomorph.setCongr D.source_space.symm
    let ejC : C(J, D.source.space) := ⟨ej, ej.continuous⟩
    have hi := (hAinj (ej x)).comp (homeomorph_bijective ej x).1
    change Function.Injective ((FundamentalGroup.map
      (circleInclusion K (D.source_space.subset.trans hJK)) (ejC x)).comp
        (FundamentalGroup.map ejC x)) at hi
    rw [map_comp] at hi
    exact hi
  have hnewdis : Disjoint (endCircle (A := D.source) (f := D.map) false)
      (boundaryComplex 2 K).space := by
    apply hWB.mono_left
    rintro y ⟨⟨x, t⟩, ⟨hx, ht⟩, rfl⟩
    apply D.product.bijOn.mapsTo
    exact ⟨hx, (show t = (seamTime false : ℝ) from ht).symm ▸ (seamTime false).property⟩
  refine ⟨{
    remainder := T.cut.remainder
    finite_remainder := T.cut.finite_remainder
    manifold := T.cut.remainder_manifold
    orientable := hor.of_space_subset K T.cut.remainder T.cut.remainder_subset hK T.cut.remainder_manifold
    connected := hRpath.isConnected
    subset := T.cut.remainder_subset
    old_boundary := ?_
    remainder_injective := hRinj
    new_circle := endCircle (A := D.source) (f := D.map) false
    new_circle_sphere := end_circle D.product hA false
    new_circle_boundary := ActualCurveCutBoundaryInjection.end_boundary T false
    new_circle_disjoint := hnewdis
    core_injective := hJinj }⟩
  rw [T.cut.remainder_boundary]
  exact subset_union_left

end RauzyN4.SurfaceNonseparatingCut
