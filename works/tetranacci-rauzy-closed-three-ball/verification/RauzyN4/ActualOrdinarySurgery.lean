import RauzyN4.OrdinaryBasedImage
import RauzyN4.MixedTraceStepImage

/-! Ordinary source images of one actual surgery, with coordinated paths.

The old source has one given point and one given ambient connector. Every
new connector is explicitly built from that connector and paths inside the
old source. The inner branches use the paid actual reconstruction; an outer
handle uses its actual quotient map. No independence of an extra loop is
asserted.
-/

noncomputable section
open Set Topology Classical
open scoped ContinuousMap
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear

namespace RauzyN4.ActualOrdinarySurgery

open MixedTraceCarriedLoops OrdinaryBasedImage HandleReconstructionGoal ExteriorHandlePi1
set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
variable {N : Geometry.SimplicialComplex ℝ E} [Finite N.faces]
  {D U : Set E} {r : (Fin 3 → ℝ) → E}
variable {X : Type} [TopologicalSpace X] {b : X}

/-- Reanchoring takes place inside the original finite connected core. -/
def withinCorePath (hN : IsConnected N.space) (x y : N.space) : Path x y := by
  letI : LocallyPathConnectedSpace N.space :=
    InteriorHandlePi1.locallyPathConnectedSpace_finite_complex N
  letI : ConnectedSpace N.space := isConnected_iff_connectedSpace.mp hN
  letI : PathConnectedSpace N.space := PathConnectedSpace.of_locallyPathConnectedSpace
  exact PathConnectedSpace.somePath x y

/-- The extra loop records both the old connector and its actual extension
inside the selected old component, together with the paid source generator. -/
def CoordinatedInnerLoopOrigin
    (d : InteriorCompressionGoal.ActualInteriorCompressionData N D U r)
    (f : C(N.space, X)) (x : N.space) (α : Path b (f x))
    (g : FundamentalGroup X b) : Prop :=
  IsConnected d.cut.space ∧
  ∃ (y : d.cut.space) (q : Path x (cutInclusion d y))
    (ξ : FundamentalGroup N.space (cutInclusion d y)),
    Subgroup.closure (Set.range (FundamentalGroup.map (cutInclusion d) y) ∪ {ξ}) = ⊤ ∧
    transportedMap f (cutInclusion d y) (α.trans (q.map f.continuous)) ξ = g

/-- One connected cut supplies one fixed new source and exactly the image
of the same paid source loop. The old ambient connector is retained. -/
theorem nonseparating_based_image (hN : IsConnected N.space)
    (d : InteriorCompressionGoal.ActualInteriorCompressionData N D U r)
    (hcut : IsConnected d.cut.space)
    (f : C(N.space, X)) (x : N.space) (α : Path b (f x)) :
    ∃ (y : d.cut.space) (q : Path x (cutInclusion d y))
      (ξ : FundamentalGroup N.space (cutInclusion d y)),
      Subgroup.closure (Set.range (FundamentalGroup.map (cutInclusion d) y) ∪ {ξ}) = ⊤ ∧
      Subgroup.closure
        (Set.range (transportedMap (f.comp (cutInclusion d)) y
          (α.trans (q.map f.continuous))) ∪
          {transportedMap f (cutInclusion d y) (α.trans (q.map f.continuous)) ξ}) =
        (transportedMap f x α).range := by
  obtain ⟨yv, hyv⟩ := hcut.nonempty
  let y : d.cut.space := ⟨yv, hyv⟩
  let q : Path x (cutInclusion d y) := withinCorePath hN x (cutInclusion d y)
  let β : Path b (f (cutInclusion d y)) := α.trans (q.map f.continuous)
  obtain ⟨ξ, hξ⟩ := HandleReconstructionCertified.nonseparating_conclusion d hcut y
  have hi := OrdinaryBasedImage.closure_composed_range_union_singleton_eq_range
    (FundamentalGroup.map (cutInclusion d) y)
    (transportedMap f (cutInclusion d y) β) ξ hξ
  rw [transportedMap_comp_hom] at hi
  refine ⟨y, q, ξ, hξ, ?_⟩
  exact hi.trans (range_transport_reanchor f q α).symm

/-- A list version exposes the one-loop bound and its coordinated origin.
It is still an ordinary subgroup image identity. -/
theorem nonseparating_based_image_list (hN : IsConnected N.space)
    (d : InteriorCompressionGoal.ActualInteriorCompressionData N D U r)
    (hcut : IsConnected d.cut.space)
    (f : C(N.space, X)) (x : N.space) (α : Path b (f x)) :
    ∃ (y : d.cut.space) (q : Path x (cutInclusion d y))
      (L : List (FundamentalGroup X b)),
      L.length = 1 ∧ (∀ g ∈ L, CoordinatedInnerLoopOrigin d f x α g) ∧
      Subgroup.closure
        (Set.range (transportedMap (f.comp (cutInclusion d)) y
          (α.trans (q.map f.continuous))) ∪ MixedTraceStepImage.loopSet L) =
        (transportedMap f x α).range := by
  obtain ⟨y, q, ξ, hξ, hi⟩ := nonseparating_based_image hN d hcut f x α
  let γ := transportedMap f (cutInclusion d y) (α.trans (q.map f.continuous)) ξ
  refine ⟨y, q, [γ], by simp, ?_, ?_⟩
  · intro g hg
    obtain rfl := List.mem_singleton.mp hg
    exact ⟨hcut, y, q, ξ, hξ, rfl⟩
  · simpa only [MixedTraceStepImage.loopSet_singleton] using hi

/-- Both actual cut components remain present. The second connector is the
first connector followed by the mapped, paid separating path. -/
theorem separating_based_image (hN : IsConnected N.space)
    (d : InteriorCompressionGoal.ActualInteriorCompressionData N D U r)
    (c₀ c₁ : ConnectedComponents d.cut.space) (hne : c₀ ≠ c₁)
    (h₀ : ∀ z : CoreBall,
      (simplexPrismHomeomorph d.prism_homeomorph (0, z) : E) ∈
        (connectedComponentComplex d.cut c₀).space)
    (h₁ : ∀ z : CoreBall,
      (simplexPrismHomeomorph d.prism_homeomorph (1, z) : E) ∈
        (connectedComponentComplex d.cut c₁).space)
    (f : C(N.space, X)) (x : N.space) (α : Path b (f x)) :
    d.cut.space = (connectedComponentComplex d.cut c₀).space ∪
        (connectedComponentComplex d.cut c₁).space ∧
    ∃ (y₀ : (connectedComponentComplex d.cut c₀).space)
      (y₁ : (connectedComponentComplex d.cut c₁).space)
      (q₀ : Path x (componentInclusion d c₀ y₀))
      (q : Path (componentInclusion d c₀ y₀) (componentInclusion d c₁ y₁)),
      Subgroup.closure
        (Set.range (FundamentalGroup.map (componentInclusion d c₀) y₀) ∪
          Set.range ((fundamentalGroupChangeBasepoint q).toMonoidHom.comp
            (FundamentalGroup.map (componentInclusion d c₁) y₁))) = ⊤ ∧
      Subgroup.closure
        (Set.range (transportedMap (f.comp (componentInclusion d c₀)) y₀
          (α.trans (q₀.map f.continuous))) ∪
          Set.range (transportedMap (f.comp (componentInclusion d c₁)) y₁
            ((α.trans (q₀.map f.continuous)).trans (q.map f.continuous)))) =
        (transportedMap f x α).range := by
  letI : Finite d.cut.faces := d.finite_faces.to_subtype
  refine ⟨ActualCutComponentPair.cut_eq_union_of_actual_caps hN d c₀ c₁ h₀ h₁, ?_⟩
  obtain ⟨yv₀, hyv₀⟩ :=
    (isConnected_connectedComponentComplex_space d.cut c₀).nonempty
  obtain ⟨yv₁, hyv₁⟩ :=
    (isConnected_connectedComponentComplex_space d.cut c₁).nonempty
  let y₀ : (connectedComponentComplex d.cut c₀).space := ⟨yv₀, hyv₀⟩
  let y₁ : (connectedComponentComplex d.cut c₁).space := ⟨yv₁, hyv₁⟩
  let q₀ : Path x (componentInclusion d c₀ y₀) :=
    withinCorePath hN x (componentInclusion d c₀ y₀)
  let β : Path b (f (componentInclusion d c₀ y₀)) := α.trans (q₀.map f.continuous)
  obtain ⟨q, e, he₀, he₁⟩ :=
    ActualSeparatingReconstruction.separating_conclusion hN d c₀ c₁ hne h₀ h₁ y₀ y₁
  have hgen := AlgebraImageGeneration.closure_ranges_of_bool_coprod_equiv
    (DifferentialGeometry.Topology.VanKampen.fundamentalGroupSourceFactor y₀ y₁) e
  rw [he₀, he₁] at hgen
  have hi := OrdinaryBasedImage.closure_composed_ranges_eq_range
    (FundamentalGroup.map (componentInclusion d c₀) y₀)
    ((fundamentalGroupChangeBasepoint q).toMonoidHom.comp
      (FundamentalGroup.map (componentInclusion d c₁) y₁))
    (transportedMap f (componentInclusion d c₀ y₀) β) hgen
  have hright :
      (transportedMap f (componentInclusion d c₀ y₀) β).comp
        ((fundamentalGroupChangeBasepoint q).toMonoidHom.comp
          (FundamentalGroup.map (componentInclusion d c₁) y₁)) =
        transportedMap (f.comp (componentInclusion d c₁)) y₁
          (β.trans (q.map f.continuous)) := by
    ext γ
    change transportedMap f (componentInclusion d c₀ y₀) β
      (fundamentalGroupChangeBasepoint q
        (FundamentalGroup.map (componentInclusion d c₁) y₁ γ)) = _
    rw [transportedMap_reanchor, transportedMap_comp]
  rw [hright, transportedMap_comp_hom] at hi
  exact ⟨y₀, y₁, q₀, q, hgen, hi.trans (range_transport_reanchor f q₀ α).symm⟩

/-- The ordinary origin retains the previous geometric origin as well. -/
theorem coordinated_origin_forget
    (d : InteriorCompressionGoal.ActualInteriorCompressionData N D U r)
    {b : U} (x : N.space) (α : Path b (ActualAmbientHandleImage.coreToAmbient d x))
    {g : FundamentalGroup U b}
    (h : CoordinatedInnerLoopOrigin d (ActualAmbientHandleImage.coreToAmbient d) x α g) :
    MixedTraceStepImage.InnerLoopOrigin d b g := by
  obtain ⟨hc, y, q, ξ, hξ, hg⟩ := h
  exact ⟨hc, y, α.trans (q.map (ActualAmbientHandleImage.coreToAmbient d).continuous),
    ξ, hξ, hg⟩

section Exterior

/-- The actual old-to-new carrier inclusion of the exterior handle. -/
def exteriorInclusion (d : ExteriorHandleGoal.ActualExteriorHandleData N D U r) :
    C(N.space, d.complex.space) :=
  ContinuousMap.inclusion
    ((subset_union_left : N.space ⊆ N.space ∪ d.ball).trans d.union_eq.symm.subset)

private theorem surjective_inclusion_of_target_eq
    {S T R : Set E} (hST : S ⊆ T) (hTR : T = R) (x : S)
    (h : Function.Surjective (FundamentalGroup.map (ContinuousMap.inclusion hST) x)) :
    Function.Surjective
      (FundamentalGroup.map (ContinuousMap.inclusion (hST.trans hTR.subset)) x) := by
  subst R
  exact h

/-- Surjectivity is transported from the actual union carrier; no quotient
property is supplied by the caller. -/
theorem exteriorInclusion_surjective
    (d : ExteriorHandleGoal.ActualExteriorHandleData N D U r) (x : N.space) :
    Function.Surjective (FundamentalGroup.map (exteriorInclusion d) x) :=
  surjective_inclusion_of_target_eq subset_union_left d.union_eq.symm x (d.surjective x)

/-- The outer step changes neither the ambient connector nor the ordinary
source image. Its new basepoint is the image of the old point. -/
theorem outer_based_image
    (d : ExteriorHandleGoal.ActualExteriorHandleData N D U r)
    (f : C(d.complex.space, X)) (x : N.space)
    (α : Path b (f (exteriorInclusion d x))) :
    (transportedMap (f.comp (exteriorInclusion d)) x α).range =
      (transportedMap f (exteriorInclusion d x) α).range :=
  range_transport_of_surjective_map f (exteriorInclusion d) x α
    (exteriorInclusion_surjective d x)

theorem outer_based_image_no_extra
    (d : ExteriorHandleGoal.ActualExteriorHandleData N D U r)
    (f : C(d.complex.space, X)) (x : N.space)
    (α : Path b (f (exteriorInclusion d x))) :
    Subgroup.closure
      (Set.range (transportedMap f (exteriorInclusion d x) α) ∪
        MixedTraceStepImage.loopSet ([] : List (FundamentalGroup X b))) =
      (transportedMap (f.comp (exteriorInclusion d)) x α).range := by
  rw [MixedTraceStepImage.loopSet_nil, union_empty]
  exact (closure_subgroup (transportedMap f (exteriorInclusion d x) α).range).trans
    (outer_based_image d f x α).symm

end Exterior

end RauzyN4.ActualOrdinarySurgery
