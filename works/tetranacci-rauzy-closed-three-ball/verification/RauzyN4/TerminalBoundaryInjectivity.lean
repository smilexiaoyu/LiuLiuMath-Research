import RauzyN4.MixedCoreDiskGeometry

/-! Whole-boundary injectivity from the actual component hypotheses.

Every loop in a polyhedral carrier stays in its actual connected component.
The componentwise hypotheses in BiIncompressible therefore imply injection
for the literal map from the entire (possibly disconnected) boundary, at
every actual boundary point. No connectedness instance is imposed on the
whole boundary and no component is discarded.
-/

noncomputable section
open Set Topology Classical
open scoped ContinuousMap
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear

namespace RauzyN4.TerminalBoundaryInjectivity

set_option autoImplicit false
set_option Elab.async false

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]

def componentInclusion (K : Geometry.SimplicialComplex ℝ E)
    (c : ConnectedComponents K.space) :
    C((connectedComponentComplex K c).space, K.space) :=
  ContinuousMap.inclusion (fun _ hx =>
    (iUnion_connectedComponentComplex_space K).subset (mem_iUnion.mpr ⟨c, hx⟩))

def componentPoint (K : Geometry.SimplicialComplex ℝ E) (x : K.space) :
    (connectedComponentComplex K (ConnectedComponents.mk x)).space :=
  ⟨x.val, by
    rw [connectedComponentComplex_mk, restrict_connectedComponentIn_space]
    exact mem_connectedComponentIn x.property⟩

/-- Restrict the actual loop, with its original parametrization and point. -/
theorem componentInclusion_surjective
    (K : Geometry.SimplicialComplex ℝ E) (x : K.space) :
    Function.Surjective (FundamentalGroup.map
      (componentInclusion K (ConnectedComponents.mk x)) (componentPoint K x)) := by
  intro g
  obtain ⟨p, rfl⟩ := Path.Homotopic.Quotient.mk_surjective g
  let f : unitInterval → E := fun t => (p t).val
  have hf : Continuous f := continuous_subtype_val.comp p.continuous
  have hsource : x.val ∈ range f := ⟨0, congrArg Subtype.val p.source⟩
  have hsubset : range f ⊆ K.space := by
    rintro _ ⟨t, rfl⟩
    exact (p t).property
  have hcomponent : range f ⊆
      (connectedComponentComplex K (ConnectedComponents.mk x)).space := by
    rw [connectedComponentComplex_mk, restrict_connectedComponentIn_space]
    exact (isConnected_range hf).isPreconnected.subset_connectedComponentIn
      hsource hsubset
  let q : Path (componentPoint K x) (componentPoint K x) := {
    toFun := fun t => ⟨f t, hcomponent ⟨t, rfl⟩⟩
    continuous_toFun := hf.subtype_mk _
    source' := Subtype.ext (congrArg (fun z : K.space => z.val) p.source)
    target' := Subtype.ext (congrArg (fun z : K.space => z.val) p.target)
  }
  refine ⟨Path.Homotopic.Quotient.mk q, ?_⟩
  change Path.Homotopic.Quotient.mk
    (q.map (componentInclusion K (ConnectedComponents.mk x)).continuous) =
      Path.Homotopic.Quotient.mk p
  congr 1

/-- Componentwise injection detects equality of arbitrary whole-carrier loops.
The only extra map here is the literal inclusion of the actual component. -/
theorem map_injective_of_componentwise
    {Y : Type} [TopologicalSpace Y]
    (K : Geometry.SimplicialComplex ℝ E) (f : C(K.space, Y))
    (h : ∀ (c : ConnectedComponents K.space)
      (x : (connectedComponentComplex K c).space),
      Function.Injective (FundamentalGroup.map (f.comp (componentInclusion K c)) x))
    (x : K.space) : Function.Injective (FundamentalGroup.map f x) := by
  let c := ConnectedComponents.mk x
  let y := componentPoint K x
  let j := componentInclusion K c
  have hj : Function.Surjective (FundamentalGroup.map j y) :=
    componentInclusion_surjective K x
  intro p q hpq
  obtain ⟨p', hp'⟩ := hj p
  obtain ⟨q', hq'⟩ := hj q
  have hpq' : FundamentalGroup.map (f.comp j) y p' =
      FundamentalGroup.map (f.comp j) y q' := by
    change Path.Homotopic.Quotient.map p' (f.comp j) =
      Path.Homotopic.Quotient.map q' (f.comp j)
    rw [Path.Homotopic.Quotient.map_comp, Path.Homotopic.Quotient.map_comp]
    change FundamentalGroup.map f x (FundamentalGroup.map j y p') =
      FundamentalGroup.map f x (FundamentalGroup.map j y q')
    rwa [hp', hq']
  have heq : p' = q' := h c y hpq'
  exact hp'.symm.trans ((congrArg (FundamentalGroup.map j y) heq).trans hq')

def boundaryInclusion {U : Set E} (C : MixedCoreGoal.MultiCoreIn U) :
    C((boundaryComplex 3 C.complex).space, C.carrier) :=
  ContinuousMap.inclusion (boundaryComplex_space_subset 3 C.complex)

theorem boundary_subset_exterior {U : Set E}
    (hdim : Module.finrank ℝ E = 3) (C : MixedCoreGoal.MultiCoreIn U) :
    (boundaryComplex 3 C.complex).space ⊆ U \ interior C.carrier := by
  intro x hx
  have hfront : x ∈ frontier C.carrier := by
    rw [frontier_space_eq_boundaryComplex_space_of_finrank hdim C.complex C.manifold]
    exact hx
  exact ⟨C.inside (boundaryComplex_space_subset 3 C.complex hx), hfront.2⟩

def boundaryExteriorInclusion {U : Set E}
    (hdim : Module.finrank ℝ E = 3) (C : MixedCoreGoal.MultiCoreIn U) :
    C((boundaryComplex 3 C.complex).space, ↑(U \ interior C.carrier)) :=
  ContinuousMap.inclusion (boundary_subset_exterior hdim C)

/-- The actual full-boundary map into the whole terminal is injective at every
boundary point, despite the boundary and terminal possibly being disconnected. -/
theorem whole_boundary_inner_injective {U : Set E}
    (C : MixedCoreGoal.MultiCoreIn U) (h : MixedCoreGoal.InnerIncompressible C)
    (x : (boundaryComplex 3 C.complex).space) :
    Function.Injective (FundamentalGroup.map (boundaryInclusion C) x) := by
  apply map_injective_of_componentwise (boundaryComplex 3 C.complex) (boundaryInclusion C)
  intro c y
  have heq : (boundaryInclusion C).comp
      (componentInclusion (boundaryComplex 3 C.complex) c) =
      EssentialDiskGoal.boundaryComponentInclusion C.complex c := by
    ext z
    rfl
  rw [heq]
  exact h c y

/-- The actual full-boundary map into the whole relative closed exterior is
injective at every boundary point; untouched core components remain excluded. -/
theorem whole_boundary_outer_injective {U : Set E}
    (hdim : Module.finrank ℝ E = 3) (C : MixedCoreGoal.MultiCoreIn U)
    (h : MixedCoreGoal.OuterIncompressible hdim C)
    (x : (boundaryComplex 3 C.complex).space) :
    Function.Injective (FundamentalGroup.map (boundaryExteriorInclusion hdim C) x) := by
  apply map_injective_of_componentwise (boundaryComplex 3 C.complex)
    (boundaryExteriorInclusion hdim C)
  intro c y
  have heq : (boundaryExteriorInclusion hdim C).comp
      (componentInclusion (boundaryComplex 3 C.complex) c) =
      ExteriorBoundaryInjectivity.boundaryComponentExteriorInclusion
        C.complex C.manifold hdim U C.inside c := by
    ext z
    rfl
  rw [heq]
  exact h c y

theorem whole_boundary_both_injective {U : Set E}
    (hdim : Module.finrank ℝ E = 3) (C : MixedCoreGoal.MultiCoreIn U)
    (h : MixedCoreGoal.BiIncompressible hdim C)
    (x : (boundaryComplex 3 C.complex).space) :
    Function.Injective (FundamentalGroup.map (boundaryInclusion C) x) ∧
      Function.Injective (FundamentalGroup.map (boundaryExteriorInclusion hdim C) x) :=
  ⟨whole_boundary_inner_injective C h.1 x, whole_boundary_outer_injective hdim C h.2 x⟩

end RauzyN4.TerminalBoundaryInjectivity
