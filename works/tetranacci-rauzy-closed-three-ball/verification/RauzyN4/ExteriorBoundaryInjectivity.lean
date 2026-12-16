import RauzyN4.FrozenExteriorSaturationGoal
import RauzyN4.ExteriorNullhomotopyShell
import RauzyN4.ShellBoundaryComponentTransport

/-! Exterior saturation implies injectivity of the actual boundary maps.

The target is the entire literal closed exterior `U \ interior N.space`.
A nullhomotopy there is captured without moving its basepoint or its original
loop.  The accepted boundary Loop Theorem is applied to a finite exterior
shell, whose complete inner boundary is the complete boundary of N.  The
resulting disk therefore meets the whole N only in its essential rim.
-/

noncomputable section
open Set Topology Classical
open scoped ContinuousMap
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear

namespace RauzyN4.ExteriorBoundaryInjectivity

open ExteriorSaturationGoal
set_option autoImplicit false
set_option Elab.async false

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]

/-- The literal old boundary component lies in the literal closed exterior. -/
theorem boundaryComponent_subset_exterior
    (N : Geometry.SimplicialComplex ℝ E) [Finite N.faces]
    (hN : IsCombinatorialManifoldWithBoundary 3 N)
    (hdim : Module.finrank ℝ E = 3)
    (U : Set E) (hNU : N.space ⊆ U)
    (c : ConnectedComponents (boundaryComplex 3 N).space) :
    (connectedComponentComplex (boundaryComplex 3 N) c).space ⊆
      U \ interior N.space := by
  letI : Finite (boundaryComplex 3 N).faces :=
    (boundaryComplex_faces_finite 3 N).to_subtype
  intro y hy
  have hybd : y ∈ (boundaryComplex 3 N).space :=
    (iUnion_connectedComponentComplex_space (boundaryComplex 3 N)).subset
      (mem_iUnion.mpr ⟨c, hy⟩)
  have hyfront : y ∈ frontier N.space := by
    rw [frontier_space_eq_boundaryComplex_space_of_finrank hdim N hN]
    exact hybd
  exact ⟨hNU (boundaryComplex_space_subset 3 N hybd), hyfront.2⟩

/-- No comparison map is chosen: this is the original set inclusion. -/
def boundaryComponentExteriorInclusion
    (N : Geometry.SimplicialComplex ℝ E) [Finite N.faces]
    (hN : IsCombinatorialManifoldWithBoundary 3 N)
    (hdim : Module.finrank ℝ E = 3)
    (U : Set E) (hNU : N.space ⊆ U)
    (c : ConnectedComponents (boundaryComplex 3 N).space) :
    C((connectedComponentComplex (boundaryComplex 3 N) c).space,
      ↥(U \ interior N.space)) :=
  ContinuousMap.inclusion (boundaryComponent_subset_exterior N hN hdim U hNU c)

/-- A nontrivial kernel element of the actual exterior inclusion produces an
essential exterior disk for that same old component, avoiding the whole core.
Neither the finite shell nor its boundary-component identification is input. -/
theorem essential_exterior_disk_of_nontrivial_kernel
    (U : Set E) (hU : IsOpen U) (hdim : Module.finrank ℝ E = 3)
    (C : CoreIn U)
    (c : ConnectedComponents (boundaryComplex 3 C.complex).space)
    (x : (connectedComponentComplex (boundaryComplex 3 C.complex) c).space)
    (g : FundamentalGroup
      (connectedComponentComplex (boundaryComplex 3 C.complex) c).space x)
    (hg : g ≠ 1)
    (hnull : FundamentalGroup.map
      (boundaryComponentExteriorInclusion C.complex C.manifold hdim U C.inside c) x g = 1) :
    ∃ e : EssentialExteriorDisk C, e.component = c := by
  let N := C.complex
  let S := (connectedComponentComplex (boundaryComplex 3 N) c).space
  letI : Finite (boundaryComplex 3 N).faces :=
    (boundaryComplex_faces_finite 3 N).to_subtype
  have hSbd : S ⊆ (boundaryComplex 3 N).space := by
    intro y hy
    exact (iUnion_connectedComponentComplex_space (boundaryComplex 3 N)).subset
      (mem_iUnion.mpr ⟨c, hy⟩)
  let hSE : S ⊆ U \ interior N.space :=
    boundaryComponent_subset_exterior N C.manifold hdim U C.inside c
  obtain ⟨p, rfl⟩ := Path.Homotopic.Quotient.mk_surjective g
  change Path.Homotopic.Quotient.mk (p.map (continuous_inclusion hSE)) =
    Path.Homotopic.Quotient.mk (Path.refl (Set.inclusion hSE x)) at hnull
  obtain ⟨H⟩ := Path.Homotopic.Quotient.exact hnull
  let f : unitInterval × unitInterval → E := fun t => (H t : E)
  have hf : Continuous f := continuous_subtype_val.comp H.continuous
  have hcompact : IsCompact (range f) := isCompact_range hf
  have hCE : range f ⊆ U \ interior N.space := by
    rintro y ⟨t, rfl⟩
    exact (H t).property
  obtain ⟨K, R, hKfin, hRfin, hK, hR, _hNKint, hRU, hcapture,
      hinter, hboundaryR, hdis⟩ :=
    ExteriorNullhomotopyShell.exists_compact_exterior_shell
      N C.manifold hdim U hU C.inside (range f) hcompact hCE
  letI : Finite K.faces := hKfin.to_subtype
  letI : Finite R.faces := hRfin.to_subtype
  have hSR : S ⊆ R.space := fun y hy => (hinter.symm.subset (hSbd hy)).2
  have hnullR : FundamentalGroup.map (ContinuousMap.inclusion hSR) x
      (Path.Homotopic.Quotient.mk p) = 1 := by
    change Path.Homotopic.Quotient.mk (p.map (continuous_inclusion hSR)) =
      Path.Homotopic.Quotient.mk (Path.refl (Set.inclusion hSR x))
    apply Path.Homotopic.Quotient.eq.mpr
    refine ⟨{
      toFun := fun t => ⟨f t, hcapture ⟨t, rfl⟩⟩
      continuous_toFun := hf.subtype_mk _
      map_zero_left := fun t => Subtype.ext
        (congrArg (fun z : ↥(U \ interior N.space) => (z : E)) (H.apply_zero t))
      map_one_left := fun t => Subtype.ext
        (congrArg (fun z : ↥(U \ interior N.space) => (z : E)) (H.apply_one t))
      prop' := fun t y hy => Subtype.ext
        (congrArg (fun z : ↥(U \ interior N.space) => (z : E)) (H.eq_fst t hy))
    }⟩
  obtain ⟨γ, hγ, hγnull⟩ :=
    exists_non_nullhomotopic_freeLoop_of_nontrivial_fundamentalGroup_kernel
      (ContinuousMap.inclusion hSR) x (Path.Homotopic.Quotient.mk p) hg hnullR
  obtain ⟨cR, hcomponent⟩ :=
    ShellBoundaryComponentTransport.exists_old_boundary_component_in_shell
      N K R hboundaryR hdis c
  have hloop := RelativeSurfaceCore.pinned_loop_theorem R inferInstance hR
    (EssentialDiskBridge.orientable_of_actual_three_dimensional_embedding R hR hdim) cR
  -- Abstract the carrier before transporting it: the original Moise252 type
  -- contains continuity proofs specialized to cR, so rewriting that raw type
  -- would not produce a well-typed motive.
  let P : Set E → Prop := fun T =>
    ∀ (hsub : T ⊆ R.space) (δ : freeLoop ↥T),
      ((ContinuousMap.inclusion hsub).comp δ).Nullhomotopic →
      ¬ δ.Nullhomotopic →
      ∃ (D : Set E) (r : (Fin 3 → ℝ) → E),
        IsPLHomeomorphOn r (stdSimplex ℝ (Fin 3)) D ∧
        D ⊆ R.space ∧ D ∩ (boundaryComplex 3 R).space = r '' stdSimplexBoundary 2 ∧
        ∃ hboundary : r '' stdSimplexBoundary 2 ⊆ T,
          ¬ (ContinuousMap.inclusion hboundary).Nullhomotopic
  have hloop' : P (connectedComponentComplex (boundaryComplex 3 R) cR).space := hloop
  have hloopS : P S := Eq.mp (congrArg P hcomponent) hloop'
  obtain ⟨D, r, hr, hDR, hDbd, hboundary, hnon⟩ := hloopS hSR γ hγnull hγ
  have hDN : D ∩ N.space = r '' stdSimplexBoundary 2 := by
    apply Subset.antisymm
    · rintro y ⟨hyD, hyN⟩
      apply hDbd.subset
      refine ⟨hyD, ?_⟩
      rw [hboundaryR]
      exact Or.inr (hinter.subset ⟨hyN, hDR hyD⟩)
    · intro y hy
      exact ⟨(hDbd.symm.subset hy).1,
        boundaryComplex_space_subset 3 N (hSbd (hboundary hy))⟩
  exact ⟨{
    disk := D
    parametrization := r
    component := c
    homeomorph := hr
    intersection := hDN
    rim := hboundary
    essential := hnon
    inside := hDR.trans hRU
  }, rfl⟩

/-- A saturated core has injective maps from every actual boundary component
to its entire original exterior, at every original basepoint. -/
theorem exterior_saturated_boundary_injective
    (U : Set E) (hU : IsOpen U) (hdim : Module.finrank ℝ E = 3)
    (C : CoreIn U) (hsat : ExteriorSaturated C)
    (c : ConnectedComponents (boundaryComplex 3 C.complex).space)
    (x : (connectedComponentComplex (boundaryComplex 3 C.complex) c).space) :
    Function.Injective (FundamentalGroup.map
      (boundaryComponentExteriorInclusion C.complex C.manifold hdim U C.inside c) x) := by
  apply (injective_iff_map_eq_one _).mpr
  intro g hnull
  by_contra hg
  obtain ⟨e, _⟩ := essential_exterior_disk_of_nontrivial_kernel U hU hdim C c x g hg hnull
  exact hsat ⟨e⟩

end RauzyN4.ExteriorBoundaryInjectivity
