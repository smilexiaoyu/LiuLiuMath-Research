import RauzyN4.FrozenMixedCoreGoal
import RauzyN4.ActualComponentRemainder

/-! Actual whole-core disk production and exact component ownership.

The exterior construction retains the same nullhomotopy in the entire
exterior of a possibly disconnected finite core.  Component ownership is
then derived from connectedness; no sibling-avoidance assumption is added.
-/

noncomputable section
open Set Topology Classical
open scoped ContinuousMap
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear

namespace RauzyN4.MixedCoreDiskGeometry

open MixedCoreGoal ExteriorBoundaryInjectivity
set_option autoImplicit false
set_option Elab.async false

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]

/-- The previously paid compact-shell construction works without any
connectedness premise on the original core.  The disk avoids its whole carrier. -/
theorem whole_core_exterior_disk_of_nontrivial_kernel
    (U : Set E) (hU : IsOpen U) (hdim : Module.finrank ℝ E = 3)
    (C : MultiCoreIn U)
    (c : ConnectedComponents (boundaryComplex 3 C.complex).space)
    (x : (connectedComponentComplex (boundaryComplex 3 C.complex) c).space)
    (g : FundamentalGroup
      (connectedComponentComplex (boundaryComplex 3 C.complex) c).space x)
    (hg : g ≠ 1)
    (hnull : FundamentalGroup.map
      (boundaryComponentExteriorInclusion C.complex C.manifold hdim U C.inside c) x g = 1) :
    ∃ (D : Set E) (r : (Fin 3 → ℝ) → E),
      IsPLHomeomorphOn r (stdSimplex ℝ (Fin 3)) D ∧
      D ∩ C.carrier = r '' stdSimplexBoundary 2 ∧ D ⊆ U ∧
      ∃ hboundary : r '' stdSimplexBoundary 2 ⊆
          (connectedComponentComplex (boundaryComplex 3 C.complex) c).space,
        ¬ (ContinuousMap.inclusion hboundary).Nullhomotopic := by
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
  exact ⟨D, r, hr, hDN, hDR.trans hRU, hboundary, hnon⟩

/-- The owner of an actual boundary component is an actual connected core
component; the corresponding boundary carrier is exactly unchanged. -/
theorem exists_boundary_component_owner
    (N : Geometry.SimplicialComplex ℝ E) [Finite N.faces]
    (c : ConnectedComponents (boundaryComplex 3 N).space) :
    ∃ (a : ConnectedComponents N.space)
      (cA : ConnectedComponents (boundaryComplex 3 (connectedComponentComplex N a)).space),
      (connectedComponentComplex
        (boundaryComplex 3 (connectedComponentComplex N a)) cA).space =
          (connectedComponentComplex (boundaryComplex 3 N) c).space ∧
      (connectedComponentComplex (boundaryComplex 3 N) c).space ⊆
        (connectedComponentComplex N a).space := by
  letI : Finite (boundaryComplex 3 N).faces := (boundaryComplex_faces_finite 3 N).to_subtype
  let S := (connectedComponentComplex (boundaryComplex 3 N) c).space
  have hSconn : IsConnected S := isConnected_connectedComponentComplex_space _ c
  have hSbd : S ⊆ (boundaryComplex 3 N).space :=
    ActualCoreComponents.component_subset (boundaryComplex 3 N) c
  have hSN : S ⊆ N.space := hSbd.trans (boundaryComplex_space_subset 3 N)
  obtain ⟨a, hSA⟩ := InteriorCutComponents.exists_component_containing_connected_subset N hSconn hSN
  let A := connectedComponentComplex N a
  letI : Finite A.faces := (connectedComponentComplex_faces_finite N a).to_subtype
  letI : Finite (boundaryComplex 3 A).faces := (boundaryComplex_faces_finite 3 A).to_subtype
  have hSbdA : S ⊆ (boundaryComplex 3 A).space := by
    rw [ActualCoreComponents.boundary_component_space]
    exact fun x hx => ⟨hSbd hx, hSA hx⟩
  obtain ⟨cA, hScA⟩ := InteriorCutComponents.exists_component_containing_connected_subset
    (boundaryComplex 3 A) hSconn hSbdA
  have hsubOld : (connectedComponentComplex (boundaryComplex 3 A) cA).space ⊆
      (boundaryComplex 3 N).space := by
    intro x hx
    have hb := ActualCoreComponents.component_subset (boundaryComplex 3 A) cA hx
    exact ((ActualCoreComponents.boundary_component_space 3 N a).subset hb).1
  obtain ⟨x, hx⟩ := hSconn.nonempty
  have hback : (connectedComponentComplex (boundaryComplex 3 A) cA).space ⊆ S := by
    change _ ⊆ (connectedComponentComplex (boundaryComplex 3 N) c).space
    rw [connectedComponentComplex_space_eq_connectedComponentIn (boundaryComplex 3 N) c hx]
    exact IsPreconnected.subset_connectedComponentIn
      (isConnected_connectedComponentComplex_space (boundaryComplex 3 A) cA).isPreconnected
      (hScA hx) hsubOld
  exact ⟨a, cA, Subset.antisymm hback hScA, hSA⟩

theorem connected_subset_component_of_meets
    (N : Geometry.SimplicialComplex ℝ E) (a : ConnectedComponents N.space)
    {D : Set E} (hD : IsConnected D) (hDN : D ⊆ N.space)
    (hmeet : (D ∩ (connectedComponentComplex N a).space).Nonempty) :
    D ⊆ (connectedComponentComplex N a).space := by
  obtain ⟨x, hxD, hxA⟩ := hmeet
  rw [connectedComponentComplex_space_eq_connectedComponentIn N a hxA]
  exact hD.isPreconnected.subset_connectedComponentIn hxD hDN

/-- The actual rim is nonempty, independently of the parametrization. -/
theorem rim_nonempty (r : (Fin 3 → ℝ) → E) : (r '' stdSimplexBoundary 2).Nonempty := by
  have hcircle : IsPLSphere 1 (stdSimplexBoundary 2) := by
    rw [← simplexBoundary_stdVertices_space 1]
    exact isPLSphere_simplexBoundary_std 1
  exact hcircle.isConnected.nonempty.image r

/-- Transport essentiality through equality of the actual target carrier,
abstracting the containment proof before rewriting dependent map types. -/
theorem essential_rim_transport {J S T : Set E}
    (hST : S = T) (hJS : J ⊆ S)
    (hnon : ¬ (ContinuousMap.inclusion hJS).Nullhomotopic) :
    ∃ hJT : J ⊆ T, ¬ (ContinuousMap.inclusion hJT).Nullhomotopic := by
  let P : Set E → Prop := fun A =>
    ∃ hJA : J ⊆ A, ¬ (ContinuousMap.inclusion hJA).Nullhomotopic
  have hP : P S := ⟨hJS, hnon⟩
  exact Eq.mp (congrArg P hST) hP

end RauzyN4.MixedCoreDiskGeometry
