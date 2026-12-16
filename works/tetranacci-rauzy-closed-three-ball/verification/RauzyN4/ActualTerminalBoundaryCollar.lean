import RauzyN4.TerminalBoundaryInjectivity
import RauzyN4.TerminalFinitePLCollar
import RauzyN4.TerminalPLInteriorDensity
import DifferentialGeometry.Topology.PiecewiseLinear.SurfaceComplement
import DifferentialGeometry.Topology.VanKampen.TwoSidedCollarRestriction

/-! Produce a collar of the complete actual terminal boundary in the original U.

The finite PL neighborhood is used only to construct the collar.  Its range
lies in that neighborhood's interior, so the resulting collar is an open
embedding into the original ambient open set U.  No component is selected.
-/

noncomputable section
open Set Topology Classical
open scoped ContinuousMap
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear

namespace RauzyN4.ActualTerminalBoundaryCollar

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1500000

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]

/-- The definition of two-sidedness is componentwise.  Apply the Euclidean
surface theorem to every actual component, retaining the entire carrier. -/
theorem isTwoSided_whole_surface
    (L : Geometry.SimplicialComplex ℝ E) [Finite L.faces]
    (hL : IsCombinatorialManifold 2 L) (hdim : Module.finrank ℝ E = 3) :
    IsTwoSided L.space := by
  intro x hx
  let p : L.space := ⟨x, hx⟩
  let c := ConnectedComponents.mk p
  let A := connectedComponentComplex L c
  letI : Finite A.faces := (connectedComponentComplex_faces_finite L c).to_subtype
  have hA : IsCombinatorialManifold 2 A := hL.connectedComponentComplex c
  have hAc : IsConnected A.space := isConnected_connectedComponentComplex_space L c
  have hAsp : A.space = connectedComponentIn L.space x := by
    change (connectedComponentComplex L (ConnectedComponents.mk p)).space = _
    rw [connectedComponentComplex_mk, restrict_connectedComponentIn_space]
  have hxA : x ∈ A.space := hAsp.symm ▸ mem_connectedComponentIn hx
  have ht := hA.isTwoSided A hdim hAc x hxA
  rw [hAc.isPreconnected.connectedComponentIn hxA] at ht
  change ∃ V ∈ 𝓝ˢ (connectedComponentIn L.space x),
    ∀ W ∈ 𝓝ˢ (connectedComponentIn L.space x), W ⊆ V → IsConnected W →
      ¬IsPreconnected (W \ connectedComponentIn L.space x)
  simpa only [hAsp] using ht

theorem closure_interior_carrier
    (N : Geometry.SimplicialComplex ℝ E) [Finite N.faces]
    (hN : IsCombinatorialManifoldWithBoundary 3 N)
    (hdim : Module.finrank ℝ E = 3) : closure (interior N.space) = N.space := by
  have hdiff : N.space \ (boundaryComplex 3 N).space = interior N.space := by
    rw [← frontier_space_eq_boundaryComplex_space_of_finrank hdim N hN]
    ext x
    constructor
    · exact fun hx => (mem_interior_iff_notMem_frontier hx.1).mpr hx.2
    · exact fun hx => ⟨interior_subset hx, fun hf => hf.2 hx⟩
  apply Subset.antisymm (closure_minimal interior_subset (isPolyhedron_space N).isClosed)
  rw [← hdiff]
  exact TerminalPLInteriorDensity.carrier_subset_closure_boundary_compl 3 N hN

def boundaryToAmbient {U : Set E} (C : MixedCoreGoal.MultiCoreIn U) :
    C((boundaryComplex 3 C.complex).space, U) :=
  ContinuousMap.inclusion ((boundaryComplex_space_subset 3 C.complex).trans C.inside)

/-- The actual whole boundary has a two-sided collar inside the original U. -/
theorem exists_boundary_collar {U : Set E}
    (hdim : Module.finrank ℝ E = 3) (hU : IsOpen U)
    (C : MixedCoreGoal.MultiCoreIn U) :
    Nonempty (ThreeManifold.TwoSidedCollar (boundaryToAmbient C)) := by
  let L := boundaryComplex 3 C.complex
  letI : Finite L.faces := (boundaryComplex_faces_finite 3 C.complex).to_subtype
  have hL : IsCombinatorialManifold 2 L :=
    isCombinatorialManifold_boundaryComplex C.complex C.manifold
  obtain ⟨K, hKfin, hK, hCKint, hKU⟩ :=
    exists_isCombinatorialManifoldWithBoundary_neighborhood hdim
      (isPolyhedron_space C.complex).isCompact hU C.inside
  letI : Finite K.faces := hKfin.to_subtype
  have hLint : L.space ⊆ interior K.space :=
    (boundaryComplex_space_subset 3 C.complex).trans hCKint
  have hLK : L.space ⊆ K.space := hLint.trans interior_subset
  have hLB : Disjoint L.space (boundaryComplex 3 K).space := by
    rw [← frontier_space_eq_boundaryComplex_space_of_finrank hdim K hK]
    exact disjoint_left.mpr (fun _ hx hf => hf.2 (hLint hx))
  have htwoAmbient : IsTwoSided L.space := isTwoSided_whole_surface L hL hdim
  have htwo : IsTwoSided (((↑) : K.space → E) ⁻¹' L.space) :=
    htwoAmbient.preimage_of_isInducing Topology.IsInducing.subtypeVal (by
      rw [Subtype.range_val]
      exact subset_interior_iff_mem_nhdsSet.mp hLint)
  have hint : interior K.space ∈ 𝓝ˢ[K.space] L.space :=
    Filter.mem_inf_of_left (isOpen_interior.mem_nhdsSet.mpr hLint)
  obtain ⟨c, hc⟩ := TerminalFinitePLCollar.exists_twoSidedCollar_of_interior_surface hK
    hL hLK hLB htwo hint
  let P : Set K.space := ((↑) : K.space → E) ⁻¹' interior K.space
  have hP : c.range ⊆ P := by
    rintro x ⟨p, rfl⟩
    exact hc ⟨p, rfl⟩
  let d := c.codRestrict P hP
  let j : P ≃ₜ interior K.space :=
    Topology.IsEmbedding.subtypeVal.homeomorphOfSubsetRange (by
      rw [Subtype.range_val]
      exact interior_subset)
  let f : L.space × ℝ → E := Subtype.val ∘ j ∘ d.toFun
  have hf : Topology.IsOpenEmbedding f :=
    isOpen_interior.isOpenEmbedding_subtypeVal.comp
      (j.isOpenEmbedding.comp d.isOpenEmbedding_toFun)
  let cE : ThreeManifold.TwoSidedCollar (Subtype.val : L.space → E) := {
    toFun := f
    isOpenEmbedding_toFun := hf
    zero_eq := fun s => by
      change (c.toFun (s, 0)).val = s.val
      exact congrArg (fun z : K.space => z.val) (c.zero_eq s)
  }
  have hcU : cE.range ⊆ U := by
    rintro x ⟨p, rfl⟩
    exact hKU (c.toFun p).property
  exact ⟨cE.codRestrict U hcU⟩

end RauzyN4.ActualTerminalBoundaryCollar
