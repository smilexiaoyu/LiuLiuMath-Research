import RauzyN4.FrozenOriginalKernelCoverageGoal
import RauzyN4.CompactWholeMapHomotopy

/-! Actual controlled PL source neighborhoods for the same original kernel.

A compact closed-side reference image supplies one whole-map tolerance.
Every loop lying in a sufficiently small controlled ball is then carried
by a genuine connected finite PL core in that ball.  No statement about
the kernel of an arbitrarily enlarged core is used.
-/

noncomputable section
open Set Topology Classical
open scoped ContinuousMap
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear

namespace RauzyN4.OriginalKernelCoreNeighborhood
open R148ActualEuclideanBoundarySphere SameKernelHomotopyGoal SameKernelCommutatorGoal
open MixedCoreGoal MixedTraceCarriedLoops OriginalKernelCoverageGoal

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000

/-- The tolerance is uniform over every center of the specified compact
reference image and precedes the entire replacement source and map. -/
theorem compact_nullhomotopic_radius
    (inside : Bool) (O : Set Space3) (hO : IsOpen O)
    (K : Set Space3) (hK : IsCompact K) (hKN : K ⊆ closedSide inside ∩ O) :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ (c : ↥(closedSide inside ∩ O)), (c : Space3) ∈ K →
      ∀ (X : Type) [TopologicalSpace X] (h : C(X, ↥(openSide inside ∩ O))),
        (∀ x, dist (h x : Space3) (c : Space3) < δ) →
        ((localInclusion inside O).comp h).Nullhomotopic := by
  obtain ⟨δ, hδ, hclose⟩ := CompactWholeMapHomotopy.compact_whole_map_homotopy
    (closedSide inside) (OriginalDiskReplacement.closedSide_retraction inside)
    O hO K hK hKN
  refine ⟨δ, hδ, ?_⟩
  intro c hc X _ h hdist
  let f : C(X, ↥(closedSide inside ∩ O)) := ContinuousMap.const _ c
  obtain ⟨H, hfix⟩ := hclose X f ((localInclusion inside O).comp h)
    (fun _ => hc) hdist
  exact ⟨c, ⟨H.symm⟩⟩

/-- A compact connected set in an actual open set is contained in one
genuine connected finite PL core, selected from a produced PL neighborhood.
Connectedness of the ambient open set is not required. -/
theorem exists_connected_core
    (U : Set Space3) (hU : IsOpen U) (K : Set Space3)
    (hK : IsCompact K) (hKconn : IsConnected K) (hKU : K ⊆ U) :
    ∃ C : MultiCoreIn U, IsConnected C.carrier ∧ K ⊆ C.carrier := by
  obtain ⟨N, hNfin, hN, hKN, hNU⟩ :=
    OrdinaryPLCore.compact_PL_neighborhood (n := 2) (by simp) hK hU hKU
  letI : Finite N.faces := hNfin.to_subtype
  obtain ⟨c, hKc⟩ := InteriorCutComponents.exists_component_containing_connected_subset
    N hKconn (hKN.trans interior_subset)
  let C : MultiCoreIn U := {
    complex := connectedComponentComplex N c
    finite_faces := connectedComponentComplex_faces_finite N c
    manifold := hN.connectedComponentComplex c
    inside := (ActualCoreComponents.component_subset N c).trans hNU }
  exact ⟨C, isConnected_connectedComponentComplex_space N c, hKc⟩

/-- The entire actual loop, not only its vertices or its basepoint, is
carried by a finite connected PL core inside the prescribed open ball. -/
theorem loop_carried_by_small_core
    (A : Set Space3) (hA : IsOpen A) (c : Space3) (r : ℝ)
    (b : A) (q : Path b b) (hsmall : ∀ t, dist (q t : Space3) c < r) :
    ∃ C : MultiCoreIn A, IsConnected C.carrier ∧
      (∀ z : C.carrier, dist (z : Space3) c < r) ∧
      ∀ t, (q t : Space3) ∈ C.carrier := by
  let f : unitInterval → Space3 := fun t => (q t : Space3)
  have hf : Continuous f := continuous_subtype_val.comp q.continuous
  have hK : IsCompact (Set.range f) := isCompact_range hf
  have hKconn : IsConnected (Set.range f) := isConnected_range hf
  have hKU : Set.range f ⊆ A ∩ Metric.ball c r := by
    rintro z ⟨t, rfl⟩
    exact ⟨(q t).property, hsmall t⟩
  obtain ⟨D, hDconn, hKD⟩ := exists_connected_core
    (A ∩ Metric.ball c r) (hA.inter Metric.isOpen_ball) (Set.range f) hK hKconn hKU
  let C : MultiCoreIn A := {
    complex := D.complex
    finite_faces := D.finite_faces
    manifold := D.manifold
    inside := D.inside.trans inter_subset_left }
  refine ⟨C, hDconn, ?_, ?_⟩
  · intro z
    exact (D.inside z.property).2
  · intro t
    exact hKD ⟨t, rfl⟩

/-- Literal loop lifting to an actual containing core preserves its based
ambient class.  The specified original connector is retained exactly. -/
theorem transported_loop_in_core_image
    {A : Set Space3} (C : MultiCoreIn A) (a b : A) (q : Path b b)
    (β : Path a b) (hq : ∀ t, (q t : Space3) ∈ C.carrier) :
    ∃ (x : C.carrier) (βC : Path a (ContinuousMap.inclusion C.inside x))
      (γ : FundamentalGroup C.carrier x),
      transportedMap (ContinuousMap.inclusion C.inside) x βC γ =
        fundamentalGroupChangeBasepoint β (Path.Homotopic.Quotient.mk q) := by
  have hb : (b : Space3) ∈ C.carrier := by
    simpa only [q.source] using hq 0
  let x : C.carrier := ⟨b.val, hb⟩
  let qC : Path x x := {
    toFun := fun t => ⟨(q t).val, hq t⟩
    continuous_toFun := (continuous_subtype_val.comp q.continuous).subtype_mk _
    source' := Subtype.ext (congrArg (fun z : A => z.val) q.source)
    target' := Subtype.ext (congrArg (fun z : A => z.val) q.target) }
  have hmap : qC.map (ContinuousMap.inclusion C.inside).continuous = q := by
    ext t
    rfl
  refine ⟨x, β, Path.Homotopic.Quotient.mk qC, ?_⟩
  change fundamentalGroupChangeBasepoint β
      (FundamentalGroup.map (ContinuousMap.inclusion C.inside) x
        (Path.Homotopic.Quotient.mk qC)) =
    fundamentalGroupChangeBasepoint β (Path.Homotopic.Quotient.mk q)
  apply congrArg (fundamentalGroupChangeBasepoint β)
  change Path.Homotopic.Quotient.mk (qC.map (ContinuousMap.inclusion C.inside).continuous) =
    Path.Homotopic.Quotient.mk q
  rw [hmap]

end RauzyN4.OriginalKernelCoreNeighborhood
