import RauzyN4.OriginalFaithfulSlabBoundaryInjection

/-! Injective transition maps for the selected closed tails of the SAME
produced System.  This does not assert injectivity for every old original
exhaustion stage, surjectivity of a transition, or stability of an end. -/

noncomputable section
open Set Topology Classical
open scoped ContinuousMap
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear

namespace RauzyN4.OriginalFaithfulEndSystem

open SphericalCoreDomains FiniteCapDecomposition OriginalPLSurfaceCore OriginalComplementComponents
open OriginalFaithfulTailCollar GeometricEngulfingGoal
set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
local instance selectedTailTransitionsDecidableEq : DecidableEq R3Coordinates := Classical.decEq _

variable {O : Set SphereThree} {hO : ControlledDomain O} {p : SphereThree} {hp : p ∉ O}

/-- The literal inclusion of one selected closed tail into an earlier
selected closed tail, with nesting paid by the same System. -/
def System.selectedTailTransition (d : System O hO p hp)
    {j k : ℕ} (hjk : j < k) (i : Index O) :
    C(d.closedTail k i, d.closedTail j i) :=
  ContinuousMap.inclusion (d.closedTail_antitone i hjk.le)

theorem System.selected_tail_transition_triangle (d : System O hO p hp)
    {j k : ℕ} (hjk : j < k) (i : Index O) :
    (d.selectedTailTransition hjk i).comp (d.newBoundaryInclusion k i) =
      (d.slabInclusion j k i).comp (d.lateBoundaryToSlab hjk i) := by
  ext x
  rfl

universe u

private theorem injective_at_other_basepoint {X Y : Type u}
    [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X, Y)) {x y : X} (r : Path x y)
    (h : Function.Injective (FundamentalGroup.map f x)) :
    Function.Injective (FundamentalGroup.map f y) := by
  intro u v huv
  apply (fundamentalGroupChangeBasepoint r).injective
  apply h
  exact (fundamentalGroupChangeBasepoint_map f r u).symm.trans
    ((congrArg (fundamentalGroupChangeBasepoint (r.map f.continuous)) huv).trans
      (fundamentalGroupChangeBasepoint_map f r v))

/-- Actual injectivity for all source basepoints of the SAME selected
closed-tail transition.  The boundary-to-own-tail isomorphism cancels
against the new late-boundary-to-slab injection. -/
theorem System.selected_tail_transition_injective (d : System O hO p hp)
    {j k : ℕ} (hjk : j < k) (i : Index O) (x : d.closedTail k i) :
    Function.Injective (FundamentalGroup.map (d.selectedTailTransition hjk i) x) := by
  obtain ⟨z, hz⟩ := (boundary_pathConnected (d.core k i) (d.newIndex k i)).nonempty
  let b : d.newSurface k i := ⟨coordinateChart p z, ⟨z, hz, rfl⟩⟩
  let a := FundamentalGroup.map (d.newBoundaryInclusion k i) b
  let g := FundamentalGroup.map (d.lateBoundaryToSlab hjk i) b
  let q := FundamentalGroup.map (d.slabInclusion j k i) (d.lateBoundaryToSlab hjk i b)
  let f := FundamentalGroup.map (d.selectedTailTransition hjk i) (d.newBoundaryInclusion k i b)
  have ha : Function.Bijective a := d.new_boundary_bijective k i b
  have hg : Function.Injective g := d.late_boundary_to_slab_injective hjk i b
  have hq : Function.Injective q := (d.slab_inclusion_bijective hjk i _).1
  have triangle : f.comp a = q.comp g := by
    apply MonoidHom.ext
    intro u
    induction u using Path.Homotopic.Quotient.ind with
    | mk v => rfl
  have hf : Function.Injective f := by
    intro u v huv
    obtain ⟨u', rfl⟩ := ha.2 u
    obtain ⟨v', rfl⟩ := ha.2 v
    apply congrArg a
    apply hg
    apply hq
    exact (DFunLike.congr_fun triangle u').symm.trans
      (huv.trans (DFunLike.congr_fun triangle v'))
  have hpc : IsPathConnected (d.closedTail k i) := by
    rw [← d.closedTailWithin_image k i]
    exact (d.closedTailWithin_pathConnected k i).image continuous_subtype_val
  letI : PathConnectedSpace (d.closedTail k i) :=
    isPathConnected_iff_pathConnectedSpace.mp hpc
  exact injective_at_other_basepoint (d.selectedTailTransition hjk i)
    (PathConnectedSpace.somePath (d.newBoundaryInclusion k i b) x) hf

/-- No system is supplied by the caller.  The original hypotheses
produce the same selected closed tails and their literal monomorphisms. -/
theorem original_selected_tail_transitions_injective
    (O : Set SphereThree) (hO : ControlledDomain O) (p : SphereThree) (hp : p ∉ O)
    (hSF : ChartwiseSphereFilling O) (hno : ¬ BallEngulfing O p) :
    ∃ d : System O hO p hp, ∀ j k : ℕ, ∀ hjk : j < k, ∀ i : Index O,
      ∀ x : d.closedTail k i,
        Function.Injective (FundamentalGroup.map (d.selectedTailTransition hjk i) x) := by
  obtain ⟨d⟩ := exists_system O hO p hp hSF hno
  exact ⟨d, fun _ _ hjk i x => d.selected_tail_transition_injective hjk i x⟩

end RauzyN4.OriginalFaithfulEndSystem
