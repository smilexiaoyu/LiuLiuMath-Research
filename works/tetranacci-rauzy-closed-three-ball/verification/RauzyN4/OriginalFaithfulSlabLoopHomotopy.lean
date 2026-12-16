import RauzyN4.OriginalFaithfulSlabBoundaryInjection
import DifferentialGeometry.Topology.LoopSpace.FreeHomotopySurjection
import DifferentialGeometry.Topology.LoopSpace.BasedNaturality

/-!
The actual early-boundary epimorphism produces a continuous annular map
inside the SAME literal slab, with the prescribed late loop unchanged.
The exponent in Waldhausen's loop-transfer condition is exactly one.

This file does not assert that the annular map is embedded or proper on
its interior.  Those are separate geometric conclusions.
-/

noncomputable section
open Set Topology Classical
open scoped ContinuousMap unitInterval
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

namespace RauzyN4.BoundaryLoopHomotopy

/-- A genuine epimorphism at one basepoint transfers every free loop,
including the actual homotopy, into the source. -/
theorem exists_free_loop_of_surjective_fundamentalGroup
    {A X : Type*} [TopologicalSpace A] [TopologicalSpace X]
    [PathConnectedSpace X] (f : C(A, X)) (a : A)
    (hf : Function.Surjective (FundamentalGroup.map f a))
    (γ : freeLoop X) :
    ∃ δ : freeLoop A, (f.comp δ).Homotopic γ := by
  obtain ⟨β, hβγ⟩ := exists_basedCircle_free_homotopic (f a) γ
  let q := circleToPath β
  obtain ⟨u, hu⟩ := hf (Path.Homotopic.Quotient.mk q)
  obtain ⟨v⟩ := u
  have hv : (v.map f.continuous).Homotopic q := by
    apply Path.Homotopic.Quotient.eq.mp
    exact hu
  have hq : pathToCircle q = β.val := by
    ext θ
    obtain ⟨t, rfl⟩ := unitInterval_to_loopCircle_surjective θ
    exact pathToCircle_coe q t
  have hfree := pathToCircle_homotopic hv
  rw [pathToCircle_natural f a v, hq] at hfree
  exact ⟨pathToCircle v, hfree.trans hβγ⟩

end RauzyN4.BoundaryLoopHomotopy

namespace RauzyN4.OriginalFaithfulEndSystem

open SphericalCoreDomains OriginalPLSurfaceCore OriginalComplementComponents
open FiniteCapDecomposition
open OriginalFaithfulTailCollar GeometricEngulfingGoal

variable {O : Set SphereThree} {hO : ControlledDomain O} {p : SphereThree}
  {hp : p ∉ O}

/-- For the same selected system and the same slab, every prescribed
late-face loop is freely homotopic to a loop on the early face. -/
theorem System.exists_early_loop_homotopy (d : System O hO p hp)
    {j k : ℕ} (hjk : j < k) (i : Index O)
    (γ : freeLoop (d.newSurface k i)) :
    ∃ δ : freeLoop (d.newSurface j i),
      ((d.earlyBoundaryToSlab hjk i).comp δ).Homotopic
        ((d.lateBoundaryToSlab hjk i).comp γ) := by
  letI : PathConnectedSpace (d.slab j k i) :=
    isPathConnected_iff_pathConnectedSpace.mp (d.slab_pathConnected hjk i)
  obtain ⟨z, hz⟩ := (boundary_pathConnected (d.core j i) (d.newIndex j i)).nonempty
  let a : d.newSurface j i := ⟨coordinateChart p z, ⟨z, hz, rfl⟩⟩
  exact BoundaryLoopHomotopy.exists_free_loop_of_surjective_fundamentalGroup
    (d.earlyBoundaryToSlab hjk i) a (d.early_boundary_to_slab_bijective hjk i a).2
    ((d.lateBoundaryToSlab hjk i).comp γ)

/-- This is a continuous map from the actual cylinder, with exact end
values and values entirely in the literal original slab. -/
theorem System.exists_annular_map (d : System O hO p hp)
    {j k : ℕ} (hjk : j < k) (i : Index O)
    (γ : freeLoop (d.newSurface k i)) :
    ∃ δ : freeLoop (d.newSurface j i),
      ∃ H : C(I × loopCircle, d.slab j k i),
        (∀ θ, H (0, θ) = d.earlyBoundaryToSlab hjk i (δ θ)) ∧
        (∀ θ, H (1, θ) = d.lateBoundaryToSlab hjk i (γ θ)) := by
  obtain ⟨δ, ⟨H⟩⟩ := d.exists_early_loop_homotopy hjk i γ
  exact ⟨δ, H.toContinuousMap, H.apply_zero, H.apply_one⟩

/-- The original hypotheses produce both the compatible system and the
annular maps.  No caller-supplied geometric bridge or target statement
is assumed. -/
theorem original_terminal_annular_maps
    (O : Set SphereThree) (hO : ControlledDomain O) (p : SphereThree) (hp : p ∉ O)
    (hSF : ChartwiseSphereFilling O) (hno : ¬ BallEngulfing O p) :
    ∃ d : System O hO p hp, ∀ j k : ℕ, ∀ hjk : j < k, ∀ i : Index O,
      ∀ γ : freeLoop (d.newSurface k i),
        ∃ δ : freeLoop (d.newSurface j i),
          ∃ H : C(I × loopCircle, d.slab j k i),
            (∀ θ, H (0, θ) = d.earlyBoundaryToSlab hjk i (δ θ)) ∧
            (∀ θ, H (1, θ) = d.lateBoundaryToSlab hjk i (γ θ)) := by
  obtain ⟨d⟩ := exists_system O hO p hp hSF hno
  exact ⟨d, fun _ _ hjk i γ => d.exists_annular_map hjk i γ⟩

end RauzyN4.OriginalFaithfulEndSystem
