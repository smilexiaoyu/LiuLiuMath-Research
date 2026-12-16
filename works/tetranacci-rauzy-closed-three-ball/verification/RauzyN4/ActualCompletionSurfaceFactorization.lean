import RauzyN4.ActualSurfaceNeighborhood
import RauzyN4.CompletionInteriorHomotopyEquivalence

/-! A collarless geometric factorization. The neighborhood and its actual
closed-surface retraction are constructed; the exact original pi1 map is
recovered by homotopy naturality and the proved original-inclusion isomorphism. -/
noncomputable section
open Set Topology
open scoped ContinuousMap unitInterval
open DifferentialGeometry.Topology
namespace RauzyN4.ActualCompletionSurfaceFactorization
open CompletionGluing CompletionBoundaryCharts CompletionBoundarySurfaceGoal
open CompletionBoundaryDecompositionGoal CompletionSurfaceFactorGoal
open OriginalKernelImageDetection
set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000

/-- The connector is the ACTUAL basepoint track of the supplied homotopy. -/
theorem homotopy_based_map {A Y : Type} [TopologicalSpace A] [TopologicalSpace Y]
    {f g : C(A,Y)} (H : f.Homotopy g) (a : A) (u : FundamentalGroup A a) :
    fundamentalGroupChangeBasepoint (H.evalAt a) (FundamentalGroup.map g a u) =
      FundamentalGroup.map f a u := by
  induction u using Path.Homotopic.Quotient.ind with
  | mk p =>
    have he :
        (Path.Homotopic.Quotient.mk (p.map f.continuous)).trans
            (Path.Homotopic.Quotient.mk (H.evalAt a)) =
          (Path.Homotopic.Quotient.mk (H.evalAt a)).trans
            (Path.Homotopic.Quotient.mk (p.map g.continuous)) :=
      Path.Homotopic.Quotient.eq.mpr (Path.Homotopic.map_trans_evalAt H p)
    change ((Path.Homotopic.Quotient.mk (H.evalAt a)).trans
      (Path.Homotopic.Quotient.mk (p.map g.continuous))).trans
        (Path.Homotopic.Quotient.symm (Path.Homotopic.Quotient.mk (H.evalAt a))) = _
    rw [← he,Path.Homotopic.Quotient.trans_assoc,
      Path.Homotopic.Quotient.trans_symm,Path.Homotopic.Quotient.trans_refl]
    rfl

/-- Every source, all its loops, and the original basepoint are retained. -/
theorem factor_through_actual_surface {X A : Type}
    [TopologicalSpace X] [TopologicalSpace A]
    (c : Completion X) (bc : BoundaryCharts halfInterior c)
    (i : ComponentIndex c) (D : SurfaceNeighborhood c i)
    (f : C(A,X)) (hf : ∀ a, c.inclusion (f a) ∈ D.domain) (a : A) :
    ∃ psi : FundamentalGroup ↥(componentSet c i) (surfaceLift D f hf a) →*
        FundamentalGroup X (f a),
      psi.comp (FundamentalGroup.map (surfaceLift D f hf) a) = FundamentalGroup.map f a := by
  let lift : C(A,↥D.domain) :=
    ⟨fun a => ⟨c.inclusion (f a),hf a⟩,
      (c.inclusion.continuous.comp f.continuous).subtype_mk _⟩
  let theta : C(A,↥(componentSet c i)) := surfaceLift D f hf
  let H : (c.inclusion.comp f).Homotopy ((componentVal c i).comp theta) :=
    D.homotopy.compContinuousMap lift
  let E : FundamentalGroup X (f a) ≃* FundamentalGroup c.Carrier (c.inclusion (f a)) :=
    MulEquiv.ofBijective (FundamentalGroup.map c.inclusion (f a))
      (CompletionInteriorHomotopyEquivalence.actual_inclusion_pi1_bijective c bc (f a))
  let psi := E.symm.toMonoidHom.comp
    ((fundamentalGroupChangeBasepoint (H.evalAt a)).toMonoidHom.comp
      (FundamentalGroup.map (componentVal c i) (theta a)))
  refine ⟨psi,?_⟩
  ext u
  apply E.injective
  change E (E.symm (fundamentalGroupChangeBasepoint (H.evalAt a)
    (FundamentalGroup.map (componentVal c i) (theta a)
      (FundamentalGroup.map theta a u)))) = E (FundamentalGroup.map f a u)
  rw [E.apply_symm_apply,map_comp_apply,homotopy_based_map]
  exact (map_comp_apply f c.inclusion a u).symm

theorem original_frozen_goal : FrozenActualSurfaceFactorizationGoal := by
  intro X _ c bc i
  obtain ⟨D⟩ := ActualSurfaceNeighborhood.exists_actual_surface_neighborhood c bc i
  refine ⟨D,?_⟩
  intro A _ f hf a
  exact factor_through_actual_surface c bc i D f hf a

end RauzyN4.ActualCompletionSurfaceFactorization
