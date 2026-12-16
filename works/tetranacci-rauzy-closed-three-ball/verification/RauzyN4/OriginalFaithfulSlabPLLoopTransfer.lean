import RauzyN4.OriginalFaithfulSlabLoopHomotopy

/-!
The actual early-boundary epimorphism and paid simplicial approximation
produce a PL early representative on any specified finite PL circle
source.  The given target loop is retained pointwise.  No simplicity
of the early loop is asserted or assumed.
-/

noncomputable section
open Set Topology Classical
open scoped ContinuousMap unitInterval
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear

namespace RauzyN4.OriginalFaithfulEndSystem

open SphericalCoreDomains OriginalPLSurfaceCore OriginalComplementComponents
open OriginalFaithfulTailCollar

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
local instance slabPLLoopTransferDecidableEq : DecidableEq R3Coordinates := Classical.decEq _

variable {O : Set SphereThree} {hO : ControlledDomain O} {p : SphereThree}
  {hp : p ∉ O} {d : System O hO p hp} {j k : ℕ} {i : Index O}

/-- The same actual slab supplies a PL early representative for every
specified loop, without changing the latter or its parametrization. -/
theorem SlabTriangulation.exists_early_pl_loop_homotopy
    (N : SlabTriangulation d j k i) (hjk : j < k)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (J : Geometry.SimplicialComplex ℝ E) [Finite J.faces]
    (e : loopCircle ≃ₜ J.space) (γ : C(J.space, N.complex.space)) :
    ∃ δ : E → R3Coordinates,
      IsPiecewiseAffineOn δ J.space ∧
      MapsTo δ J.space (d.slabBoundaryComplex j k i false).space ∧
      ∃ H : C(I × J.space, N.complex.space),
        (∀ x : J.space, (H (0, x)).val = δ x) ∧
        (∀ x : J.space, H (1, x) = γ x) := by
  let L := connectedComponentComplex (boundaryComplex 3 N.complex) (N.boundaryEquiv false)
  letI : Finite (boundaryComplex 3 N.complex).faces :=
    (boundaryComplex_faces_finite 3 N.complex).to_subtype
  letI : Finite L.faces := (connectedComponentComplex_faces_finite _ _).to_subtype
  letI : PathConnectedSpace N.complex.space :=
    isPathConnected_iff_pathConnectedSpace.mp
      (SimplicialComplex.isPathConnected_geometricSpace N.complex N.connected)
  let c : C(L.space, N.complex.space) :=
    EssentialDiskGoal.boundaryComponentInclusion N.complex (N.boundaryEquiv false)
  obtain ⟨a, ha⟩ :=
    (isConnected_connectedComponentComplex_space (boundaryComplex 3 N.complex)
      (N.boundaryEquiv false)).nonempty
  obtain ⟨β, hβ⟩ :=
    BoundaryLoopHomotopy.exists_free_loop_of_surjective_fundamentalGroup c ⟨a, ha⟩
      (N.early_boundary_bijective hjk ⟨a, ha⟩).2
      (γ.comp (e : C(loopCircle, J.space)))
  obtain ⟨δ, hδ, hδmap, hβδ⟩ :=
    exists_isPiecewiseAffineOn_freeLoop_homotopic J L e β (by norm_num : (0 : ℝ) < 1)
  let D : C(J.space, L.space) :=
    ⟨fun x => ⟨δ x, hδmap x.property⟩,
      hδ.continuousOn.domRestrict.subtype_mk _⟩
  change β.Homotopic (D.comp (e : C(loopCircle, J.space))) at hβδ
  have hcircle : (c.comp (D.comp (e : C(loopCircle, J.space)))).Homotopic
      (γ.comp (e : C(loopCircle, J.space))) :=
    ((ContinuousMap.Homotopic.refl c).comp hβδ).symm.trans hβ
  have hsource := hcircle.comp
    (ContinuousMap.Homotopic.refl (e.symm : C(J.space, loopCircle)))
  have hleft : (c.comp (D.comp (e : C(loopCircle, J.space)))).comp
      (e.symm : C(J.space, loopCircle)) = c.comp D := by
    apply ContinuousMap.ext
    intro x
    change c (D (e (e.symm x))) = c (D x)
    rw [e.apply_symm_apply]
  have hright : (γ.comp (e : C(loopCircle, J.space))).comp
      (e.symm : C(J.space, loopCircle)) = γ := by
    apply ContinuousMap.ext
    intro x
    change γ (e (e.symm x)) = γ x
    rw [e.apply_symm_apply]
  rw [hleft, hright] at hsource
  obtain ⟨H⟩ := hsource
  refine ⟨δ, hδ, fun x hx => (N.boundary_eq false).subset (hδmap hx),
    H.toContinuousMap, ?_, H.apply_one⟩
  intro x
  exact congrArg Subtype.val (H.apply_zero x)

end RauzyN4.OriginalFaithfulEndSystem
