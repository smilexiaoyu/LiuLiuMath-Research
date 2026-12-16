import RauzyN4.AnnularCocycleChoice
import RauzyN4.AnnularCoverLift

/-!
The selected cocycle now lifts an actual whole annular map.  A closed
edge-walk representative of its late free loop is supplied, but neither
a continuous late lift nor a continuous annular lift is assumed.  Both
are constructed, and the original map is recovered pointwise by the
actual covering projection.
-/

noncomputable section
open Set Topology Classical SimpleGraph
open scoped ContinuousMap unitInterval
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear

namespace RauzyN4.AnnularCocycleChoice

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {K : Geometry.SimplicialComplex ℝ E}

def lateLoop (H : C(I × loopCircle, K.space)) : freeLoop K.space :=
  ⟨fun z => H (1, z), H.continuous.comp (continuous_const.prodMk continuous_id)⟩

variable [FiniteDimensional ℝ E]

theorem exists_freeLoop_lift_of_zero_monodromy [Finite K.faces]
    (ε : SimplicialBoolCocycle K) {u : K.vertices}
    (p : (SimplicialComplex.edgeGraph K).Walk u u)
    (hzero : ε.walkMonodromy p = 0) :
    ∃ ell : C(loopCircle, ε.toBoolCocycle.toFiberBundleCore.TotalSpace),
      ∀ z, ε.toBoolCocycle.toFiberBundleCore.proj (ell z) = pathToCircle (walkPath p) z := by
  obtain ⟨Γ, hΓ⟩ := exists_closed_walkLift ε p hzero false
  refine ⟨pathToCircle Γ, ?_⟩
  intro z
  obtain ⟨t, rfl⟩ := unitInterval_to_loopCircle_surjective z
  simpa only [pathToCircle_coe] using hΓ t

/-- A homotopy from the specified late free loop to a zero-monodromy
walk supplies the missing late lift.  The covering homotopy theorem
then lifts the same entire annulus, without any disk-source assumption. -/
theorem exists_annular_lift_of_zero_monodromy [Finite K.faces]
    (ε : SimplicialBoolCocycle K)
    (H : C(I × loopCircle, K.space)) {u : K.vertices}
    (p : (SimplicialComplex.edgeGraph K).Walk u u)
    (hrep : (lateLoop H).Homotopic (pathToCircle (walkPath p)))
    (hzero : ε.walkMonodromy p = 0) :
    ∃ ell : C(loopCircle, ε.toBoolCocycle.toFiberBundleCore.TotalSpace),
      ∃ L : C(I × loopCircle, ε.toBoolCocycle.toFiberBundleCore.TotalSpace),
        (∀ q, ε.toBoolCocycle.toFiberBundleCore.proj (L q) = H q) ∧
        (∀ z, L (1, z) = ell z) ∧
        (∀ z, ε.toBoolCocycle.toFiberBundleCore.proj (ell z) = H (1, z)) := by
  obtain ⟨ell₀, hell₀⟩ := exists_freeLoop_lift_of_zero_monodromy ε p hzero
  obtain ⟨R⟩ := hrep
  have hseed : ∀ z, ε.toBoolCocycle.toFiberBundleCore.proj (ell₀ z) =
      R.toContinuousMap (1, z) := by
    intro z
    exact (hell₀ z).trans (R.apply_one z).symm
  obtain ⟨T, hT, _⟩ :=
    AnnularCoverLift.exists_lift_fixed_late ε.isCoveringMap R.toContinuousMap ell₀ hseed
  let ell : C(loopCircle, ε.toBoolCocycle.toFiberBundleCore.TotalSpace) :=
    ⟨fun z => T (0, z), T.continuous.comp (continuous_const.prodMk continuous_id)⟩
  have hell : ∀ z, ε.toBoolCocycle.toFiberBundleCore.proj (ell z) = H (1, z) := by
    intro z
    exact (hT (0, z)).trans (R.apply_zero z)
  obtain ⟨L, hL, hLlate⟩ :=
    AnnularCoverLift.exists_lift_fixed_late ε.isCoveringMap H ell hell
  exact ⟨ell, L, hL, hLlate, hell⟩

/-- One of three explicit cocycles gives a connected two-sheeted cover
and a pointwise lift of the entire prescribed annular map.  The only
cohomological input is independence of the two old cocycles. -/
theorem exists_connected_double_cover_lifting_annulus
    [Finite K.faces] [ConnectedSpace K.space]
    (ε η : SimplicialBoolCocycle K)
    (hε : ¬ ε.IsCoboundary) (hη : ¬ η.IsCoboundary)
    (hsum : ¬ (cocycleXor ε η).IsCoboundary)
    (H : C(I × loopCircle, K.space)) {u : K.vertices}
    (p : (SimplicialComplex.edgeGraph K).Walk u u)
    (hrep : (lateLoop H).Homotopic (pathToCircle (walkPath p))) :
    ∃ χ : SimplicialBoolCocycle K,
      ConnectedSpace χ.toBoolCocycle.toFiberBundleCore.TotalSpace ∧
      IsCoveringMap χ.toBoolCocycle.toFiberBundleCore.proj ∧
      (∀ x : K.space, Nat.card (χ.toBoolCocycle.toFiberBundleCore.proj ⁻¹' {x}) = 2) ∧
      ∃ L : C(I × loopCircle, χ.toBoolCocycle.toFiberBundleCore.TotalSpace),
        ∀ q, χ.toBoolCocycle.toFiberBundleCore.proj (L q) = H q := by
  obtain ⟨χ, hχ, hp, _⟩ := exists_noncoboundary_zero_on_walk ε η hε hη hsum p
  obtain ⟨ell, L, hL, _, _⟩ := exists_annular_lift_of_zero_monodromy χ H p hrep hp
  exact ⟨χ, χ.connectedSpace_iff.mpr hχ, χ.isCoveringMap, χ.card_fiber, L, hL⟩

end RauzyN4.AnnularCocycleChoice
