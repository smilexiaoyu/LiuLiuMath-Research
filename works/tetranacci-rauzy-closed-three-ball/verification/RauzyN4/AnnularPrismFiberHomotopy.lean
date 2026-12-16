import RauzyN4.AnnularPrismBandHomotopy

/-!
An actual specified slice of a closed product cylinder is a homotopy
equivalence.  In particular, either specified rim of an actual annulus
is paid on fundamental groups by its original product parametrization.
The inverse is the actual fiber projection and the homotopy is explicit.
-/

noncomputable section
open Set Topology Classical
open scoped ContinuousMap
open DifferentialGeometry.Topology DifferentialGeometry.Topology.VanKampen

namespace RauzyN4.AnnularPrismFiberHomotopy

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

variable {A : Type*} [TopologicalSpace A]

def projection : C(A × unitInterval, A) := ⟨Prod.fst, continuous_fst⟩

def slice (s : unitInterval) : C(A, A × unitInterval) :=
  ⟨fun a => (a, s), continuous_id.prodMk continuous_const⟩

private def time (s u t : unitInterval) : unitInterval := by
  let r : ℝ := (1 - (u : ℝ)) * (s : ℝ) + (u : ℝ) * (t : ℝ)
  have hr : r ∈ Icc (0 : ℝ) 1 := by
    simpa only [r, smul_eq_mul] using
      (convex_Icc (0 : ℝ) 1 : Convex ℝ (Icc (0 : ℝ) 1)) s.property t.property
        (sub_nonneg.mpr u.property.2) u.property.1 (by ring)
  exact ⟨r, hr⟩

private theorem continuous_time (s : unitInterval) :
    Continuous (fun q : unitInterval × (A × unitInterval) => time s q.1 q.2.2) := by
  apply Continuous.subtype_mk
  change Continuous (fun q : unitInterval × (A × unitInterval) =>
    (1 - (q.1 : ℝ)) * (s : ℝ) + (q.1 : ℝ) * (q.2.2 : ℝ))
  fun_prop

/-- The entire original closed cylinder is deformed to the specified
slice; no open-neighborhood replacement is introduced. -/
def sliceProjectionHomotopy (s : unitInterval) :
    ((slice (A := A) s).comp projection).Homotopy
      (ContinuousMap.id (A × unitInterval)) where
  toFun q := (q.2.1, time s q.1 q.2.2)
  continuous_toFun := (continuous_fst.comp continuous_snd).prodMk (continuous_time s)
  map_zero_left x := by
    refine Prod.ext rfl ?_
    apply Subtype.ext
    simp [time, slice, projection]
  map_one_left x := by
    refine Prod.ext rfl ?_
    apply Subtype.ext
    simp [time]

def sliceHomotopyEquiv (s : unitInterval) : A ≃ₕ (A × unitInterval) where
  toFun := slice s
  invFun := projection
  left_inv := by
    have heq : projection.comp (slice (A := A) s) = ContinuousMap.id A := rfl
    rw [heq]
  right_inv := ⟨sliceProjectionHomotopy s⟩

variable {X : Type*} [TopologicalSpace X] {W : Set X}
  (e : (A × unitInterval) ≃ₜ W)

/-- The literal marked level in the actual cylinder carrier. -/
def markedLevel (s : unitInterval) : C(A, W) :=
  ⟨fun a => e (a, s), e.continuous.comp (continuous_id.prodMk continuous_const)⟩

/-- The actual level inclusion, with the original parametrization. -/
def markedLevelHomotopyEquiv (s : unitInterval) : A ≃ₕ W :=
  (sliceHomotopyEquiv s).trans e.toHomotopyEquiv

theorem markedLevelHomotopyEquiv_toFun (s : unitInterval) :
    (markedLevelHomotopyEquiv e s).toFun = markedLevel e s := by
  apply ContinuousMap.ext
  intro a
  rfl

/-- A specified early or late rim of an actual annulus induces an
isomorphism, based at its specified actual point. -/
theorem fundamentalGroup_markedLevel_bijective (s : unitInterval) (a : A) :
    Function.Bijective (FundamentalGroup.map (markedLevel e s) a) := by
  have h := fundamentalGroup_mapOfEq_bijective_of_homotopyEquiv
    (markedLevelHomotopyEquiv e s) a (markedLevel e s a) rfl
  change Function.Bijective (FundamentalGroup.mapOfEq (markedLevel e s) rfl) at h
  have hmaps : FundamentalGroup.mapOfEq (markedLevel e s) rfl =
      FundamentalGroup.map (markedLevel e s) a := by
    apply MonoidHom.ext
    intro p
    simp only [FundamentalGroup.mapOfEq_apply, Path.Homotopic.Quotient.cast_rfl_rfl]
    rfl
  rwa [hmaps] at h

end RauzyN4.AnnularPrismFiberHomotopy
