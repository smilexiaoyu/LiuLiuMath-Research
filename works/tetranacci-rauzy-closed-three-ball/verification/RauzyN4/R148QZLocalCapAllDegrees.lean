import RauzyN4.R148QZLocalCapDuality
import DifferentialGeometry.External.CanonicalTopology.Topology.Homology.EuclideanLocalVanishing
import DifferentialGeometry.Topology.Homology.Reduced

/-! Actual point-local Q/Z cap duality in all complementary degrees.

The ambient finite-dimensional real normed space has dimension at least two.
For positive output degree both original groups vanish: the source by the
proved integer local-homology computation and injective UCT, the target by
actual singular homotopy invariance on a contractible space.  In output degree
zero the actual integer generator and the already proved augmentation/cap
identity give bijectivity.  No local or global duality is assumed.
-/

noncomputable section
open CategoryTheory CategoryTheory.Limits Set
open DifferentialGeometry.Topology

namespace RauzyN4.R148QZLocalCapAllDegrees

open R148InjectiveHomologyDual R148QZRelativeCohomology
open R148QZRelativeCapHomology R148QZLocalCapDuality

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000

/-- Arbitrary-coefficient reduced homology of a contractible space and the
fixed positive-degree comparison give vanishing of the actual Q/Z target. -/
theorem qzHomology_isZero_of_contractible (X : TopCat.{0}) [ContractibleSpace X]
    (m : ℕ) (hm : 0 < m) : IsZero (R148QZReducedH0.homology X m) := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hm)
  exact (DifferentialGeometry.Homology.isZero_reducedSingularHomology_of_contractible
    R148QZReducedH0.coefficients X (j + 1)).of_iso
      (DifferentialGeometry.Homology.reducedSingularHomologySuccIso
        R148QZReducedH0.coefficients X j).symm

/-- The original point-local integer computation also applies to an
arbitrary finite real normed space, by its actual linear homeomorphism to
Euclidean space.  No cohomology theorem enters this step. -/
theorem integralNormedLocal_subsingleton (E : Type) [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (n k : ℕ) (hd : Module.finrank ℝ E = n + 2) (hk : k ≠ n + 2) (p : E) :
    Subsingleton (integralLocalHomology k p) := by
  let ι := Module.Free.ChooseBasisIndex ℝ E
  let b : Module.Basis ι ℝ E := Module.Free.chooseBasis ℝ E
  let e : E ≃L[ℝ] EuclideanSpace ℝ ι :=
    b.equivFunL.trans (PiLp.continuousLinearEquiv 2 ℝ (fun _ : ι => ℝ)).symm
  have hdim : Module.finrank ℝ (EuclideanSpace ℝ ι) = n + 2 :=
    e.toLinearEquiv.finrank_eq.symm.trans hd
  letI : Subsingleton (integralLocalHomology k (e.toHomeomorph p)) :=
    integralEuclideanLocal_subsingleton (EuclideanSpace ℝ ι) n k hdim hk (e.toHomeomorph p)
  exact ⟨fun a b => (integralLocalHomologyHomeomorphIso k e.toHomeomorph p).toLinearEquiv.injective
    (Subsingleton.elim _ _)⟩

/-- Vanishing transported through the specified actual chain-model
isomorphism to the project's integer relative homology object. -/
theorem actualIntegerNormedLocal_isZero (E : Type) [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (n k : ℕ) (hd : Module.finrank ℝ E = n + 2) (hk : k ≠ n + 2) (p : E) :
    IsZero (IntegerHomology.relativeHomology (TopCat.of E) ({p}ᶜ : Set E) k) := by
  letI : Subsingleton (integralLocalHomology k p) :=
    integralNormedLocal_subsingleton E n k hd hk p
  exact (ModuleCat.isZero_of_subsingleton (integralRelativeHomology k ({p}ᶜ : Set E))).of_iso
    (vendorIntegerRelativeHomologyIso ({p}ᶜ : Set E) k).symm

/-- Off-dimension vanishing of the actual relative Q/Z cohomology follows
from the proved injective UCT and the actual integer local group. -/
theorem qzNormedLocalCohomology_isZero (E : Type) [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (n k : ℕ) (hd : Module.finrank ℝ E = n + 2) (hk : k ≠ n + 2) (p : E) :
    IsZero (qzRelativeCohomology (TopCat.of E) ({p}ᶜ : Set E) k) :=
  (qzCohomology_isZero_iff (IntegerHomology.relativeChains (TopCat.of E) ({p}ᶜ : Set E)) k).mpr
    (actualIntegerNormedLocal_isZero E n k hd hk p)

/-- In positive output degree, the actual cap is bijective because both
its original source and original target are zero.  No orientation condition
is necessary in this case. -/
theorem qzNormedLocalCap_bijective_of_positive (E : Type) [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (n : ℕ) (hd : Module.finrank ℝ E = n + 2) (p : E)
    (k m : ℕ) (hkm : k + m = n + 2) (hm : 0 < m)
    (c : IntegerHomology.relativeHomology (TopCat.of E) ({p}ᶜ : Set E) (k + m)) :
    Function.Bijective (fun a : qzRelativeCohomology (TopCat.of E) ({p}ᶜ : Set E) k =>
      qzActualRelativeCohomologyCapToAbsolute ({p}ᶜ : Set E) k m a c) := by
  letI : Subsingleton (qzRelativeCohomology (TopCat.of E) ({p}ᶜ : Set E) k) :=
    ModuleCat.subsingleton_of_isZero (qzNormedLocalCohomology_isZero E n k hd (by omega) p)
  letI : Subsingleton (R148QZReducedH0.homology (TopCat.of E) m) :=
    ModuleCat.subsingleton_of_isZero (qzHomology_isZero_of_contractible (TopCat.of E) m hm)
  exact ⟨fun _ _ _ => Subsingleton.elim _ _, fun a => ⟨0, Subsingleton.elim _ _⟩⟩

/-- All complementary degrees for any supplied actual integer local
generator, retaining that same generator in the actual cap operation. -/
theorem qzNormedLocalCap_bijective_of_generator (E : Type) [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (n : ℕ) (hd : Module.finrank ℝ E = n + 2) (p : E)
    (k m : ℕ) (hkm : k + m = n + 2)
    (c : IntegerHomology.relativeHomology (TopCat.of E) ({p}ᶜ : Set E) (k + m))
    (hc : Function.Bijective (fun z : ℤ => z • c)) :
    Function.Bijective (fun a : qzRelativeCohomology (TopCat.of E) ({p}ᶜ : Set E) k =>
      qzActualRelativeCohomologyCapToAbsolute ({p}ᶜ : Set E) k m a c) := by
  cases m with
  | zero => exact qzActualRelativeCap_bijective_of_generator ({p}ᶜ : Set E) k c hc
  | succ m => exact qzNormedLocalCap_bijective_of_positive E n hd p k (m + 1) hkm (by omega) c

/-- The fixed library supplies the actual integer generator; hence the
all-degree theorem also has an existence form with no orientation premise. -/
theorem exists_qzNormedLocalCap_bijective_allDegrees (E : Type) [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (n : ℕ) (hd : Module.finrank ℝ E = n + 2) (p : E)
    (k m : ℕ) (hkm : k + m = n + 2) :
    ∃ c : IntegerHomology.relativeHomology (TopCat.of E) ({p}ᶜ : Set E) (k + m),
      Function.Bijective (fun z : ℤ => z • c) ∧
      Function.Bijective (fun a : qzRelativeCohomology (TopCat.of E) ({p}ᶜ : Set E) k =>
        qzActualRelativeCohomologyCapToAbsolute ({p}ᶜ : Set E) k m a c) := by
  have hex : ∃ c : IntegerHomology.relativeHomology (TopCat.of E) ({p}ᶜ : Set E) (k + m),
      Function.Bijective (fun z : ℤ => z • c) := by
    have h := exists_qzNormedLocalCap_bijective E p
    obtain ⟨c, hc, _⟩ := h
    have heq : k + m = Module.finrank ℝ E := hkm.trans hd.symm
    rw [heq]
    exact ⟨c, hc⟩
  obtain ⟨c, hc⟩ := hex
  exact ⟨c, hc, qzNormedLocalCap_bijective_of_generator E n hd p k m hkm c hc⟩

/-- The full range of complementary degrees in the actual dimension-three
case used by the boundary argument. -/
theorem qzThreeDimensionalLocalCap_bijective (E : Type) [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (hd : Module.finrank ℝ E = 3) (p : E) (k m : ℕ) (hkm : k + m = 3)
    (c : IntegerHomology.relativeHomology (TopCat.of E) ({p}ᶜ : Set E) (k + m))
    (hc : Function.Bijective (fun z : ℤ => z • c)) :
    Function.Bijective (fun a : qzRelativeCohomology (TopCat.of E) ({p}ᶜ : Set E) k =>
      qzActualRelativeCohomologyCapToAbsolute ({p}ᶜ : Set E) k m a c) :=
  qzNormedLocalCap_bijective_of_generator E 1 hd p k m hkm c hc

end RauzyN4.R148QZLocalCapAllDegrees
