import RauzyN4.BingSphereSideCollar
import RauzyN4.BingTwoComplementComponents
import Mathlib.Topology.Homotopy.Basic
import Mathlib.Tactic

/-!
Independent B15 research candidate. Outside the adopted B14 57-module scope.
Not native validated.

The original embedding and original small-circle filling condition produce
an actual continuous cylinder with the original sphere as its exact middle
level, and its two open half-cylinders in two disjoint actual complementary
components. The entire inverse image of the original sphere is exactly the
middle level. All points are close to the same original sphere parameter.

Both complementary anchors and both single-side cylinders are constructed
internally. The actual Mathlib homotopy concatenation pastes the two complete
ends, reversing the second cylinder. No two-sided separation, collar,
homotopy, degree, or linking certificate is an input. The cylinder is a
continuous map; injectivity, PL structure and ambient isotopy are not asserted.
-/

noncomputable section
open Set Metric Topology
open scoped ContinuousMap

namespace RauzyN4.BingSphereSingularBicollar

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1600000

private abbrev Space3 := EuclideanSpace ℝ (Fin 3)
private abbrev SourceSphere := ↥(Metric.sphere (0 : Space3) 1)

/-- An actual continuous two-sided cylinder of the entire original sphere.
Its middle sphere has the exact original parametrization, its strict halves
lie in disjoint actual complementary components, and the original sphere
is met nowhere else. The entire cylinder is pointwise epsilon-close to e. -/
theorem exists_original_sphere_singular_bicollar
    (e : C(SourceSphere, Space3)) (he : IsEmbedding e)
    (hfill : BingCircleControl.SmallCircleFilling (range e)ᶜ)
    {epsilon : ℝ} (hepsilon : 0 < epsilon) :
    ∃ a b : Space3,
      a ∈ (range e)ᶜ ∧ b ∈ (range e)ᶜ ∧
      Disjoint (connectedComponentIn (range e)ᶜ a) (connectedComponentIn (range e)ᶜ b) ∧
      ∃ H : C(unitInterval × SourceSphere, Space3),
        (∀ q, H (⟨(1 : ℝ) / 2, by constructor <;> norm_num⟩, q) = e q) ∧
        (∀ (t : unitInterval) q, (t : ℝ) < 1 / 2 → H (t, q) ∈ connectedComponentIn (range e)ᶜ a) ∧
        (∀ (t : unitInterval) q, 1 / 2 < (t : ℝ) → H (t, q) ∈ connectedComponentIn (range e)ᶜ b) ∧
        H ⁻¹' range e = {z | (z.1 : ℝ) = 1 / 2} ∧
        ∀ z : unitInterval × SourceSphere, dist (H z) (e z.2) < epsilon := by
  obtain ⟨a, b, ha, hb, hab⟩ :=
    BingTwoComplementComponents.exists_distinct_complement_components e he hfill
  obtain ⟨Fa, Ha, _hFaU, _hFaNear, hHa0, hHa1, hHaU, hHaNear⟩ :=
    BingSphereSideCollar.exists_original_sphere_side_collar e he a ha hfill hepsilon
  obtain ⟨Fb, Hb, _hFbU, _hFbNear, hHb0, hHb1, hHbU, hHbNear⟩ :=
    BingSphereSideCollar.exists_original_sphere_side_collar e he b hb hfill hepsilon
  let A : Fa.Homotopy e :=
    { toFun := Ha
      continuous_toFun := Ha.continuous
      map_zero_left := hHa0
      map_one_left := hHa1 }
  let B : Fb.Homotopy e :=
    { toFun := Hb
      continuous_toFun := Hb.continuous
      map_zero_left := hHb0
      map_one_left := hHb1 }
  let H : C(unitInterval × SourceSphere, Space3) := (A.trans B.symm).toContinuousMap
  have hleft (t : unitInterval) (q : SourceSphere) (ht : (t : ℝ) ≤ 1 / 2) :
      H (t, q) = Ha
        (⟨2 * (t : ℝ), (unitInterval.mul_pos_mem_iff zero_lt_two).2
          ⟨t.property.1, ht⟩⟩, q) := by
    change (A.trans B.symm) (t, q) = _
    rw [ContinuousMap.Homotopy.trans_apply, dif_pos ht]
    rfl
  have hright (t : unitInterval) (q : SourceSphere) (ht : 1 / 2 < (t : ℝ)) :
      H (t, q) = Hb
        (unitInterval.symm ⟨2 * (t : ℝ) - 1, unitInterval.two_mul_sub_one_mem_iff.2
          ⟨ht.le, t.property.2⟩⟩, q) := by
    change (A.trans B.symm) (t, q) = _
    rw [ContinuousMap.Homotopy.trans_apply, dif_neg (not_le.mpr ht),
      ContinuousMap.Homotopy.symm_apply]
    rfl
  let midpoint : unitInterval := ⟨(1 : ℝ) / 2, by constructor <;> norm_num⟩
  have hmid (q : SourceSphere) : H (midpoint, q) = e q := by
    have hm : (midpoint : ℝ) ≤ 1 / 2 := le_rfl
    have hp : (⟨2 * (midpoint : ℝ), (unitInterval.mul_pos_mem_iff zero_lt_two).2
        ⟨midpoint.property.1, hm⟩⟩ : unitInterval) = 1 := by
      apply Subtype.ext
      norm_num [midpoint]
    rw [hleft midpoint q hm, hp]
    exact hHa1 q
  have hnegative (t : unitInterval) (q : SourceSphere) (ht : (t : ℝ) < 1 / 2) :
      H (t, q) ∈ connectedComponentIn (range e)ᶜ a := by
    rw [hleft t q ht.le]
    apply hHaU
    change 2 * (t : ℝ) < 1
    linarith
  have hpositive (t : unitInterval) (q : SourceSphere) (ht : 1 / 2 < (t : ℝ)) :
      H (t, q) ∈ connectedComponentIn (range e)ᶜ b := by
    rw [hright t q ht]
    apply hHbU
    change 1 - (2 * (t : ℝ) - 1) < 1
    linarith
  have hpreimage : H ⁻¹' range e = {z | (z.1 : ℝ) = 1 / 2} := by
    ext z
    constructor
    · intro hz
      by_contra ht
      rcases lt_or_gt_of_ne ht with hlt | hgt
      · exact connectedComponentIn_subset (range e)ᶜ a
          (hnegative z.1 z.2 hlt) hz
      · exact connectedComponentIn_subset (range e)ᶜ b
          (hpositive z.1 z.2 hgt) hz
    · intro ht
      have ht' : z.1 = midpoint := Subtype.ext ht
      change H (z.1, z.2) ∈ range e
      rw [ht', hmid]
      exact ⟨z.2, rfl⟩
  have hnear (z : unitInterval × SourceSphere) : dist (H z) (e z.2) < epsilon := by
    rcases z with ⟨t, q⟩
    rcases le_or_gt (t : ℝ) (1 / 2) with ht | ht
    · rw [hleft t q ht]
      exact hHaNear _
    · rw [hright t q ht]
      exact hHbNear _
  exact ⟨a, b, ha, hb, hab, H, hmid, hnegative, hpositive, hpreimage, hnear⟩

end RauzyN4.BingSphereSingularBicollar
