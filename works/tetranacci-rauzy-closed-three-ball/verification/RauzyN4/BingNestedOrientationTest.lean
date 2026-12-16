import DifferentialGeometry.Topology.LocalDegree.SphereAntipodal
import Mathlib.Analysis.Normed.Module.Normalize
import Mathlib.Analysis.Normed.Module.Ray
import Mathlib.Topology.Homotopy.Affine

noncomputable section
open Set Metric
open DifferentialGeometry.LocalDegree
open scoped unitInterval

namespace RauzyN4.BingNestedOrientationTest

set_option autoImplicit false
set_option Elab.async false

abbrev E := EuclideanSpace ℝ (Fin 3)
abbrev S2 := ↥(sphere (0 : E) 1)

private theorem unit_norm (p : S2) : ‖(p : E)‖ = 1 := mem_sphere_zero_iff_norm.mp p.property

/-- The signed radial labels are the restriction of an explicit homeomorphism of
the entire ambient Euclidean space to the true frontier of the round ball. -/
def signedRoundChart (c : ℝ) (hc : c ≠ 0) : S2 ≃ₜ ↥(frontier (closedBall (0 : E) |c|)) :=
  (Homeomorph.smulOfNeZero c hc : E ≃ₜ E).sets (by
    ext x
    rw [frontier_closedBall (0 : E) (abs_ne_zero.mpr hc)]
    change x ∈ sphere (0 : E) 1 ↔ c • x ∈ sphere (0 : E) |c|
    rw [mem_sphere_zero_iff_norm,mem_sphere_zero_iff_norm,norm_smul,Real.norm_eq_abs]
    exact (mul_eq_left₀ (abs_ne_zero.mpr hc)).symm)

@[simp] theorem signedRoundChart_apply (c : ℝ) (hc : c ≠ 0) (p : S2) :
    (signedRoundChart c hc p).val = c • (p : E) := rfl

private def normalizeMap {X : Type*} [TopologicalSpace X] (f : C(X,E)) (hn : ∀ x, f x ≠ 0) :
    C(X,S2) :=
  ⟨fun x => ⟨NormedSpace.normalize (f x), mem_sphere_zero_iff_norm.mpr (NormedSpace.norm_normalize (hn x))⟩,
    ((f.continuous.norm.inv₀ (fun x => norm_ne_zero_iff.mpr (hn x))).smul f.continuous).subtype_mk _⟩

/-- A map in the antipodal homotopy class on the two-sphere is antipodal to
the identity at at least one parameter. -/
theorem antipodal_parameter (k : C(S2,S2)) (hk : (unitSphereAntipodal E).Homotopic k) :
    ∃ p : S2, k p = -p := by
  by_contra! hnon
  let v : C(S2,E) := ⟨Subtype.val,continuous_subtype_val⟩
  let K := ContinuousMap.Homotopy.affine (v.comp k) v
  have hne (z : I × S2) : K z ≠ 0 := by
    intro he
    have hseg : (0 : E) ∈ segment ℝ (k z.2).val z.2.val := by
      exact (congrArg (fun w : E => w ∈ segment ℝ (k z.2).val z.2.val) he).mp
        (lineMap_mem_segment ℝ (k z.2).val z.2.val z.1.property)
    have hsame : SameRay ℝ (-(k z.2).val) z.2.val := by
      simpa only [zero_sub, sub_zero] using mem_segment_iff_sameRay.mp hseg
    apply hnon z.2
    exact Subtype.ext (neg_eq_iff_eq_neg.mp (hsame.eq_of_norm_eq (by rw [norm_neg,unit_norm,unit_norm])))
  let N := normalizeMap K.toContinuousMap hne
  let L : k.Homotopy (ContinuousMap.id S2) :=
    { toContinuousMap := N
      map_zero_left := fun p => by
        apply Subtype.ext
        change NormedSpace.normalize (K (0,p)) = (k p).val
        rw [K.apply_zero]
        exact NormedSpace.normalize_eq_self_of_norm_eq_one (unit_norm _)
      map_one_left := fun p => by
        apply Subtype.ext
        change NormedSpace.normalize (K (1,p)) = p.val
        rw [K.apply_one]
        exact NormedSpace.normalize_eq_self_of_norm_eq_one (unit_norm _) }
  obtain ⟨J⟩ := hk.trans ⟨L⟩
  have hd := euclideanSphereDegree_eq_of_homotopy (d := 2) J
  rw [euclideanSphereDegree_antipodal 2, euclideanSphereDegree_id] at hd
  norm_num at hd

private theorem antipodal_error {r R : ℝ} (hr : 0 ≤ r) (hR : 0 ≤ R) (p : S2) :
    dist ((-r) • (p : E)) (R • (p : E)) = R + r := by
  rw [dist_eq_norm, ← sub_smul, norm_smul, unit_norm, mul_one, Real.norm_eq_abs, abs_of_nonpos (by linarith : -r - R ≤ 0)]
  ring

/-- The seed is the standard Euclidean round ball, with its boundary parametrized
antipodally. A successor strictly enclosing this whole ball, when its boundary
parametrization inherits that homotopy class in the complement of the origin,
has a paired distance strictly larger than the old uniform error. -/
theorem nested_frontier_exceeds_antipodal_seed_error {r R : ℝ} (hr : 0 < r) (hrR : r < R)
    {T : Set E} (hinc : closedBall (0 : E) r ⊆ interior T) (g : S2 ≃ₜ ↥(frontier T))
    (H : C(I × S2,E)) (hH : ∀ z, H z ≠ 0)
    (h₀ : ∀ p : S2, H (0,p) = (-r) • (p : E)) (h₁ : ∀ p : S2, H (1,p) = (g p).val) :
    (∀ p : S2, dist ((-r) • (p : E)) (R • (p : E)) = R + r) ∧
      ∃ p : S2, NormedSpace.normalize (g p).val = -(p : E) ∧
        R + r < dist (g p).val (R • (p : E)) := by
  let gE : C(S2,E) := ⟨fun p => (g p).val, continuous_subtype_val.comp g.continuous⟩
  have hne (p : S2) : gE p ≠ 0 := by
    change (g p).val ≠ 0
    rw [← h₁ p]
    exact hH (1,p)
  let k := normalizeMap gE hne
  let L : (unitSphereAntipodal E).Homotopy k :=
    { toContinuousMap := normalizeMap H hH
      map_zero_left := fun p => by
        apply Subtype.ext
        change NormedSpace.normalize (H (0,p)) = -(p : E)
        rw [h₀,neg_smul,NormedSpace.normalize_neg,NormedSpace.normalize_smul_of_pos hr,
          NormedSpace.normalize_eq_self_of_norm_eq_one (unit_norm p)]
      map_one_left := fun p => Subtype.ext (congrArg NormedSpace.normalize (h₁ p)) }
  obtain ⟨p,hp⟩ := antipodal_parameter k ⟨L⟩
  have ha : NormedSpace.normalize (g p).val = -(p : E) := congrArg Subtype.val hp
  have hbig : r < ‖(g p).val‖ := by
    by_contra! h
    exact (g p).property.2 (hinc (mem_closedBall_zero_iff.mpr h))
  have hform : (g p).val = (-‖(g p).val‖) • (p : E) := by
    calc
      (g p).val = ‖(g p).val‖ • NormedSpace.normalize (g p).val := (NormedSpace.norm_smul_normalize _).symm
      _ = _ := by rw [ha,smul_neg,neg_smul]
  refine ⟨antipodal_error hr.le (hr.trans hrR).le, p,ha,?_⟩
  calc
    R + r < R + ‖(g p).val‖ := by linarith
    _ = dist ((-‖(g p).val‖) • (p : E)) (R • (p : E)) := (antipodal_error (norm_nonneg _) (hr.trans hrR).le p).symm
    _ = _ := congrArg (fun v => dist v (R • (p : E))) hform.symm

end RauzyN4.BingNestedOrientationTest
