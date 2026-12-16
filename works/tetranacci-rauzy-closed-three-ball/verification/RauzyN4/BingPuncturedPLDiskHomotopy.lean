import RauzyN4.BingPuncturedPLDiskRetraction
import Mathlib.Analysis.Convex.StdSimplex

/-!
Research candidate; native elaboration and foundation audit are pending.

An actual punctured PL disk retracts to its full rim, and its inclusion
into the whole disk is homotopic to that retraction relative to the full
rim.  The retraction is produced internally.  The homotopy uses straight
segments only in the actual standard-simplex parameter, never ambient
straight segments in the possibly nonconvex image disk.

The homotopy stays in the whole disk; it is not claimed to avoid the
removed point at intermediate times.  This is enough to push a loop off
a replacement disk while keeping the entire old common rim fixed.
-/

noncomputable section
open Set Metric Topology
open DifferentialGeometry.Topology.PiecewiseLinear
open scoped ContinuousMap

namespace RauzyN4.BingPuncturedPLDiskHomotopy

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2400000

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]

/-- Construct a complete boundary retraction and an actual homotopy to
it in the disk, fixed on every point of the full original boundary. -/
theorem exists_rim_fixed_homotopy_of_punctured_pl_disk
    {D : Set E} {r : (Fin 3 → ℝ) → E}
    (hr : IsPLHomeomorphOn r (stdSimplex ℝ (Fin 3)) D)
    {a : E} (ha : a ∈ D \ r '' stdSimplexBoundary 2) :
    ∃ (R : C(↥(D \ {a}), ↥(r '' stdSimplexBoundary 2)))
      (H : C(unitInterval × ↥(D \ {a}), ↥D)),
      (∀ x : ↥(D \ {a}), (x : E) ∈ r '' stdSimplexBoundary 2 → (R x : E) = x) ∧
      (∀ x : ↥(D \ {a}), (H (0, x) : E) = x) ∧
      (∀ x : ↥(D \ {a}), (H (1, x) : E) = R x) ∧
      ∀ (t : unitInterval) (x : ↥(D \ {a})),
        (x : E) ∈ r '' stdSimplexBoundary 2 → (H (t, x) : E) = x := by
  obtain ⟨R, hR⟩ :=
    BingPuncturedPLDiskRetraction.exists_retraction_of_punctured_pl_disk hr ha
  have hJD : r '' stdSimplexBoundary 2 ⊆ D := by
    rintro y ⟨z, hz, rfl⟩
    exact hr.bijOn.mapsTo hz.1
  let i : C(↥(D \ {a}), ↥D) :=
    ⟨Set.inclusion sdiff_subset, continuous_inclusion sdiff_subset⟩
  let j : C(↥(r '' stdSimplexBoundary 2), ↥D) :=
    ⟨Set.inclusion hJD, continuous_inclusion hJD⟩
  let inverse : C(↥D, (Fin 3 → ℝ)) :=
    ⟨fun x => Function.invFunOn r (stdSimplex ℝ (Fin 3)) x,
      hr.symm.isPiecewiseAffineOn.continuousOn.domRestrict⟩
  let v₀ : C(↥(D \ {a}), (Fin 3 → ℝ)) := inverse.comp i
  let v₁ : C(↥(D \ {a}), (Fin 3 → ℝ)) := inverse.comp (j.comp R)
  have hv₀ (x : ↥(D \ {a})) : v₀ x ∈ stdSimplex ℝ (Fin 3) :=
    hr.symm.bijOn.mapsTo x.property.1
  have hv₁ (x : ↥(D \ {a})) : v₁ x ∈ stdSimplex ℝ (Fin 3) :=
    hr.symm.bijOn.mapsTo (hJD (R x).property)
  have hmix (w : unitInterval × ↥(D \ {a})) :
      (1 - (w.1 : ℝ)) • v₀ w.2 + (w.1 : ℝ) • v₁ w.2 ∈
        stdSimplex ℝ (Fin 3) :=
    (convex_stdSimplex ℝ (Fin 3)) (hv₀ w.2) (hv₁ w.2)
      (sub_nonneg.mpr w.1.property.2) w.1.property.1
      (sub_add_cancel 1 (w.1 : ℝ))
  let L : C(unitInterval × ↥(D \ {a}), ↥(stdSimplex ℝ (Fin 3))) :=
    ⟨fun w => ⟨(1 - (w.1 : ℝ)) • v₀ w.2 + (w.1 : ℝ) • v₁ w.2, hmix w⟩,
      (((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).smul
        (v₀.continuous.comp continuous_snd)).add
        ((continuous_subtype_val.comp continuous_fst).smul
          (v₁.continuous.comp continuous_snd))).subtype_mk hmix⟩
  let forward : C(↥(stdSimplex ℝ (Fin 3)), ↥D) :=
    ⟨fun z => ⟨r z, hr.bijOn.mapsTo z.property⟩,
      hr.isPiecewiseAffineOn.continuousOn.domRestrict.subtype_mk
        (fun z : ↥(stdSimplex ℝ (Fin 3)) => hr.bijOn.mapsTo z.property)⟩
  let H : C(unitInterval × ↥(D \ {a}), ↥D) := forward.comp L
  have hH (t : unitInterval) (x : ↥(D \ {a})) :
      (H (t, x) : E) = r ((1 - (t : ℝ)) • v₀ x + (t : ℝ) • v₁ x) := rfl
  have hzero (x : ↥(D \ {a})) : r (v₀ x) = (x : E) :=
    hr.bijOn.invOn_invFunOn.2 x.property.1
  have hone (x : ↥(D \ {a})) : r (v₁ x) = (R x : E) :=
    hr.bijOn.invOn_invFunOn.2 (hJD (R x).property)
  refine ⟨R, H, hR, ?_, ?_, ?_⟩
  · intro x
    rw [hH]
    change r ((1 - (0 : ℝ)) • v₀ x + (0 : ℝ) • v₁ x) = (x : E)
    simpa only [sub_zero, one_smul, zero_smul, add_zero] using hzero x
  · intro x
    rw [hH]
    change r ((1 - (1 : ℝ)) • v₀ x + (1 : ℝ) • v₁ x) = (R x : E)
    simpa only [sub_self, zero_smul, one_smul, zero_add] using hone x
  · intro t x hx
    have hv : v₁ x = v₀ x := by
      change Function.invFunOn r (stdSimplex ℝ (Fin 3)) (R x : E) =
        Function.invFunOn r (stdSimplex ℝ (Fin 3)) (x : E)
      rw [hR x hx]
    rw [hH, hv, ← add_smul, sub_add_cancel, one_smul]
    exact hzero x

end RauzyN4.BingPuncturedPLDiskHomotopy
