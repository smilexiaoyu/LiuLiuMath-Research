import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-! Actual punctured-circle paths, including images in arbitrary spaces. -/
noncomputable section
open Set Topology
namespace RauzyN4.Noncut
set_option maxHeartbeats 2000000

theorem circle_puncture_pathConnected (p : Circle) :
    IsPathConnected ({p}ᶜ : Set Circle) := by
  let f : ℝ → Circle := fun t => Circle.exp t * p
  have hf : Continuous f := Circle.exp.continuous.mul continuous_const
  have hi : f '' Ioo (0 : ℝ) (2 * Real.pi) = ({p}ᶜ : Set Circle) := by
    ext y
    constructor
    · rintro ⟨t, ht, rfl⟩
      change f t ≠ p
      intro he
      have he1 : Circle.exp t = Circle.exp 0 := by
        rw [Circle.exp_zero]
        exact mul_right_cancel (show Circle.exp t * p = 1 * p by simpa [f] using he)
      have ht0 : t = 0 := Circle.exp_injOn_Ico (a := 0) (b := 2 * Real.pi)
        (by simp) ⟨ht.1.le, ht.2⟩ ⟨le_rfl, by positivity⟩ he1
      exact ht.1.ne' ht0
    · intro hy
      have hpy : p ≠ y := Ne.symm hy
      exact ⟨Circle.angleDiff p y, ⟨Circle.angleDiff_pos hpy, Circle.angleDiff_lt_two_pi p y⟩,
        Circle.exp_angleDiff_mul⟩
  rw [← hi]
  exact (convex_Ioo (0 : ℝ) (2 * Real.pi)).isPathConnected
    (nonempty_Ioo.mpr (by positivity)) |>.image hf

theorem circle_image_puncture {E : Type*} [TopologicalSpace E]
    (f : C(Circle, E)) (hinj : Function.Injective f) (p : E) :
    IsPathConnected (Set.range f \ {p}) := by
  by_cases hp : p ∈ Set.range f
  · obtain ⟨t, rfl⟩ := hp
    have he : f '' ({t}ᶜ : Set Circle) = Set.range f \ {f t} := by
      ext y
      constructor
      · rintro ⟨s, hs, rfl⟩
        exact ⟨Set.mem_range_self s, fun h => hs (hinj h)⟩
      · rintro ⟨⟨s, rfl⟩, hs⟩
        exact ⟨s, fun h => hs (congrArg f h), rfl⟩
    rw [← he]
    exact (circle_puncture_pathConnected t).image f.continuous
  · have he : Set.range f \ {p} = Set.range f := by
      ext y; simp only [Set.mem_diff, Set.mem_singleton_iff]; constructor
      · exact And.left
      · intro hy; exact ⟨hy, fun h => hp (h ▸ hy)⟩
    rw [he]
    exact isPathConnected_range f.continuous

end RauzyN4.Noncut
