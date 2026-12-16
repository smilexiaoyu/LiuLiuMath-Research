import RauzyN4.BingCircleControl
import DifferentialGeometry.Topology.Homotopy.FreeLoopNullhomotopy
import RauzyN4.BingSquareFilling
import Mathlib.Tactic

/-!
Independent G1 research, 2026-11-17. NOT NATIVE VERIFIED.
Not part of the current 24-module checkpoint scope.

The original SmallCircleFilling clause produces an actual controlled
square with all four parameterized boundary paths fixed.  The small
radius is selected before every center and every four-path boundary.
This is the elementary cell needed to assemble a controlled annular
homotopy between two sufficiently close side-valued loops.

There is no nullhomotopy, boundary relation or filling in the input of
the final theorem: those are produced from the actual small-circle clause.
The finite annular assembly and the resulting side-neighborhood pi_1
kernel are subsequent obligations, not asserted by this file.
-/

noncomputable section
open Set Topology Metric
open DifferentialGeometry.Topology
open scoped ContinuousMap unitInterval

namespace RauzyN4.BingSmallSquareFilling

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1800000

section Topological

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

theorem boundaryLoop_map (f : C(X, Y)) {x : X} (p : Path x x) :
    PathDisk.boundaryLoop (p.map f.continuous) = f.comp (PathDisk.boundaryLoop p) := by
  unfold PathDisk.boundaryLoop
  rw [pathToCircle_natural]
  rfl

theorem path_homotopic_refl_of_boundaryLoop_nullhomotopic
    {x : X} (p : Path x x) (h : (PathDisk.boundaryLoop p).Nullhomotopic) :
    p.Homotopic (Path.refl x) := by
  have hn := h.comp_left (PathDisk.circleParameter.symm : C(loopCircle, PathDisk.Sphere))
  have heq : (PathDisk.boundaryLoop p).comp
      (PathDisk.circleParameter.symm : C(loopCircle, PathDisk.Sphere)) = pathToCircle p := by
    ext z
    change pathToCircle p
      (PathDisk.circleParameter (PathDisk.circleParameter.symm z)) = pathToCircle p z
    rw [PathDisk.circleParameter.apply_symm_apply]
  rw [heq] at hn
  exact (pathToCircle_nullhomotopic_iff p).mp hn

theorem homotopic_of_trans_symm_null {x y : X} (p q : Path x y)
    (h : (p.trans q.symm).Homotopic (Path.refl x)) : p.Homotopic q := by
  apply Path.Homotopic.Quotient.eq.mp
  have heq := congrArg
    (fun r : Path.Homotopic.Quotient x x => r.trans (Path.Homotopic.Quotient.mk q))
    (Path.Homotopic.Quotient.eq.mpr h)
  simpa only [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm,
    Path.Homotopic.Quotient.mk_refl, Path.Homotopic.Quotient.trans_assoc,
    Path.Homotopic.Quotient.symm_trans, Path.Homotopic.Quotient.trans_refl,
    Path.Homotopic.Quotient.refl_trans] using heq

end Topological

variable {Y : Type*} [MetricSpace Y]

/-- Produce the entire square and its four exact boundary parameters.
All four input paths lie in the actual small intersection subtype; the
output is in the original ambient metric space and the larger U-ball. -/
theorem exists_uniform_small_square_filling
    {U : Set Y} (hU : BingCircleControl.SmallCircleFilling U)
    {epsilon : ℝ} (hepsilon : 0 < epsilon) :
    ∃ delta : ℝ, 0 < delta ∧ delta ≤ epsilon ∧
      ∀ c : Y, ∀ a b d k : ↥(U ∩ ball c delta),
        ∀ (bottom : Path a b) (top : Path d k)
          (left : Path a d) (right : Path b k),
        ∃ F : C(unitInterval × unitInterval, Y),
          range F ⊆ U ∩ ball c epsilon ∧
          (∀ s, F (0, s) = (bottom s : Y)) ∧
          (∀ s, F (1, s) = (top s : Y)) ∧
          (∀ t, F (t, 0) = (left t : Y)) ∧
          (∀ t, F (t, 1) = (right t : Y)) := by
  obtain ⟨delta, hd, hde, hfill⟩ :=
    BingCircleControl.uniform_ball_filling hU epsilon hepsilon
  refine ⟨delta, hd, hde, ?_⟩
  intro c a b d k bottom top left right
  let T₀ : Set Y := U ∩ ball c delta
  let T₁ : Set Y := U ∩ ball c epsilon
  have hT : T₀ ⊆ T₁ :=
    fun y hy => ⟨hy.1, lt_of_lt_of_le hy.2 hde⟩
  let i : C(T₀, T₁) := ⟨Set.inclusion hT, continuous_inclusion hT⟩
  let v₀ : C(T₀, Y) := ⟨Subtype.val, continuous_subtype_val⟩
  let v₁ : C(T₁, Y) := ⟨Subtype.val, continuous_subtype_val⟩
  have hcontract : ∀ x : T₀, ∀ p : Path x x,
      (p.map i.continuous).Homotopic (Path.refl (i x)) := by
    intro x p
    let gamma := v₀.comp (PathDisk.boundaryLoop p)
    have hgamma : range gamma ⊆ U ∩ ball c delta := by
      rintro y ⟨z, rfl⟩
      exact (PathDisk.boundaryLoop p z).property
    obtain ⟨D, htrace, hD⟩ := hfill c gamma hgamma
    let D' : C(PathDisk.Disk, T₁) :=
      ⟨fun z => ⟨D z, hD ⟨z, rfl⟩⟩, D.continuous.subtype_mk _⟩
    have htrace' : D'.comp
        (ContinuousMap.inclusion Metric.sphere_subset_closedBall) =
          PathDisk.boundaryLoop (p.map i.continuous) := by
      ext z
      have hDz := congrArg (fun f : C(PathDisk.Sphere, Y) => f z) htrace
      have hmap := congrArg (fun f : C(PathDisk.Sphere, T₁) => (f z : Y))
        (boundaryLoop_map i p)
      exact hDz.trans hmap.symm
    exact path_homotopic_refl_of_boundaryLoop_nullhomotopic (p.map i.continuous)
      (nullhomotopic_of_exists_continuous_closedBall (by norm_num : (0 : ℝ) ≤ 1)
        ⟨D', htrace'⟩)
  let bottom' := bottom.map i.continuous
  let top' := top.map i.continuous
  let left' := left.map i.continuous
  let right' := right.map i.continuous
  have hloop : ((bottom'.trans right').trans (left'.trans top').symm).Homotopic
      (Path.refl (i a)) := by
    have h := hcontract a ((bottom.trans right).trans (left.trans top).symm)
    simpa only [Path.map_trans, ← Path.map_symm] using h
  have hboundary : (bottom'.trans right').Homotopic (left'.trans top') :=
    homotopic_of_trans_symm_null _ _ hloop
  obtain ⟨F, hb, ht, hl, hr⟩ :=
    BingSquareFilling.exists_square_of_boundary_homotopic bottom' top' left' right' hboundary
  refine ⟨v₁.comp F, ?_, ?_, ?_, ?_, ?_⟩
  · rintro y ⟨z, rfl⟩
    exact (F z).property
  · intro s
    exact congrArg Subtype.val (hb s)
  · intro s
    exact congrArg Subtype.val (ht s)
  · intro t
    exact congrArg Subtype.val (hl t)
  · intro t
    exact congrArg Subtype.val (hr t)

end RauzyN4.BingSmallSquareFilling
