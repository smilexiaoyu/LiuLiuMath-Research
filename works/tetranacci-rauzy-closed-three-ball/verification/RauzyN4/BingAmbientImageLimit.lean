import RauzyN4.BingAmbientLimit
import Mathlib.Geometry.Manifold.Instances.Sphere
import Mathlib.Tactic

/-!
Independent continuation research, 2026-11-17. NOT NATIVE VERIFIED.
This file is outside the current 24-module checkpoint scope.

The original Bing target only requires equality of sphere images. A prescribed
pointwise parameter trace is a sufficient route but is not necessary. This
producer uses actual two-sided set approximations of the intermediate images,
with a null error sequence, together with actual summable ambient steps.
It does not produce those steps or their geometric supports.
-/

noncomputable section
open Set Filter Topology Metric Classical
open scoped ContinuousMap

namespace RauzyN4.BingAmbientImageLimit

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1200000

/-- Uniform convergence and actual two-sided approximating points identify
the limit image. Both sides of the set approximation are explicit; merely
placing every intermediate image in a thin neighborhood is insufficient. -/
theorem image_eq_of_uniform_limit_and_two_sided_approximation
    {X : Type*} [MetricSpace X]
    (H : X ≃ₜ X) (f : ℕ → X → X)
    (hf : TendstoUniformly f H atTop)
    {S T : Set X} (hS : IsCompact S) (hT : IsClosed T)
    (c : ℕ → ℝ) (hc : Tendsto c atTop (𝓝 0))
    (hforward : ∀ n, ∀ x ∈ S, ∃ y ∈ T, dist (f n x) y ≤ c n)
    (hbackward : ∀ n, ∀ y ∈ T, ∃ x ∈ S, dist (f n x) y ≤ c n) :
    H '' S = T := by
  have hHS : IsClosed (H '' S) := (hS.image H.continuous).isClosed
  apply Subset.antisymm
  · rintro z ⟨x, hx, rfl⟩
    apply hT.closure_eq.subset
    apply Metric.mem_closure_iff.mpr
    intro epsilon hepsilon
    have hu := (Metric.tendstoUniformly_iff.mp hf) (epsilon / 2) (half_pos hepsilon)
    have hv := hc.eventually (gt_mem_nhds (half_pos hepsilon))
    obtain ⟨n, hn, hcn⟩ := (hu.and hv).exists
    obtain ⟨y, hy, hxy⟩ := hforward n x hx
    refine ⟨y, hy, ?_⟩
    calc
      dist (H x) y ≤ dist (H x) (f n x) + dist (f n x) y := dist_triangle _ _ _
      _ ≤ dist (H x) (f n x) + c n := add_le_add le_rfl hxy
      _ < epsilon / 2 + epsilon / 2 := add_lt_add (hn x) hcn
      _ = epsilon := add_halves epsilon
  · intro y hy
    apply hHS.closure_eq.subset
    apply Metric.mem_closure_iff.mpr
    intro epsilon hepsilon
    have hu := (Metric.tendstoUniformly_iff.mp hf) (epsilon / 2) (half_pos hepsilon)
    have hv := hc.eventually (gt_mem_nhds (half_pos hepsilon))
    obtain ⟨n, hn, hcn⟩ := (hu.and hv).exists
    obtain ⟨x, hx, hxy⟩ := hbackward n y hy
    refine ⟨H x, ⟨x, hx, rfl⟩, ?_⟩
    calc
      dist y (H x) = dist (H x) y := dist_comm _ _
      _ ≤ dist (H x) (f n x) + dist (f n x) y := dist_triangle _ _ _
      _ ≤ dist (H x) (f n x) + c n := add_le_add le_rfl hxy
      _ < epsilon / 2 + epsilon / 2 := add_lt_add (hn x) hcn
      _ = epsilon := add_halves epsilon

/-- Construct the final ambient homeomorphism from the actual controlled
stages and identify its image from set approximation, with no preassigned
parameter trace. This directly matches the set-valued form of the original
Bing straightening target when S is the standard sphere and T its original
embedded image. -/
theorem exists_homeomorph_of_summable_control_and_image_approximation
    {X : Type*} [MetricSpace X] [CompleteSpace X]
    (h : ℕ → X ≃ₜ X) (d : ℕ → ℝ) (hd : Summable d)
    (hforward : ∀ n x, dist (h n x) (h (n + 1) x) ≤ d n)
    (hinverse : ∀ n x, dist ((h n).symm x) ((h (n + 1)).symm x) ≤ d n)
    {S T : Set X} (hS : IsCompact S) (hT : IsClosed T)
    (c : ℕ → ℝ) (hc : Tendsto c atTop (𝓝 0))
    (hST : ∀ n, ∀ x ∈ S, ∃ y ∈ T, dist (h n x) y ≤ c n)
    (hTS : ∀ n, ∀ y ∈ T, ∃ x ∈ S, dist (h n x) y ≤ c n) :
    ∃ H : X ≃ₜ X,
      TendstoUniformly (fun n => (h n : X → X)) H atTop ∧
      TendstoUniformly (fun n => ((h n).symm : X → X)) H.symm atTop ∧
      H '' S = T := by
  obtain ⟨H, hH, hHi, _⟩ :=
    BingAmbientLimit.exists_homeomorph_of_summable_control h d hd hforward hinverse
  exact ⟨H, hH, hHi,
    image_eq_of_uniform_limit_and_two_sided_approximation H
      (fun n => (h n : X → X)) hH hS hT c hc hST hTS⟩

/-- The actual set-valued straightening conclusion follows once the finite
ambient stages and their two-sided image approximation have genuinely been
constructed. No prescribed parametrization of the final sphere is needed. -/
theorem exists_straightening_of_controlled_approximating_spheres
    (e : C(↥(Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1),
      EuclideanSpace ℝ (Fin 3)))
    (h : ℕ → EuclideanSpace ℝ (Fin 3) ≃ₜ EuclideanSpace ℝ (Fin 3))
    (d : ℕ → ℝ) (hd : Summable d)
    (hforward : ∀ n x, dist (h n x) (h (n + 1) x) ≤ d n)
    (hinverse : ∀ n x, dist ((h n).symm x) ((h (n + 1)).symm x) ≤ d n)
    (c : ℕ → ℝ) (hc : Tendsto c atTop (𝓝 0))
    (hST : ∀ n, ∀ x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
      ∃ y ∈ range e, dist (h n x) y ≤ c n)
    (hTS : ∀ n, ∀ y ∈ range e,
      ∃ x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
        dist (h n x) y ≤ c n) :
    ∃ H : EuclideanSpace ℝ (Fin 3) ≃ₜ EuclideanSpace ℝ (Fin 3),
      H '' range e = Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 := by
  obtain ⟨H, _hH, _hHi, hImage⟩ :=
    exists_homeomorph_of_summable_control_and_image_approximation h d hd hforward hinverse
      (isCompact_sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
      (isCompact_range e.continuous).isClosed c hc hST hTS
  refine ⟨H.symm, ?_⟩
  rw [← hImage, Set.image_image]
  simp

end RauzyN4.BingAmbientImageLimit
