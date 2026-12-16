import RauzyN4.BingAdaptiveTwoCoordinateWindows
import RauzyN4.BingFiniteAmbientAssembly
import Mathlib.Tactic

/-! Assemble the finitely many supported maps selected by disjoint metric windows.

The windows supplied by `TwoCoordinateWindows` are open balls, while the sealed
ambient assembly theorem asks for closed supports.  In positive radius, the
closed support is exactly the closure of the corresponding open ball; the
interior of that support is the original ball.  The two-coordinate estimate on
the closure therefore supplies both displacement budgets required by the
assembly theorem.
-/

noncomputable section
open Set Metric Topology

namespace RauzyN4.BingWindowAssembly

open RauzyN4.BingAdaptiveTwoCoordinateWindows

set_option autoImplicit false
set_option Elab.async false

private abbrev E := EuclideanSpace ℝ (Fin 3)

variable {B : Set E} {k : ℕ} {H : E ≃ₜ E} {p : Fin k → B} {ε r : ℝ}

/-- A finite family of positive-radius two-coordinate windows can be assembled
into one ambient homeomorphism.  The map agrees with each local map on its
open window, is fixed off the union of windows, and has the single `ε` bound in
both the current and inverse coordinates.
-/
theorem exists_assembled_maps
    (w : TwoCoordinateWindows H p ε r)
    (q : Fin k → E ≃ₜ E)
    (hfix : ∀ i, EqOn (q i) id (ball (p i : E) r)ᶜ) :
    ∃ Q : E ≃ₜ E,
      EqOn Q id (⋃ i, ball (p i : E) r)ᶜ ∧
      (∀ i, EqOn Q (q i) (ball (p i : E) r)) ∧
      (∀ z, dist (H z) ((H.trans Q) z) ≤ ε) ∧
      (∀ z, dist (H.symm z) ((H.trans Q).symm z) ≤ ε) := by
  let P : Fin k → Set E := fun i => closedBall (p i : E) r

  have hε : 0 ≤ ε := (w.radius_pos.trans w.radius_lt).le

  have hclosure (i : Fin k) :
      closure (ball (p i : E) r) = P i := by
    dsimp [P]
    exact closure_ball (p i : E) w.radius_pos.ne'

  have hinterior (i : Fin k) :
      interior (P i) = ball (p i : E) r := by
    dsimp [P]
    exact interior_closedBall (p i : E) w.radius_pos.ne'

  have hP : ∀ i, IsClosed (P i) := by
    intro i
    dsimp [P]
    exact (isCompact_closedBall (p i : E) r).isClosed

  have hdisj : ∀ i j, i ≠ j → Disjoint (P i) (P j) := by
    intro i j hij
    rw [← hclosure i, ← hclosure j]
    exact w.disjoint_closures hij

  have hfix' : ∀ i, EqOn (q i) id (interior (P i))ᶜ := by
    intro i
    apply (hfix i).mono
    intro x hx
    rw [hinterior i] at hx
    exact hx

  have hbounded : ∀ i, Bornology.IsBounded (P i) := by
    intro i
    dsimp [P]
    exact (isCompact_closedBall (p i : E) r).isBounded

  have hprebounded : ∀ i, Bornology.IsBounded (H.symm '' P i) := by
    intro i
    have hcompact : IsCompact (H.symm '' P i) := by
      dsimp [P]
      exact (isCompact_closedBall (p i : E) r).image H.symm.continuous
    exact hcompact.isBounded

  have hdiam : ∀ i, Metric.diam (P i) ≤ ε := by
    intro i
    apply Metric.diam_le_of_forall_dist_le hε
    intro x hx y hy
    have hx' : x ∈ closure (ball (p i : E) r) := by
      rw [hclosure i]
      exact hx
    have hy' : y ∈ closure (ball (p i : E) r) := by
      rw [hclosure i]
      exact hy
    exact (w.pair_control i x hx' y hy').1.le

  have hprediam : ∀ i, Metric.diam (H.symm '' P i) ≤ ε := by
    intro i
    apply Metric.diam_le_of_forall_dist_le hε
    intro x hx y hy
    rcases hx with ⟨x₀, hx₀, rfl⟩
    rcases hy with ⟨y₀, hy₀, rfl⟩
    have hx' : x₀ ∈ closure (ball (p i : E) r) := by
      rw [hclosure i]
      exact hx₀
    have hy' : y₀ ∈ closure (ball (p i : E) r) := by
      rw [hclosure i]
      exact hy₀
    exact (w.pair_control i x₀ hx' y₀ hy').2.le

  obtain ⟨Q, hQfix, hQlocal, hforward, hinverse⟩ :=
    BingFiniteAmbientAssembly.exists_homeomorph_of_disjoint_supported_homeomorphs_with_control
      H P hP hdisj q hfix' hbounded hprebounded
      (epsilon := ε) hε hdiam hprediam

  refine ⟨Q, ?_, ?_, hforward, hinverse⟩
  · intro x hx
    apply hQfix
    intro hx'
    obtain ⟨i, hi⟩ := mem_iUnion.mp hx'
    apply hx
    exact mem_iUnion.mpr ⟨i, by
      rw [← hinterior i]
      exact hi⟩
  · intro i x hx
    apply hQlocal i
    change x ∈ closedBall (p i : E) r
    exact ball_subset_closedBall hx

end RauzyN4.BingWindowAssembly
