import RauzyN4.BingForwardMarkedIteration
import RauzyN4.BingBoundarySupportedInverse

/-! The original fixed-word marked limit is an ambient homeomorphism
over the complement of its target boundary. -/

open Set Filter Topology Metric

namespace RauzyN4.BingForwardOffBoundary

open BingActualFixedWordThreeColor BingForwardMarkedIteration

set_option autoImplicit false
set_option Elab.async false

open BingCompatibleBoundaryRefinement (E A)

/-- One sequence interpolates all the original marks, stabilizes its inverse
on every compact set disjoint from the boundary, and restricts in the limit
to a homeomorphism over the complement of that boundary. -/
theorem exists_fixed_word_forward_marked_limit_with_exterior_inverse
    (b : ℕ → ℝ) (hb : ∀ n, 0 < b n) (hs : Summable b) :
    ∃ (H : ℕ → E ≃ₜ E) (f : E → E) (source : ℕ → ↥A),
      ForwardMarkedLimit b H f source ∧
      (∀ (K : Set E), IsCompact K → Disjoint K fixedWordBoundary →
        ∃ N, ∀ n, N ≤ n → EqOn (H n).symm (H N).symm K) ∧
      (∀ y ∈ fixedWordBoundaryᶜ, ∃! x : E, f x = y) ∧
      (∃ h : ↥(f ⁻¹' fixedWordBoundaryᶜ) ≃ₜ ↥(fixedWordBoundaryᶜ),
        ∀ x, (h x : E) = f (x : E)) := by
  obtain ⟨H, f, source, hlimit⟩ := exists_fixed_word_forward_marked_limit b hb hs
  have hB : IsClosed fixedWordBoundary :=
    BingOriginalDenseMarks.fixedWordBoundary_isCompact.isClosed
  have hρ : Tendsto (fun n : ℕ => b n / 3) atTop (𝓝 0) := by
    simpa only [zero_div] using hs.tendsto_atTop_zero.div_const (3 : ℝ)
  refine ⟨H, f, source, hlimit, ?_, ?_, ?_⟩
  · intro K hK hKB
    exact BingBoundarySupportedInverse.eventually_inverse_eqOn_compact
      hB hK hKB H hρ hlimit.away_step
  · intro y hy
    exact BingBoundarySupportedInverse.existsUnique_fiber_off_boundary
      hB H hρ hlimit.away_step hlimit.uniform hy
  · exact BingBoundarySupportedInverse.exists_homeomorph_off_boundary
      hB H hρ hlimit.away_step hlimit.uniform

end RauzyN4.BingForwardOffBoundary
