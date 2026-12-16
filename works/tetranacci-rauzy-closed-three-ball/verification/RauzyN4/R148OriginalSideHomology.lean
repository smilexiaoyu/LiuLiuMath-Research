import RauzyN4.R148TwoSidedM0
import RauzyN4.R148LocalReducedH0
import RauzyN4.OriginalBoundaryPunctureExhaustion

/-! Genuine reduced integer H0 bonding maps for the two actual sides of the
unchanged original tile.  No assertion in H1 or boundary recognition is made. -/
noncomputable section
namespace RauzyN4.R148OriginalSideHomology
open Set Filter Topology IntegerHomology
set_option autoImplicit false

/-- Every original interior-side neighborhood has a smaller neighborhood
whose actual inclusion induces zero on reduced integer singular H0. -/
theorem interior_reducedZero_map_zero (x : stablePlane)
    (hx : x ∈ planeTranslate 0) (ε : ℝ) (hε : 0 < ε) :
    ∃ δ : ℝ, ∃ (_ : 0 < δ), ∃ hδε : δ ≤ ε,
      reducedZeroMap (setInclusion
        (sideBall_mono (interior (planeTranslate 0)) x hδε)) = 0 :=
  sideM0_reducedZero_map_zero
    (originalInteriorM0_sideM0At R148TwoSidedM0.original_two_sided_M0.1 x hx) ε hε

/-- The corresponding actual exterior-side inclusion statement. -/
theorem exterior_reducedZero_map_zero (x : stablePlane)
    (hx : x ∈ planeTranslate 0) (ε : ℝ) (hε : 0 < ε) :
    ∃ δ : ℝ, ∃ (_ : 0 < δ), ∃ hδε : δ ≤ ε,
      reducedZeroMap (setInclusion
        (sideBall_mono ((planeTranslate 0)ᶜ) x hδε)) = 0 :=
  sideM0_reducedZero_map_zero
    (exteriorM0At_sideM0At (R148TwoSidedM0.original_two_sided_M0.2 x hx)) ε hε

theorem interior_reducedZero_proZero (x : stablePlane)
    (hx : x ∈ planeTranslate 0) (r : ℕ → ℝ)
    (hpos : ∀ n, 0 < r n) (hanti : Antitone r)
    (hsmall : ∀ δ : ℝ, 0 < δ → ∃ k : ℕ, r k ≤ δ) :
    ∀ n : ℕ, ∃ m : ℕ, ∃ hnm : n ≤ m,
      reducedZeroMap (setInclusion
        (sideBall_mono (interior (planeTranslate 0)) x (hanti hnm))) = 0 :=
  sideM0_reducedZero_proZero
    (originalInteriorM0_sideM0At R148TwoSidedM0.original_two_sided_M0.1 x hx)
    r hpos hanti hsmall

theorem exterior_reducedZero_proZero (x : stablePlane)
    (hx : x ∈ planeTranslate 0) (r : ℕ → ℝ)
    (hpos : ∀ n, 0 < r n) (hanti : Antitone r)
    (hsmall : ∀ δ : ℝ, 0 < δ → ∃ k : ℕ, r k ≤ δ) :
    ∀ n : ℕ, ∃ m : ℕ, ∃ hnm : n ≤ m,
      reducedZeroMap (setInclusion
        (sideBall_mono ((planeTranslate 0)ᶜ) x (hanti hnm))) = 0 :=
  sideM0_reducedZero_proZero
    (exteriorM0At_sideM0At (R148TwoSidedM0.original_two_sided_M0.2 x hx))
    r hpos hanti hsmall


/-- Cofinality of the very radii used by the accepted compact/open puncture
exhaustion, not a new abstract radius system. -/
theorem exhaustion_radius_small (δ : ℝ) (hδ : 0 < δ) :
    ∃ k : ℕ, BoundaryPunctureExhaustion.εn k ≤ δ := by
  have hev : ∀ᶠ n : ℕ in Filter.atTop, BoundaryPunctureExhaustion.εn n < δ :=
    BoundaryPunctureExhaustion.εn_tendsto_zero.eventually (eventually_lt_nhds hδ)
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 hev
  exact ⟨N, (hN N le_rfl).le⟩

/-- Actual boundary centers and the accepted puncture-exhaustion radii. -/
theorem boundary_interior_reducedZero_proZero (p : BoundarySpace) :
    ∀ n : ℕ, ∃ m : ℕ, ∃ hnm : n ≤ m,
      reducedZeroMap (setInclusion (sideBall_mono
        (interior (planeTranslate 0)) p.val
        (BoundaryPunctureExhaustion.εn_antitone hnm))) = 0 :=
  interior_reducedZero_proZero p.val
    ((planeTranslate_isClosed 0).frontier_subset p.property)
    BoundaryPunctureExhaustion.εn BoundaryPunctureExhaustion.εn_pos
    BoundaryPunctureExhaustion.εn_antitone exhaustion_radius_small

theorem boundary_exterior_reducedZero_proZero (p : BoundarySpace) :
    ∀ n : ℕ, ∃ m : ℕ, ∃ hnm : n ≤ m,
      reducedZeroMap (setInclusion (sideBall_mono
        ((planeTranslate 0)ᶜ) p.val
        (BoundaryPunctureExhaustion.εn_antitone hnm))) = 0 :=
  exterior_reducedZero_proZero p.val
    ((planeTranslate_isClosed 0).frontier_subset p.property)
    BoundaryPunctureExhaustion.εn BoundaryPunctureExhaustion.εn_pos
    BoundaryPunctureExhaustion.εn_antitone exhaustion_radius_small

end RauzyN4.R148OriginalSideHomology
