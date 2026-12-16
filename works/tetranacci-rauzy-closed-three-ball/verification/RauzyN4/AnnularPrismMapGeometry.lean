import RauzyN4.AnnularPrismClosedCut

/-! Exact naturality of actual product cuts.  A map with its actual
product trace and its actual product-coordinate formula preserves all
axial subsets by exact preimage, including both overlap bands, the
middle core, and both closed cut pieces.  No maps-of-covers or induced
group-map hypotheses are imposed. -/

noncomputable section
open Set Topology Classical
open scoped ContinuousMap

namespace RauzyN4.AnnularPrismMapGeometry

open AnnularPrismClosedCut

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

variable {A B X Y : Type*} [TopologicalSpace A] [TopologicalSpace B]
  [TopologicalSpace X] [TopologicalSpace Y]
  {WS : Set X} {WT : Set Y}
  (es : (A × unitInterval) ≃ₜ WS) (et : (B × unitInterval) ≃ₜ WT)
  (f : C(X, Y)) (j : A → B)
  (htrace : f ⁻¹' WT = WS)
  (hcomm : ∀ p : A × unitInterval, f (es p) = (et (j p.1, p.2) : Y))

include j htrace hcomm

theorem preimage_time_set (q : unitInterval → Prop) :
    f ⁻¹' ((fun p : B × unitInterval => (et p : Y)) '' {p | q p.2}) =
      (fun p : A × unitInterval => (es p : X)) '' {p | q p.2} := by
  ext x
  constructor
  · rintro ⟨r, hr, hrx⟩
    have hrx' : (et r : Y) = f x := hrx
    have hfx : f x ∈ WT := by rw [← hrx']; exact (et r).property
    have hx : x ∈ WS := htrace.subset hfx
    obtain ⟨p, hp⟩ := es.surjective ⟨x, hx⟩
    have hpx : (es p : X) = x := congrArg Subtype.val hp
    have heq : (j p.1, p.2) = r := by
      apply et.injective
      apply Subtype.ext
      calc
        (et (j p.1, p.2) : Y) = f (es p) := (hcomm p).symm
        _ = f x := congrArg f hpx
        _ = (et r : Y) := hrx'.symm
    refine ⟨p, ?_, hpx⟩
    change q p.2
    rw [congrArg Prod.snd heq]
    exact hr
  · rintro ⟨p, hp, rfl⟩
    exact ⟨(j p.1, p.2), hp, (hcomm p).symm⟩

theorem preimage_band (a b : ℝ) : f ⁻¹' band et a b = band es a b :=
  preimage_time_set es et f j htrace hcomm (fun t => a < (t : ℝ) ∧ (t : ℝ) < b)

theorem preimage_closedBand (a b : ℝ) : f ⁻¹' closedBand et a b = closedBand es a b :=
  preimage_time_set es et f j htrace hcomm (fun t => a ≤ (t : ℝ) ∧ (t : ℝ) ≤ b)

theorem preimage_level (a : ℝ) : f ⁻¹' level et a = level es a :=
  preimage_time_set es et f j htrace hcomm (fun t => (t : ℝ) = a)

theorem mapsTo_band (a b : ℝ) : MapsTo f (band es a b) (band et a b) :=
  fun _ hx => (preimage_band es et f j htrace hcomm a b).symm.subset hx

theorem mapsTo_closedBand (a b : ℝ) : MapsTo f (closedBand es a b) (closedBand et a b) :=
  fun _ hx => (preimage_closedBand es et f j htrace hcomm a b).symm.subset hx

theorem mapsTo_cut (a b : ℝ) : MapsTo f (band es a b)ᶜ (band et a b)ᶜ := by
  intro x hx hfx
  exact hx ((preimage_band es et f j htrace hcomm a b).subset hfx)

theorem mapsTo_core_complement (a : ℝ) : MapsTo f (level es a)ᶜ (level et a)ᶜ := by
  intro x hx hfx
  exact hx ((preimage_level es et f j htrace hcomm a).subset hfx)

end RauzyN4.AnnularPrismMapGeometry
