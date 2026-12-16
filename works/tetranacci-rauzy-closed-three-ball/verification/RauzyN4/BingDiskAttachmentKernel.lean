import RauzyN4.PinnedLoopCompatible
import RauzyN4.BingSimplexNormedBall
import Mathlib.Tactic

/-!
Research continuation, 2026-11-17. NOT NATIVE VERIFIED.

Attaching an actual PL two-disk along its entire rim preserves the vanishing
of the inclusion-induced fundamental-group homomorphism into a fixed ambient
set. The proof uses the actual closed-cell surjection already kernel-replayed
by PinnedLoopCompatible; it does not assume a surjection or a disk-retraction
certificate. Arbitrary basepoints are covered by actual paths in the union.
-/

noncomputable section
open Set Topology
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear
open scoped ContinuousMap

namespace RauzyN4.BingDiskAttachmentKernel

-- Official replay preserves the checked definition but not abbreviation
-- metadata; these local instances explicitly unfold the same ClosedCell.
private def closedCellTopologicalSpace (n : ℕ) : TopologicalSpace (ClosedCell n) := by
  unfold ClosedCell
  infer_instance

private def closedCellCoeOut (n : ℕ) :
    CoeOut (ClosedCell n) (EuclideanSpace ℝ (Fin n)) := by
  unfold ClosedCell
  exact ⟨Subtype.val⟩

attribute [local instance] closedCellTopologicalSpace closedCellCoeOut

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1600000

universe u v

private theorem changeBasepoint_map_universes
    {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y]
    {b x : X} (f : C(X, Y)) (q : Path b x) (g : FundamentalGroup X x) :
    fundamentalGroupChangeBasepoint (q.map f.continuous)
        (FundamentalGroup.map f x g) =
      FundamentalGroup.map f b (fundamentalGroupChangeBasepoint q g) := by
  induction g using Path.Homotopic.Quotient.ind with
  | mk p =>
    change Path.Homotopic.Quotient.mk
        (((q.map f.continuous).trans (p.map f.continuous)).trans
          (q.map f.continuous).symm) =
      Path.Homotopic.Quotient.mk (((q.trans p).trans q.symm).map f.continuous)
    rw [Path.map_trans, Path.map_trans, Path.map_symm]

/-- Vanishing of one inclusion homomorphism propagates to all basepoints
through actual paths, with no assumption on the target fundamental group. -/
theorem fundamentalGroup_map_eq_one_at_all_of_at
    {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y]
    [PathConnectedSpace X] (f : C(X, Y)) (b : X)
    (hzero : ∀ g : FundamentalGroup X b, FundamentalGroup.map f b g = 1)
    (x : X) (g : FundamentalGroup X x) : FundamentalGroup.map f x g = 1 := by
  let q : Path b x := PathConnectedSpace.somePath b x
  apply (fundamentalGroupChangeBasepoint (q.map f.continuous)).injective
  calc
    fundamentalGroupChangeBasepoint (q.map f.continuous)
        (FundamentalGroup.map f x g) =
        FundamentalGroup.map f b (fundamentalGroupChangeBasepoint q g) :=
      changeBasepoint_map_universes f q g
    _ = 1 := hzero _
    _ = fundamentalGroupChangeBasepoint (q.map f.continuous) 1 := (map_one _).symm

/-- The paid two-cell composite is literally the original inclusion into
the set union, at the same original basepoint. -/
theorem surjective_inclusion_of_closed_cell
    {Y : Type u} [TopologicalSpace Y] [T1Space Y]
    {X D : Set Y} [PathConnectedSpace X]
    (e : ClosedCell 2 ≃ₜ D) (hX : IsClosed X) (hD : IsClosed D)
    (hboundary : ∀ d : ClosedCell 2, (e d : Y) ∈ X ↔
      ‖(d : EuclideanSpace ℝ (Fin 2))‖ = 1) (b : X) :
    Function.Surjective (FundamentalGroup.map
      (⟨Set.inclusion (Set.subset_union_left : X ⊆ X ∪ D),
        continuous_inclusion _⟩ : C(X, ↥(X ∪ D))) b) := by
  have hsurj := surjective_attachedTwoCellFundamentalGroupHom e hX hD hboundary b
  have heq : attachedTwoCellFundamentalGroupHom e hboundary b =
      FundamentalGroup.map
        (⟨Set.inclusion (Set.subset_union_left : X ⊆ X ∪ D),
          continuous_inclusion _⟩ : C(X, ↥(X ∪ D))) b := by
    let k := attachedCellBaseToOuter e hboundary
    let j := VanKampen.subsetToAmbient (attachedCellOuter (X := X) e)
    change (FundamentalGroup.map j (k b)).comp (FundamentalGroup.map k b) =
      FundamentalGroup.map (j.comp k) b
    ext g
    exact Path.Homotopic.Quotient.map_comp.symm
  rwa [heq] at hsurj

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]

-- These full proof bodies supply the helpers absent from the actual replay
-- object. They use the already rechecked current NormedBall construction.
private def simplexClosedCellHomeomorph : stdSimplex ℝ (Fin 3) ≃ₜ ClosedCell 2 :=
  (BingSimplexNormedBall.stdSimplexNormedBallHomeomorph
      (EuclideanSpace.equiv (Fin 2) ℝ).symm).trans
    (Homeomorph.setCongr (by
      ext x
      change dist x 0 ≤ 1 ↔ ‖x‖ ≤ 1
      rw [dist_zero_right]))

private theorem simplexClosedCellHomeomorph_norm_eq_one_iff
    (s : stdSimplex ℝ (Fin 3)) :
    ‖(simplexClosedCellHomeomorph s : EuclideanSpace ℝ (Fin 2))‖ = 1 ↔
      s ∈ DifferentialGeometry.Simplex.boundary (Fin 3) := by
  change ‖(BingSimplexNormedBall.stdSimplexNormedBallHomeomorph
    (EuclideanSpace.equiv (Fin 2) ℝ).symm s).val‖ = 1 ↔ _
  simpa only [Metric.mem_sphere, dist_zero_right, Nat.reduceAdd] using
    (BingSimplexNormedBall.stdSimplexNormedBallHomeomorph_mem_sphere_iff
      (EuclideanSpace.equiv (Fin 2) ℝ).symm s)

private theorem triangleBoundary_nonempty : (stdSimplexBoundary 2).Nonempty := by
  refine ⟨Pi.single (0 : Fin 3) 1, single_mem_stdSimplex ℝ 0, 1, ?_⟩
  simp

/-- A PL disk with exact rim intersection supplies the actual closed-cell
homeomorphism and its whole attaching-boundary equivalence. -/
theorem exists_closedCell_homeomorph_of_exact_rim
    {X D : Set E} {r : (Fin 3 → ℝ) → E}
    (hr : IsPLHomeomorphOn r (stdSimplex ℝ (Fin 3)) D)
    (hmeet : X ∩ D = r '' stdSimplexBoundary 2) :
    ∃ e : ClosedCell 2 ≃ₜ D,
      ∀ d : ClosedCell 2, (e d : E) ∈ X ↔
        ‖(d : EuclideanSpace ℝ (Fin 2))‖ = 1 := by
  let c := simplexClosedCellHomeomorph
  let e : ClosedCell 2 ≃ₜ D := c.symm.trans hr.homeomorph
  refine ⟨e, ?_⟩
  intro d
  let s := c.symm d
  change r s.val ∈ X ↔ _
  have hc : c s = d := c.apply_symm_apply d
  constructor
  · intro hx
    have himage : r s.val ∈ r '' stdSimplexBoundary 2 :=
      hmeet.subset ⟨hx, hr.bijOn.mapsTo s.property⟩
    obtain ⟨t, ht, hts⟩ := himage
    have hst : s.val = t := hr.bijOn.injOn s.property ht.1 hts.symm
    have hsboundary : s ∈ DifferentialGeometry.Simplex.boundary (Fin 3) := by
      change ∃ j : Fin 3, s.val j = 0
      rw [hst]
      exact ht.2
    have hnorm := (simplexClosedCellHomeomorph_norm_eq_one_iff s).mpr hsboundary
    change ‖(c s : EuclideanSpace ℝ (Fin 2))‖ = 1 at hnorm
    rwa [hc] at hnorm
  · intro hd
    have hnorm : ‖(c s : EuclideanSpace ℝ (Fin 2))‖ = 1 := by rwa [hc]
    have hsboundary := (simplexClosedCellHomeomorph_norm_eq_one_iff s).mp hnorm
    exact (hmeet.symm.subset ⟨s.val, ⟨s.property, hsboundary⟩, rfl⟩).1

/-- An attached PL disk meets the old set along a nonempty actual circle,
so its union with a path-connected old set is path connected. -/
theorem isPathConnected_union_of_exact_rim
    {X D : Set E} {r : (Fin 3 → ℝ) → E}
    (hX : IsPathConnected X)
    (hr : IsPLHomeomorphOn r (stdSimplex ℝ (Fin 3)) D)
    (hmeet : X ∩ D = r '' stdSimplexBoundary 2) : IsPathConnected (X ∪ D) := by
  letI : PathConnectedSpace D :=
    hr.homeomorph.surjective.pathConnectedSpace hr.homeomorph.continuous
  apply hX.union (isPathConnected_iff_pathConnectedSpace.mpr inferInstance)
  obtain ⟨s, hs⟩ := triangleBoundary_nonempty
  exact ⟨r s, hmeet.symm.subset ⟨s, hs, rfl⟩⟩

/-- Attaching one actual PL disk cannot create a new nontrivial image in
the ambient fundamental group. The conclusion covers every union basepoint. -/
theorem fundamentalGroup_map_eq_one_of_pl_disk_attachment
    {X D U : Set E} {r : (Fin 3 → ℝ) → E}
    (hXc : IsClosed X) (hXp : IsPathConnected X)
    (hr : IsPLHomeomorphOn r (stdSimplex ℝ (Fin 3)) D)
    (hmeet : X ∩ D = r '' stdSimplexBoundary 2)
    (hXU : X ⊆ U) (hDU : D ⊆ U)
    (hzero : ∀ x : X, ∀ g : FundamentalGroup X x,
      FundamentalGroup.map
        (⟨Set.inclusion hXU, continuous_inclusion hXU⟩ : C(X, U)) x g = 1) :
    ∀ x : ↥(X ∪ D), ∀ g : FundamentalGroup ↥(X ∪ D) x,
      FundamentalGroup.map
        (⟨Set.inclusion (union_subset hXU hDU), continuous_inclusion _⟩ :
          C(↥(X ∪ D), U)) x g = 1 := by
  letI : PathConnectedSpace X := isPathConnected_iff_pathConnectedSpace.mp hXp
  letI : PathConnectedSpace ↥(X ∪ D) := isPathConnected_iff_pathConnectedSpace.mp
    (isPathConnected_union_of_exact_rim hXp hr hmeet)
  obtain ⟨e, hboundary⟩ := exists_closedCell_homeomorph_of_exact_rim hr hmeet
  have hDc : IsClosed D := (show IsPLBall 2 D from ⟨r, hr⟩).isPolyhedron.isClosed
  obtain ⟨b, hb⟩ := hXp.nonempty
  let bX : X := ⟨b, hb⟩
  let j : C(X, ↥(X ∪ D)) := ⟨Set.inclusion subset_union_left, continuous_inclusion _⟩
  let i : C(↥(X ∪ D), U) :=
    ⟨Set.inclusion (union_subset hXU hDU), continuous_inclusion _⟩
  have hsurj : Function.Surjective (FundamentalGroup.map j bX) :=
    surjective_inclusion_of_closed_cell e hXc hDc hboundary bX
  have hbased : ∀ g : FundamentalGroup ↥(X ∪ D) (j bX),
      FundamentalGroup.map i (j bX) g = 1 := by
    intro g
    obtain ⟨g₀, rfl⟩ := hsurj g
    have hz := hzero bX g₀
    change Path.Homotopic.Quotient.map g₀ (i.comp j) =
      Path.Homotopic.Quotient.refl (i (j bX)) at hz
    rw [Path.Homotopic.Quotient.map_comp] at hz
    exact hz
  exact fundamentalGroup_map_eq_one_at_all_of_at i (j bX) hbased

/-- Restriction to any actual subset preserves the vanishing image. -/
theorem fundamentalGroup_map_eq_one_of_subset
    {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    (j : C(X, Y)) (i : C(Y, Z))
    (hzero : ∀ y : Y, ∀ g : FundamentalGroup Y y, FundamentalGroup.map i y g = 1)
    (x : X) (g : FundamentalGroup X x) : FundamentalGroup.map (i.comp j) x g = 1 := by
  change Path.Homotopic.Quotient.map g (i.comp j) =
    Path.Homotopic.Quotient.refl (i (j x))
  rw [Path.Homotopic.Quotient.map_comp]
  exact hzero (j x) (FundamentalGroup.map j x g)

end RauzyN4.BingDiskAttachmentKernel
