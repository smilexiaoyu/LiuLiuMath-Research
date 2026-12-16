import RauzyN4.PinnedLoopCompatible

/-! Candidate revision: the first native trial failed; this revision has not
yet been accepted.

The geometric input is an actual disk D in an ambient space, attached to the
actual closed set X precisely along its boundary. The basepoint b is arbitrary
in X. A connector q from b to the boundary loop basepoint remains explicit.

The upstream BoundaryGeneration API already proves surjectivity at every
original basepoint and one inclusion for the kernel. The reverse inclusion
below uses the actual boundary loop's factorization through the contractible
disk. No PL-manifold union, handle retraction, or identification of an end-cap
loop with a different central-disk loop is asserted in this file.
-/

noncomputable section

open Set
open scoped ContinuousMap
open DifferentialGeometry.Topology

-- Official replay transfers checked declarations without the source module's
-- abbreviation metadata. Supply the original subtype topology and coercion by
-- explicitly unfolding the checked definition, without changing its attributes.
local instance closedCellTopologicalSpace (n : ℕ) : TopologicalSpace (ClosedCell n) := by
  unfold ClosedCell
  infer_instance

local instance closedCellCoeOut (n : ℕ) :
    CoeOut (ClosedCell n) (EuclideanSpace ℝ (Fin n)) := by
  unfold ClosedCell
  exact ⟨Subtype.val⟩

namespace RauzyN4.ExteriorHandleCellAttachment

universe u

set_option autoImplicit false

/-- The upstream composite is the original inclusion of X in the actual union,
with the same original basepoint. -/
theorem attachedTwoCellFundamentalGroupHom_eq_inclusion
    {Y : Type u} [TopologicalSpace Y] {X D : Set Y}
    (e : ClosedCell 2 ≃ₜ D)
    (hboundary : ∀ d : ClosedCell 2, (e d : Y) ∈ X ↔
      ‖(d : EuclideanSpace ℝ (Fin 2))‖ = 1) (b : X) :
    attachedTwoCellFundamentalGroupHom e hboundary b =
      FundamentalGroup.map (attachedCellUnionInclusion (X := X) (D := D)) b := by
  let k := attachedCellBaseToOuter e hboundary
  let j := VanKampen.subsetToAmbient (attachedCellOuter (X := X) e)
  change (FundamentalGroup.map j (k b)).comp (FundamentalGroup.map k b) =
    FundamentalGroup.map (j.comp k) b
  ext g
  exact Path.Homotopic.Quotient.map_comp.symm

/-- A closed cell is contractible; this pays the disk-side trivial group used
below without adding a simply-connected-disk premise to the final theorem. -/
theorem contractibleSpace_of_closedCellHomeomorph
    {Y : Type u} [TopologicalSpace Y] {D : Set Y}
    (e : ClosedCell 2 ≃ₜ D) : ContractibleSpace D := by
  have hconv : Convex ℝ
      ({x : EuclideanSpace ℝ (Fin 2) | ‖x‖ ≤ 1} : Set _) := by
    simpa only [Metric.closedBall, dist_zero_right] using
      (convex_closedBall (0 : EuclideanSpace ℝ (Fin 2)) (1 : ℝ))
  letI : ContractibleSpace (ClosedCell 2) :=
    hconv.contractibleSpace ⟨0, by simp⟩
  exact e.symm.contractibleSpace

/-- The original inclusion X -> X union D is onto on fundamental groups at
every original basepoint b, including basepoints outside the attaching locus. -/
theorem surjective_actual_inclusion
    {Y : Type u} [TopologicalSpace Y] [T1Space Y]
    {X D : Set Y} [PathConnectedSpace X]
    (e : ClosedCell 2 ≃ₜ D) (hX : IsClosed X) (hD : IsClosed D)
    (hboundary : ∀ d : ClosedCell 2, (e d : Y) ∈ X ↔
      ‖(d : EuclideanSpace ℝ (Fin 2))‖ = 1) (b : X) :
    Function.Surjective (FundamentalGroup.map
      (⟨Set.inclusion (Set.subset_union_left : X ⊆ X ∪ D),
        continuous_inclusion _⟩ : C(X, ↥(X ∪ D))) b) := by
  change Function.Surjective
    (FundamentalGroup.map (attachedCellUnionInclusion (X := X) (D := D)) b)
  rw [← attachedTwoCellFundamentalGroupHom_eq_inclusion e hboundary b]
  exact surjective_attachedTwoCellFundamentalGroupHom e hX hD hboundary b

/-- A free loop carried by the attached disk, transported along any connector
in X, becomes trivial under the actual inclusion into X union D. -/
theorem mapped_loopRepresentativeAlong_eq_one_of_mem_disk
    {Y : Type u} [TopologicalSpace Y] {X D : Set Y}
    [SimplyConnectedSpace D]
    (L : freeLoop X) (hLD : ∀ θ, (L θ : Y) ∈ D)
    (b : X) (q : Path b (L 0)) :
    FundamentalGroup.map (attachedCellUnionInclusion (X := X) (D := D)) b
      (loopRepresentativeAlong q (⟨L, rfl⟩ : basedCircleLoop (L 0))) = 1 := by
  let i : C(X, ↥(X ∪ D)) := attachedCellUnionInclusion
  let j : C(D, ↥(X ∪ D)) := ContinuousMap.inclusion Set.subset_union_right
  let LD : freeLoop D :=
    ⟨fun θ => ⟨(L θ : Y), hLD θ⟩,
      (continuous_subtype_val.comp L.continuous).subtype_mk _⟩
  have hloop : FundamentalGroup.map i (L 0)
      (basedCircleFundamentalGroupClass (⟨L, rfl⟩ : basedCircleLoop (L 0))) =
      FundamentalGroup.map j (LD 0)
        (basedCircleFundamentalGroupClass (⟨LD, rfl⟩ : basedCircleLoop (LD 0))) := by
    change Path.Homotopic.Quotient.mk
        ((circleToPath (⟨L, rfl⟩ : basedCircleLoop (L 0))).map i.continuous) =
      Path.Homotopic.Quotient.mk
        ((circleToPath (⟨LD, rfl⟩ : basedCircleLoop (LD 0))).map j.continuous)
    congr 1
  have htrivial : FundamentalGroup.map i (L 0)
      (basedCircleFundamentalGroupClass (⟨L, rfl⟩ : basedCircleLoop (L 0))) = 1 := by
    rw [hloop, Subsingleton.elim
      (basedCircleFundamentalGroupClass (⟨LD, rfl⟩ : basedCircleLoop (LD 0))) 1,
      map_one]
    all_goals rfl
  change FundamentalGroup.map i b
    (fundamentalGroupChangeBasepoint q
      (basedCircleFundamentalGroupClass (⟨L, rfl⟩ : basedCircleLoop (L 0)))) = 1
  rw [← fundamentalGroupChangeBasepoint_map i q, htrivial, map_one]
  all_goals rfl

/-- Exact kernel, retaining both the original basepoint and an arbitrary
chosen connector. The generator is the actual attaching-boundary free loop,
conjugated along q; it is not an unrelated abstract kernel element. -/
theorem ker_actual_inclusion_eq_normalClosure_boundary_meridian
    {Y : Type u} [TopologicalSpace Y] [T1Space Y]
    {X D : Set Y} [PathConnectedSpace X]
    (e : ClosedCell 2 ≃ₜ D) (hX : IsClosed X) (hD : IsClosed D)
    (hboundary : ∀ d : ClosedCell 2, (e d : Y) ∈ X ↔
      ‖(d : EuclideanSpace ℝ (Fin 2))‖ = 1)
    (b : X)
    (q : Path b (attachedTwoCellBoundaryFreeLoop e hX hD hboundary 0)) :
    MonoidHom.ker (FundamentalGroup.map
      (⟨Set.inclusion (Set.subset_union_left : X ⊆ X ∪ D),
        continuous_inclusion _⟩ : C(X, ↥(X ∪ D))) b) =
      Subgroup.normalClosure
        ({loopRepresentativeAlong q
          (⟨attachedTwoCellBoundaryFreeLoop e hX hD hboundary, rfl⟩ :
            basedCircleLoop (attachedTwoCellBoundaryFreeLoop e hX hD hboundary 0))} :
          Set (FundamentalGroup X b)) := by
  classical
  let L := attachedTwoCellBoundaryFreeLoop e hX hD hboundary
  let γ : FundamentalGroup X b :=
    loopRepresentativeAlong q (⟨L, rfl⟩ : basedCircleLoop (L 0))
  let K : Subgroup (FundamentalGroup X b) := Subgroup.normalClosure {γ}
  change MonoidHom.ker
    (FundamentalGroup.map (attachedCellUnionInclusion (X := X) (D := D)) b) = K
  apply le_antisymm
  · rw [← attachedTwoCellFundamentalGroupHom_eq_inclusion e hboundary b]
    apply ker_attachedTwoCellFundamentalGroupHom_le_of_loopClassMeets
      e hX hD hboundary b K
    refine ⟨γ, ?_, ?_⟩
    · apply ConjClasses.mem_carrier_iff_mk_eq.mpr
      exact (FreeLoop.conjugacyClass_eq_mk_loopRepresentativeAlong q
        (⟨L, rfl⟩ : basedCircleLoop (L 0))).symm
    · exact Subgroup.subset_normalClosure (Set.mem_singleton γ)
  · apply Subgroup.normalClosure_le_normal
    rintro g rfl
    apply MonoidHom.mem_ker.mpr
    letI : ContractibleSpace D := contractibleSpace_of_closedCellHomeomorph e
    letI : SimplyConnectedSpace D := SimplyConnectedSpace.ofContractible D
    exact mapped_loopRepresentativeAlong_eq_one_of_mem_disk L
      (attachedTwoCellBoundaryFreeLoop_mem_attached_cell e hX hD hboundary) b q

/-- The formula is independent of the chosen connector at the same original
basepoint. This follows from the already identified actual kernel. -/
theorem normalClosure_boundary_meridian_eq_of_connectors
    {Y : Type u} [TopologicalSpace Y] [T1Space Y]
    {X D : Set Y} [PathConnectedSpace X]
    (e : ClosedCell 2 ≃ₜ D) (hX : IsClosed X) (hD : IsClosed D)
    (hboundary : ∀ d : ClosedCell 2, (e d : Y) ∈ X ↔
      ‖(d : EuclideanSpace ℝ (Fin 2))‖ = 1)
    (b : X)
    (q₁ q₂ : Path b (attachedTwoCellBoundaryFreeLoop e hX hD hboundary 0)) :
    Subgroup.normalClosure
        ({loopRepresentativeAlong q₁
          (⟨attachedTwoCellBoundaryFreeLoop e hX hD hboundary, rfl⟩ :
            basedCircleLoop (attachedTwoCellBoundaryFreeLoop e hX hD hboundary 0))} :
          Set (FundamentalGroup X b)) =
      Subgroup.normalClosure
        ({loopRepresentativeAlong q₂
          (⟨attachedTwoCellBoundaryFreeLoop e hX hD hboundary, rfl⟩ :
            basedCircleLoop (attachedTwoCellBoundaryFreeLoop e hX hD hboundary 0))} :
          Set (FundamentalGroup X b)) := by
  exact (ker_actual_inclusion_eq_normalClosure_boundary_meridian
    e hX hD hboundary b q₁).symm.trans
      (ker_actual_inclusion_eq_normalClosure_boundary_meridian e hX hD hboundary b q₂)

/-- The original maps commute after including the actual attached union into
any larger ambient set. This equality keeps the original basepoint b. -/
theorem actual_inclusion_comp
    {Y : Type u} [TopologicalSpace Y] {X D U : Set Y}
    (hXU : X ⊆ U) (hDU : D ⊆ U) (b : X) :
    (FundamentalGroup.map
      (⟨Set.inclusion (Set.union_subset hXU hDU), continuous_inclusion _⟩ :
        C(↥(X ∪ D), U)) ⟨b, Or.inl b.property⟩).comp
      (FundamentalGroup.map
        (⟨Set.inclusion (Set.subset_union_left : X ⊆ X ∪ D),
          continuous_inclusion _⟩ : C(X, ↥(X ∪ D))) b) =
      FundamentalGroup.map
        (⟨Set.inclusion hXU, continuous_inclusion _⟩ : C(X, U)) b := by
  ext g
  induction g using Path.Homotopic.Quotient.ind with
  | mk p => rfl

end RauzyN4.ExteriorHandleCellAttachment
