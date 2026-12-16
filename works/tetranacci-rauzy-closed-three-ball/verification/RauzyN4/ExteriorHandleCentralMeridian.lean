import RauzyN4.ExteriorHandlePi1

/-!
# Transport the actual cap relation to the original central disk

The cap loop is lifted through the actual prism homeomorphism.  Its disk
coordinate is held fixed while its interval coordinate moves to the slice
corresponding to height zero in the original [-1,1] prism.  This gives a free
homotopy inside the original core.  The center identity then identifies the
endpoint pointwise with the original disk map on exactly the same circle
parameter.  No inference from equality of loop images is used.

This scratch module awaits the checkpoint owner's native Lean acceptance.
-/

noncomputable section

open Set Topology
open scoped ContinuousMap
open DifferentialGeometry.Topology
open DifferentialGeometry.Topology.PiecewiseLinear
open RauzyN4.ExteriorHandlePi1

namespace RauzyN4.ExteriorHandleCentralMeridian

set_option autoImplicit false
set_option Elab.async false
local instance (n : ℕ) : TopologicalSpace (ClosedCell n) := by
  unfold ClosedCell
  infer_instance

local instance (n : ℕ) : CoeOut (ClosedCell n) (EuclideanSpace ℝ (Fin n)) := by
  unfold ClosedCell
  exact ⟨Subtype.val⟩

/-- Conjugate elements have the same normally generated subgroup. -/
theorem normalClosure_singleton_eq_of_conjClasses_eq
    {G : Type*} [Group G] {a b : G}
    (h : ConjClasses.mk a = ConjClasses.mk b) :
    Subgroup.normalClosure ({a} : Set G) = Subgroup.normalClosure ({b} : Set G) := by
  apply le_antisymm
  · apply Subgroup.normalClosure_le_normal
    intro x hx
    have hx' : x = a := Set.mem_singleton_iff.mp hx
    subst x
    apply (conjugacyClassMeets_iff_carrier_subset
      (ConjClasses.mk a) (Subgroup.normalClosure ({b} : Set G))).mp ?_
        (ConjClasses.mem_carrier_iff_mk_eq.mpr rfl)
    rw [h]
    exact ⟨b, ConjClasses.mem_carrier_iff_mk_eq.mpr rfl,
      Subgroup.subset_normalClosure (Set.mem_singleton b)⟩
  · apply Subgroup.normalClosure_le_normal
    intro x hx
    have hx' : x = b := Set.mem_singleton_iff.mp hx
    subst x
    apply (conjugacyClassMeets_iff_carrier_subset
      (ConjClasses.mk b) (Subgroup.normalClosure ({a} : Set G))).mp ?_
        (ConjClasses.mem_carrier_iff_mk_eq.mpr rfl)
    rw [← h]
    exact ⟨a, ConjClasses.mem_carrier_iff_mk_eq.mpr rfl,
      Subgroup.subset_normalClosure (Set.mem_singleton a)⟩

/-- Free homotopy suffices for equality of the normal closures, with arbitrary
connectors from the same original basepoint. -/
theorem normalClosure_loopRepresentativeAlong_eq_of_homotopic
    {X : Type*} [TopologicalSpace X] [PathConnectedSpace X]
    {L M : freeLoop X} (h : L.Homotopic M) (b : X)
    (p : Path b (L 0)) (q : Path b (M 0)) :
    Subgroup.normalClosure
        ({loopRepresentativeAlong p (⟨L, rfl⟩ : basedCircleLoop (L 0))} :
          Set (FundamentalGroup X b)) =
      Subgroup.normalClosure
        ({loopRepresentativeAlong q (⟨M, rfl⟩ : basedCircleLoop (M 0))} :
          Set (FundamentalGroup X b)) := by
  apply normalClosure_singleton_eq_of_conjClasses_eq
  exact (FreeLoop.conjugacyClass_eq_mk_loopRepresentativeAlong p
    (⟨L, rfl⟩ : basedCircleLoop (L 0))).symm.trans
      ((FreeLoop.conjugacyClass_eq_of_homotopic h b).trans
        (FreeLoop.conjugacyClass_eq_mk_loopRepresentativeAlong q
          (⟨M, rfl⟩ : basedCircleLoop (M 0))))

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E]
    {N B W : Set E} {f : (Fin 3 → ℝ) × ℝ → E}

/-- Coordinates of the already chosen actual cap loop, through the actual
prism homeomorphism.  No replacement loop is chosen. -/
def capPrismCoordinates
    (hf : IsPLHomeomorphOn f (stdSimplex ℝ (Fin 3) ×ˢ Icc (-1 : ℝ) 1) B)
    (hBN : B ∩ N = W)
    (hW : W = f '' (stdSimplexBoundary 2 ×ˢ Icc (-1 : ℝ) 1))
    (hN : IsClosed N) : C(loopCircle, HandlePrism) :=
  let L := thickeningCapBoundaryLoop hf hBN hW hN
  let LB : C(loopCircle, B) :=
    ⟨fun θ => ⟨(L θ : E),
      (hBN.symm.subset (thickeningCapBoundaryLoop_mem_wall hf hBN hW hN θ)).1⟩,
      (continuous_subtype_val.comp L.continuous).subtype_mk _⟩
  (⟨(simplexPrismHomeomorph hf).symm, (simplexPrismHomeomorph hf).symm.continuous⟩ :
    C(B, HandlePrism)).comp LB

theorem capPrismCoordinates_apply
    (hf : IsPLHomeomorphOn f (stdSimplex ℝ (Fin 3) ×ˢ Icc (-1 : ℝ) 1) B)
    (hBN : B ∩ N = W)
    (hW : W = f '' (stdSimplexBoundary 2 ×ˢ Icc (-1 : ℝ) 1))
    (hN : IsClosed N) (θ : loopCircle) :
    (simplexPrismHomeomorph hf (capPrismCoordinates hf hBN hW hN θ) : E) =
      (thickeningCapBoundaryLoop hf hBN hW hN θ : E) := by
  let y : B := ⟨(thickeningCapBoundaryLoop hf hBN hW hN θ : E),
    (hBN.symm.subset (thickeningCapBoundaryLoop_mem_wall hf hBN hW hN θ)).1⟩
  change (simplexPrismHomeomorph hf ((simplexPrismHomeomorph hf).symm y) : E) = (y : E)
  exact congrArg (fun x : B => (x : E))
    ((simplexPrismHomeomorph hf).apply_symm_apply y)

theorem capPrismCoordinates_time_eq_zero
    (hf : IsPLHomeomorphOn f (stdSimplex ℝ (Fin 3) ×ˢ Icc (-1 : ℝ) 1) B)
    (hBN : B ∩ N = W)
    (hW : W = f '' (stdSimplexBoundary 2 ×ˢ Icc (-1 : ℝ) 1))
    (hN : IsClosed N) (θ : loopCircle) :
    (capPrismCoordinates hf hBN hW hN θ).1 = 0 := by
  apply (mem_prismCap_iff (simplexPrismHomeomorph hf) _).mp
  rw [capPrismCoordinates_apply]
  exact attachedTwoCellBoundaryFreeLoop_mem_attached_cell
    (prismCapHomeomorph (simplexPrismHomeomorph hf)) hN
    (isClosed_prismCap (simplexPrismHomeomorph hf))
    (prismCap_boundary (simplexPrismHomeomorph hf)
      (simplexPrism_mem_core_iff hf hBN hW)) θ

theorem capPrismCoordinates_norm_eq_one
    (hf : IsPLHomeomorphOn f (stdSimplex ℝ (Fin 3) ×ˢ Icc (-1 : ℝ) 1) B)
    (hBN : B ∩ N = W)
    (hW : W = f '' (stdSimplexBoundary 2 ×ˢ Icc (-1 : ℝ) 1))
    (hN : IsClosed N) (θ : loopCircle) :
    ‖((capPrismCoordinates hf hBN hW hN θ).2 : EuclideanSpace ℝ (Fin 2))‖ = 1 := by
  apply (simplexPrism_mem_core_iff hf hBN hW _).mp
  rw [capPrismCoordinates_apply]
  exact (thickeningCapBoundaryLoop hf hBN hW hN θ).property

/-- Move the same circle coordinate to a selected height of the actual
attaching annulus, retaining its values in the original core N. -/
def sliceBoundaryLoop
    (hf : IsPLHomeomorphOn f (stdSimplex ℝ (Fin 3) ×ˢ Icc (-1 : ℝ) 1) B)
    (hBN : B ∩ N = W)
    (hW : W = f '' (stdSimplexBoundary 2 ×ˢ Icc (-1 : ℝ) 1))
    (hN : IsClosed N) (t : unitInterval) : freeLoop N :=
  ⟨fun θ => ⟨(simplexPrismHomeomorph hf
      (t, (capPrismCoordinates hf hBN hW hN θ).2) : E),
    (simplexPrism_mem_core_iff hf hBN hW _).mpr
      (capPrismCoordinates_norm_eq_one hf hBN hW hN θ)⟩,
    (continuous_subtype_val.comp ((simplexPrismHomeomorph hf).continuous.comp
      (continuous_const.prodMk
        (continuous_snd.comp (capPrismCoordinates hf hBN hW hN).continuous)))).subtype_mk _⟩

theorem sliceBoundaryLoop_zero
    (hf : IsPLHomeomorphOn f (stdSimplex ℝ (Fin 3) ×ˢ Icc (-1 : ℝ) 1) B)
    (hBN : B ∩ N = W)
    (hW : W = f '' (stdSimplexBoundary 2 ×ˢ Icc (-1 : ℝ) 1))
    (hN : IsClosed N) :
    sliceBoundaryLoop hf hBN hW hN 0 = thickeningCapBoundaryLoop hf hBN hW hN := by
  apply ContinuousMap.ext
  intro θ
  apply Subtype.ext
  change (simplexPrismHomeomorph hf
    (0, (capPrismCoordinates hf hBN hW hN θ).2) : E) = _
  rw [← capPrismCoordinates_apply hf hBN hW hN θ]
  exact congrArg (fun p : HandlePrism => (simplexPrismHomeomorph hf p : E))
    (Prod.ext (capPrismCoordinates_time_eq_zero hf hBN hW hN θ).symm rfl)

private def moveFromZero (s t : unitInterval) : unitInterval :=
  ⟨(s : ℝ) * (t : ℝ), mul_nonneg s.property.1 t.property.1,
    (mul_le_mul_of_nonneg_right s.property.2 t.property.1).trans (by simpa using t.property.2)⟩

/-- Explicit free homotopy inside N from the actual cap meridian to the same
circle at any selected prism height. -/
def capToSliceHomotopy
    (hf : IsPLHomeomorphOn f (stdSimplex ℝ (Fin 3) ×ˢ Icc (-1 : ℝ) 1) B)
    (hBN : B ∩ N = W)
    (hW : W = f '' (stdSimplexBoundary 2 ×ˢ Icc (-1 : ℝ) 1))
    (hN : IsClosed N) (t : unitInterval) :
    ContinuousMap.Homotopy (thickeningCapBoundaryLoop hf hBN hW hN)
      (sliceBoundaryLoop hf hBN hW hN t) where
  toFun z := sliceBoundaryLoop hf hBN hW hN (moveFromZero z.1 t) z.2
  continuous_toFun := by
    have hs : Continuous (fun z : unitInterval × loopCircle => moveFromZero z.1 t) :=
      ((continuous_subtype_val.comp continuous_fst).mul continuous_const).subtype_mk _
    have hd : Continuous (fun z : unitInterval × loopCircle =>
        (capPrismCoordinates hf hBN hW hN z.2).2) :=
      continuous_snd.comp ((capPrismCoordinates hf hBN hW hN).continuous.comp continuous_snd)
    exact (continuous_subtype_val.comp
      ((simplexPrismHomeomorph hf).continuous.comp (hs.prodMk hd))).subtype_mk _
  map_zero_left θ := by
    have hz : moveFromZero 0 t = 0 := by apply Subtype.ext; simp [moveFromZero]
    change sliceBoundaryLoop hf hBN hW hN (moveFromZero 0 t) θ = _
    rw [hz, sliceBoundaryLoop_zero]
  map_one_left θ := by
    have ho : moveFromZero 1 t = t := by apply Subtype.ext; simp [moveFromZero]
    change sliceBoundaryLoop hf hBN hW hN (moveFromZero 1 t) θ = _
    rw [ho]

/-- The unit-interval coordinate of height zero in the original [-1,1]
parameter.  Using the actual inverse identity avoids an arithmetic convention. -/
def centerTime : unitInterval :=
  (iccHomeoI (-1 : ℝ) 1 (by norm_num)) ⟨0, by norm_num⟩

/-- The disk-boundary parameter extracted from the same actual cap loop. -/
def capSimplexCoordinate
    (hf : IsPLHomeomorphOn f (stdSimplex ℝ (Fin 3) ×ˢ Icc (-1 : ℝ) 1) B)
    (hBN : B ∩ N = W)
    (hW : W = f '' (stdSimplexBoundary 2 ×ˢ Icc (-1 : ℝ) 1))
    (hN : IsClosed N) : C(loopCircle, stdSimplex ℝ (Fin 3)) :=
  ⟨fun θ => simplexClosedCellHomeomorph.symm
    (closedCellBallHomeomorph.symm (capPrismCoordinates hf hBN hW hN θ).2),
    simplexClosedCellHomeomorph.symm.continuous.comp
      (closedCellBallHomeomorph.symm.continuous.comp
        (continuous_snd.comp (capPrismCoordinates hf hBN hW hN).continuous))⟩

theorem capSimplexCoordinate_mem_boundary
    (hf : IsPLHomeomorphOn f (stdSimplex ℝ (Fin 3) ×ˢ Icc (-1 : ℝ) 1) B)
    (hBN : B ∩ N = W)
    (hW : W = f '' (stdSimplexBoundary 2 ×ˢ Icc (-1 : ℝ) 1))
    (hN : IsClosed N) (θ : loopCircle) :
    (capSimplexCoordinate hf hBN hW hN θ).val ∈ stdSimplexBoundary 2 := by
  let d : ClosedCell 2 :=
    closedCellBallHomeomorph.symm (capPrismCoordinates hf hBN hW hN θ).2
  let s := simplexClosedCellHomeomorph.symm d
  have h := stdSimplexClosedCellHomeomorph_norm_eq_one_iff s
  change ‖(simplexClosedCellHomeomorph s : EuclideanSpace ℝ (Fin 2))‖ = 1 ↔
    s ∈ DifferentialGeometry.Simplex.boundary (Fin 3) at h
  have hsd : simplexClosedCellHomeomorph s = d :=
    simplexClosedCellHomeomorph.apply_symm_apply d
  rw [hsd] at h
  exact ⟨s.property, h.mp (capPrismCoordinates_norm_eq_one hf hBN hW hN θ)⟩

/-- At the chosen central height, the loop is pointwise the original disk map
on the same extracted circle coordinate. -/
theorem sliceBoundaryLoop_center_apply
    (hf : IsPLHomeomorphOn f (stdSimplex ℝ (Fin 3) ×ˢ Icc (-1 : ℝ) 1) B)
    (hBN : B ∩ N = W)
    (hW : W = f '' (stdSimplexBoundary 2 ×ˢ Icc (-1 : ℝ) 1))
    (hN : IsClosed N) {r : (Fin 3 → ℝ) → E}
    (hcenter : ∀ x ∈ stdSimplex ℝ (Fin 3), f (x, 0) = r x)
    (θ : loopCircle) :
    (sliceBoundaryLoop hf hBN hW hN centerTime θ : E) =
      r (capSimplexCoordinate hf hBN hW hN θ).val := by
  have ht : (((iccHomeoI (-1 : ℝ) 1 (by norm_num)).symm centerTime :
      Icc (-1 : ℝ) 1) : ℝ) = 0 :=
    congrArg Subtype.val ((iccHomeoI (-1 : ℝ) 1 (by norm_num)).symm_apply_apply
      ⟨0, by norm_num⟩)
  change f ((capSimplexCoordinate hf hBN hW hN θ).val,
    (((iccHomeoI (-1 : ℝ) 1 (by norm_num)).symm centerTime : Icc (-1 : ℝ) 1) : ℝ)) = _
  rw [ht]
  exact hcenter _ (capSimplexCoordinate hf hBN hW hN θ).property

/-- The original central disk boundary, defined using r itself and the exact
circle parameter already used by the cap generator. -/
def centralDiskBoundaryLoop
    (hf : IsPLHomeomorphOn f (stdSimplex ℝ (Fin 3) ×ˢ Icc (-1 : ℝ) 1) B)
    (hBN : B ∩ N = W)
    (hW : W = f '' (stdSimplexBoundary 2 ×ˢ Icc (-1 : ℝ) 1))
    (hN : IsClosed N) {r : (Fin 3 → ℝ) → E}
    (hcenter : ∀ x ∈ stdSimplex ℝ (Fin 3), f (x, 0) = r x) : freeLoop N :=
  ⟨fun θ => ⟨r (capSimplexCoordinate hf hBN hW hN θ).val, by
      rw [← sliceBoundaryLoop_center_apply hf hBN hW hN hcenter θ]
      exact (sliceBoundaryLoop hf hBN hW hN centerTime θ).property⟩,
    (sliceBoundaryLoop hf hBN hW hN centerTime).continuous.congr
      (fun θ => Subtype.ext (sliceBoundaryLoop_center_apply hf hBN hW hN hcenter θ))⟩

theorem centralDiskBoundaryLoop_mem_original_boundary
    (hf : IsPLHomeomorphOn f (stdSimplex ℝ (Fin 3) ×ˢ Icc (-1 : ℝ) 1) B)
    (hBN : B ∩ N = W)
    (hW : W = f '' (stdSimplexBoundary 2 ×ˢ Icc (-1 : ℝ) 1))
    (hN : IsClosed N) {r : (Fin 3 → ℝ) → E}
    (hcenter : ∀ x ∈ stdSimplex ℝ (Fin 3), f (x, 0) = r x)
    (θ : loopCircle) :
    (centralDiskBoundaryLoop hf hBN hW hN hcenter θ : E) ∈ r '' stdSimplexBoundary 2 :=
  ⟨(capSimplexCoordinate hf hBN hW hN θ).val,
    capSimplexCoordinate_mem_boundary hf hBN hW hN θ, rfl⟩

/-- Explicit annular homotopy pays the cap-to-central-disk identification. -/
theorem capBoundaryLoop_homotopic_centralDiskBoundaryLoop
    (hf : IsPLHomeomorphOn f (stdSimplex ℝ (Fin 3) ×ˢ Icc (-1 : ℝ) 1) B)
    (hBN : B ∩ N = W)
    (hW : W = f '' (stdSimplexBoundary 2 ×ˢ Icc (-1 : ℝ) 1))
    (hN : IsClosed N) {r : (Fin 3 → ℝ) → E}
    (hcenter : ∀ x ∈ stdSimplex ℝ (Fin 3), f (x, 0) = r x) :
    (thickeningCapBoundaryLoop hf hBN hW hN).Homotopic
      (centralDiskBoundaryLoop hf hBN hW hN hcenter) := by
  have heq : sliceBoundaryLoop hf hBN hW hN centerTime =
      centralDiskBoundaryLoop hf hBN hW hN hcenter := by
    apply ContinuousMap.ext
    intro θ
    exact Subtype.ext (sliceBoundaryLoop_center_apply hf hBN hW hN hcenter θ)
  rw [← heq]
  exact ⟨capToSliceHomotopy hf hBN hW hN centerTime⟩

/-- The exact kernel of the original inclusion, now normally generated by the
original central disk boundary with its actual retained parameterization. -/
theorem ker_actual_thickening_inclusion_eq_normalClosure_central_disk
    [PathConnectedSpace N]
    (hf : IsPLHomeomorphOn f (stdSimplex ℝ (Fin 3) ×ˢ Icc (-1 : ℝ) 1) B)
    (hBN : B ∩ N = W)
    (hW : W = f '' (stdSimplexBoundary 2 ×ˢ Icc (-1 : ℝ) 1))
    (hN : IsClosed N) (hB : IsClosed B) {r : (Fin 3 → ℝ) → E}
    (hcenter : ∀ x ∈ stdSimplex ℝ (Fin 3), f (x, 0) = r x)
    (b : N) (q : Path b (centralDiskBoundaryLoop hf hBN hW hN hcenter 0)) :
    MonoidHom.ker (FundamentalGroup.map
      (⟨Set.inclusion (subset_union_left : N ⊆ N ∪ B), continuous_inclusion _⟩ :
        C(N, ↥(N ∪ B))) b) =
      Subgroup.normalClosure
        ({loopRepresentativeAlong q
          (⟨centralDiskBoundaryLoop hf hBN hW hN hcenter, rfl⟩ :
            basedCircleLoop (centralDiskBoundaryLoop hf hBN hW hN hcenter 0))} :
          Set (FundamentalGroup N b)) := by
  let p := PathConnectedSpace.somePath b (thickeningCapBoundaryLoop hf hBN hW hN 0)
  exact (ker_actual_thickening_inclusion_eq_normalClosure_meridian
    hf hBN hW hN hB b p).trans
      (normalClosure_loopRepresentativeAlong_eq_of_homotopic
        (capBoundaryLoop_homotopic_centralDiskBoundaryLoop hf hBN hW hN hcenter) b p q)

end RauzyN4.ExteriorHandleCentralMeridian
