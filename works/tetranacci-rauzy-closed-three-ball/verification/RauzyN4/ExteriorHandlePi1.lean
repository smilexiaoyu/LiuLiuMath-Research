import RauzyN4.PinnedLoopCompatible
import RauzyN4.CellAttachmentBasePi1
import DifferentialGeometry.Topology.Homotopy.BallPrism
import DifferentialGeometry.Topology.ClosedCover

/-! Candidate only, not yet compiled.

An actual embedded two-handle is reduced to one of its actual end caps while
fixing the whole original base N.  No fiber-constant attaching-map hypothesis
is introduced: points of the attaching annulus remain fixed individually.
The final group maps below are literal inclusions of actual ambient subsets.
-/

noncomputable section

open Set Topology
open scoped ContinuousMap
open DifferentialGeometry.Topology

namespace RauzyN4.ExteriorHandlePi1

set_option autoImplicit false
set_option Elab.async false

-- The compatible replay contains the checked declaration without its original
-- abbreviation metadata.  These instances expose its actual subtype locally;
-- imported reducibility attributes and kernel options remain unchanged.
local instance closedCellTopology (n : ℕ) : TopologicalSpace (ClosedCell n) := by
  unfold ClosedCell
  infer_instance

local instance closedCellCoe (n : ℕ) :
    CoeOut (ClosedCell n) (EuclideanSpace ℝ (Fin n)) := by
  unfold ClosedCell
  exact ⟨Subtype.val⟩

abbrev CoreBall := Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1
abbrev HandlePrism := unitInterval × CoreBall

/-- Only the subtype membership proof changes in this standard identification. -/
def closedCellBallHomeomorph : ClosedCell 2 ≃ₜ CoreBall :=
  Homeomorph.setCongr (by
    ext x
    simp only [Metric.mem_closedBall, dist_zero_right]
    rfl)

/-- Straight-line interpolation to the existing bottom-and-side retraction. -/
def prismDeform (s : unitInterval) (p : HandlePrism) : HandlePrism :=
  (⟨(1 - (s : ℝ)) * (p.1 : ℝ) + (s : ℝ) * ((ballPrismRetract p).1 : ℝ), by
      have h := (convex_Icc (0 : ℝ) 1) p.1.property (ballPrismRetract p).1.property
        (sub_nonneg.mpr s.property.2) s.property.1 (sub_add_cancel 1 (s : ℝ))
      simpa only [smul_eq_mul] using h⟩,
   ⟨(1 - (s : ℝ)) • (p.2 : EuclideanSpace ℝ (Fin 2)) +
       (s : ℝ) • ((ballPrismRetract p).2 : EuclideanSpace ℝ (Fin 2)),
     (convex_closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1)
       p.2.property (ballPrismRetract p).2.property
       (sub_nonneg.mpr s.property.2) s.property.1 (sub_add_cancel 1 (s : ℝ))⟩)

theorem continuous_prismDeform :
    Continuous (fun z : unitInterval × HandlePrism => prismDeform z.1 z.2) := by
  have hs : Continuous (fun z : unitInterval × HandlePrism => (z.1 : ℝ)) :=
    continuous_subtype_val.comp continuous_fst
  have hp₁ : Continuous (fun z : unitInterval × HandlePrism => (z.2.1 : ℝ)) :=
    continuous_subtype_val.comp (continuous_fst.comp continuous_snd)
  have hp₂ : Continuous (fun z : unitInterval × HandlePrism =>
      (z.2.2 : EuclideanSpace ℝ (Fin 2))) :=
    continuous_subtype_val.comp (continuous_snd.comp continuous_snd)
  have hr : Continuous (fun z : unitInterval × HandlePrism => ballPrismRetract z.2) :=
    continuous_ballPrismRetract.comp continuous_snd
  exact (Continuous.subtype_mk
    (((continuous_const.sub hs).mul hp₁).add
      (hs.mul (continuous_subtype_val.comp (continuous_fst.comp hr)))) _).prodMk
    (Continuous.subtype_mk
      (((continuous_const.sub hs).smul hp₂).add
        (hs.smul (continuous_subtype_val.comp (continuous_snd.comp hr)))) _)

@[simp] theorem prismDeform_zero (p : HandlePrism) : prismDeform 0 p = p := by
  apply Prod.ext <;> apply Subtype.ext <;> simp [prismDeform]

@[simp] theorem prismDeform_one (p : HandlePrism) :
    prismDeform 1 p = ballPrismRetract p := by
  apply Prod.ext <;> apply Subtype.ext <;> simp [prismDeform]

theorem prismDeform_of_fixed (s : unitInterval) (p : HandlePrism)
    (hp : ballPrismRetract p = p) : prismDeform s p = p := by
  apply Prod.ext
  · apply Subtype.ext
    change (1 - (s : ℝ)) * (p.1 : ℝ) + (s : ℝ) * ((ballPrismRetract p).1 : ℝ) = _
    rw [hp]
    ring
  · apply Subtype.ext
    change (1 - (s : ℝ)) • (p.2 : EuclideanSpace ℝ (Fin 2)) +
      (s : ℝ) • ((ballPrismRetract p).2 : EuclideanSpace ℝ (Fin 2)) = _
    rw [hp, ← add_smul, sub_add_cancel, one_smul]

theorem prismDeform_bottom (s : unitInterval) (d : CoreBall) :
    prismDeform s (0, d) = (0, d) :=
  prismDeform_of_fixed s (0, d) (ballPrismRetract_bottom d)

theorem prismDeform_side (s : unitInterval) (p : HandlePrism)
    (hp : ‖(p.2 : EuclideanSpace ℝ (Fin 2))‖ = 1) : prismDeform s p = p :=
  prismDeform_of_fixed s p
    (ballPrismRetract_side p.1 p.2 (mem_sphere_zero_iff_norm.mpr hp))

section ActualUnion

variable {Y : Type*} [TopologicalSpace Y] [T2Space Y] {N B : Set Y}

/-- The actual end cap of the embedded prism, as an ambient subset. -/
def prismCap (e : HandlePrism ≃ₜ B) : Set Y :=
  Set.range (fun d : CoreBall => (e (0, d) : Y))

theorem prismCap_subset (e : HandlePrism ≃ₜ B) : prismCap e ⊆ B := by
  rintro x ⟨d, rfl⟩
  exact (e (0, d)).property

theorem isClosed_prismCap (e : HandlePrism ≃ₜ B) : IsClosed (prismCap e) :=
  (isCompact_range (continuous_subtype_val.comp
    (e.continuous.comp (continuous_const.prodMk continuous_id)))).isClosed

theorem mem_prismCap_iff (e : HandlePrism ≃ₜ B) (p : HandlePrism) :
    (e p : Y) ∈ prismCap e ↔ p.1 = 0 := by
  constructor
  · rintro ⟨d, hd⟩
    have h := e.injective (Subtype.ext hd)
    exact (congrArg Prod.fst h).symm
  · intro hp
    refine ⟨p.2, ?_⟩
    have hp' : (0, p.2) = p := Prod.ext hp.symm rfl
    exact congrArg (fun q : HandlePrism => (e q : Y)) hp'

noncomputable def prismCapHomeomorph (e : HandlePrism ≃ₜ B) : ClosedCell 2 ≃ₜ prismCap e :=
  closedCellBallHomeomorph.trans
    ((continuous_subtype_val.comp
      (e.continuous.comp (continuous_const.prodMk continuous_id))).isClosedEmbedding
      (by
        intro d₁ d₂ hd
        exact congrArg Prod.snd (e.injective (Subtype.ext hd)))).isEmbedding.toHomeomorph

@[simp] theorem prismCapHomeomorph_apply (e : HandlePrism ≃ₜ B) (d : ClosedCell 2) :
    (prismCapHomeomorph e d : Y) = e (0, closedCellBallHomeomorph d) := rfl

theorem prismCap_boundary (e : HandlePrism ≃ₜ B)
    (hwall : ∀ p : HandlePrism, (e p : Y) ∈ N ↔
      ‖(p.2 : EuclideanSpace ℝ (Fin 2))‖ = 1) (d : ClosedCell 2) :
    (prismCapHomeomorph e d : Y) ∈ N ↔
      ‖(d : EuclideanSpace ℝ (Fin 2))‖ = 1 :=
  hwall (0, closedCellBallHomeomorph d)

/-- Actual strong deformation retract of N union B onto N union the end cap.
It fixes N and the cap pointwise throughout.  All sets remain in the original
ambient space, and the only geometric intersection input is the side trace. -/
noncomputable def actualUnionCapStrongDeformationRetract
    (e : HandlePrism ≃ₜ B) (hN : IsClosed N) (hB : IsClosed B)
    (hwall : ∀ p : HandlePrism, (e p : Y) ∈ N ↔
      ‖(p.2 : EuclideanSpace ℝ (Fin 2))‖ = 1) :
    Homotopy.StrongDeformationRetract
      ({x : ↥(N ∪ B) | (x : Y) ∈ N ∪ prismCap e} : Set ↥(N ∪ B)) := by
  let G : C(unitInterval × B, B) :=
    ⟨fun z => e (prismDeform z.1 (e.symm z.2)),
      e.continuous.comp (continuous_prismDeform.comp
        (continuous_fst.prodMk (e.symm.continuous.comp continuous_snd)))⟩
  have hG₀ (x : B) : G (0, x) = x := by
    change e (prismDeform 0 (e.symm x)) = x
    rw [prismDeform_zero, e.apply_symm_apply]
  have hGfix (s : unitInterval) (x : B) (hx : (x : Y) ∈ N ∪ prismCap e) :
      G (s, x) = x := by
    change e (prismDeform s (e.symm x)) = x
    rcases hx with hx | hx
    · have hside := (hwall (e.symm x)).mp (by simpa using hx)
      rw [prismDeform_side s (e.symm x) hside, e.apply_symm_apply]
    · have hbottom := (mem_prismCap_iff e (e.symm x)).mp (by simpa using hx)
      have hp : e.symm x = (0, (e.symm x).2) := Prod.ext hbottom rfl
      rw [hp, prismDeform_bottom]
      exact (congrArg e hp.symm).trans (e.apply_symm_apply x)
  have hG₁ (x : B) : (G (1, x) : Y) ∈ N ∪ prismCap e := by
    change (e (prismDeform 1 (e.symm x)) : Y) ∈ _
    rw [prismDeform_one]
    rcases ballPrismRetract_image (e.symm x) with hzero | hside
    · exact Or.inr ((mem_prismCap_iff e _).mpr hzero)
    · exact Or.inl ((hwall _).mpr (mem_sphere_zero_iff_norm.mp hside))
  let S : Bool → Set (unitInterval × ↥(N ∪ B))
    | false => {z | (z.2 : Y) ∈ N}
    | true => {z | (z.2 : Y) ∈ B}
  let φ : ∀ i : Bool, C(S i, ↥(N ∪ B)) := fun i => by
    cases i with
    | false => exact ⟨fun z => z.val.2, continuous_snd.comp continuous_subtype_val⟩
    | true =>
      exact ⟨fun z => ⟨(G (z.val.1, ⟨z.val.2, z.property⟩) : Y),
          Or.inr (G (z.val.1, ⟨z.val.2, z.property⟩)).property⟩,
        Continuous.subtype_mk (continuous_subtype_val.comp
          (G.continuous.comp ((continuous_fst.comp continuous_subtype_val).prodMk
            ((continuous_subtype_val.comp
              (continuous_snd.comp continuous_subtype_val)).subtype_mk _)))) _⟩
  have hφ : ∀ (i j : Bool) (z : unitInterval × ↥(N ∪ B))
      (hi : z ∈ S i) (hj : z ∈ S j), φ i ⟨z, hi⟩ = φ j ⟨z, hj⟩ := by
    intro i j z hi hj
    cases i <;> cases j
    · rfl
    · apply Subtype.ext
      exact (congrArg (fun z : B => (z : Y)) (hGfix z.1 ⟨z.2, hj⟩ (Or.inl hi))).symm
    · apply Subtype.ext
      exact congrArg (fun z : B => (z : Y)) (hGfix z.1 ⟨z.2, hi⟩ (Or.inl hj))
    · rfl
  have hcover : ⋃ i : Bool, S i = Set.univ := by
    apply Set.eq_univ_of_forall
    intro z
    rcases z.2.property with hz | hz
    · exact mem_iUnion.mpr ⟨false, hz⟩
    · exact mem_iUnion.mpr ⟨true, hz⟩
  have hclosed : ∀ i : Bool, IsClosed (S i) := by
    intro i
    cases i
    · exact hN.preimage (continuous_subtype_val.comp continuous_snd)
    · exact hB.preimage (continuous_subtype_val.comp continuous_snd)
  let F : C(unitInterval × ↥(N ∪ B), ↥(N ∪ B)) :=
    ContinuousMap.liftClosedCover S φ hφ hcover hclosed (locallyFinite_of_finite _)
  have hFN (s : unitInterval) (x : ↥(N ∪ B)) (hx : (x : Y) ∈ N) :
      F (s, x) = x := by
    exact ContinuousMap.liftClosedCover_coe (φ := φ) (hφ := hφ)
      (hcov := hcover) (hclosed := hclosed) (hfinite := locallyFinite_of_finite _)
      (i := false) ⟨(s, x), hx⟩
  have hFB (s : unitInterval) (x : ↥(N ∪ B)) (hx : (x : Y) ∈ B) :
      F (s, x) = ⟨(G (s, ⟨x, hx⟩) : Y), Or.inr (G (s, ⟨x, hx⟩)).property⟩ := by
    exact ContinuousMap.liftClosedCover_coe (φ := φ) (hφ := hφ)
      (hcov := hcover) (hclosed := hclosed) (hfinite := locallyFinite_of_finite _)
      (i := true) ⟨(s, x), hx⟩
  have hF₀ (x : ↥(N ∪ B)) : F (0, x) = x := by
    rcases x.property with hx | hx
    · exact hFN 0 x hx
    · rw [hFB 0 x hx, hG₀]
  have hF₁ (x : ↥(N ∪ B)) : ((F (1, x) : ↥(N ∪ B)) : Y) ∈ N ∪ prismCap e := by
    rcases x.property with hx | hx
    · rw [hFN 1 x hx]
      exact Or.inl hx
    · rw [hFB 1 x hx]
      exact hG₁ ⟨x, hx⟩
  have hFfix (s : unitInterval) (x : ↥(N ∪ B))
      (hx : (x : Y) ∈ N ∪ prismCap e) : F (s, x) = x := by
    rcases hx with hx | hx
    · exact hFN s x hx
    · rw [hFB s x (prismCap_subset e hx)]
      apply Subtype.ext
      exact congrArg (fun z : B => (z : Y)) (hGfix s ⟨x, prismCap_subset e hx⟩ (Or.inr hx))
  exact {
    retraction := ⟨fun x => ⟨F (1, x), hF₁ x⟩,
      (F.continuous.comp (continuous_const.prodMk continuous_id)).subtype_mk _⟩
    homotopy := {
      toHomotopy := {
        toContinuousMap := F
        map_zero_left := hF₀
        map_one_left := fun _ => rfl
      }
      prop' := fun s x hx => hFfix s x hx
    }
  }

/-- Removal of the nested subtype introduces no change in ambient points. -/
def unionCapSubtypeHomeomorph (e : HandlePrism ≃ₜ B) :
    {x : ↥(N ∪ B) // (x : Y) ∈ N ∪ prismCap e} ≃ₜ ↥(N ∪ prismCap e) where
  toFun x := ⟨x.val.val, x.property⟩
  invFun x := ⟨⟨x.val, (union_subset subset_union_left
    ((prismCap_subset e).trans subset_union_right)) x.property⟩, x.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := (continuous_subtype_val.subtype_mk _).subtype_mk _

/-- The literal inclusion of the actual cap union into the actual handle union
is a pi1 isomorphism at every point of the cap union. -/
theorem bijective_inclusion_unionCap_union
    (e : HandlePrism ≃ₜ B) (hN : IsClosed N) (hB : IsClosed B)
    (hwall : ∀ p : HandlePrism, (e p : Y) ∈ N ↔
      ‖(p.2 : EuclideanSpace ℝ (Fin 2))‖ = 1)
    (b : ↥(N ∪ prismCap e)) :
    Function.Bijective (FundamentalGroup.map
      (⟨Set.inclusion (union_subset subset_union_left
        ((prismCap_subset e).trans subset_union_right)), continuous_inclusion _⟩ :
        C(↥(N ∪ prismCap e), ↥(N ∪ B))) b) := by
  let r := actualUnionCapStrongDeformationRetract e hN hB hwall
  let er : ↥(N ∪ B) ≃ₕ ↥(N ∪ prismCap e) :=
    r.toHomotopyEquiv.trans (unionCapSubtypeHomeomorph (N := N) e).toHomotopyEquiv
  apply bijective_fundamentalGroup_map_of_homotopyEquiv_leftInverse er _ _ b
  intro x
  apply Subtype.ext
  change (r.retraction ⟨x.val, (union_subset subset_union_left
    ((prismCap_subset e).trans subset_union_right)) x.property⟩).val.val = x.val
  exact congrArg Subtype.val (r.retraction_eq x.property)


/-- Every element of the actual handle union comes from the original N group
at the same arbitrary original basepoint. -/
theorem surjective_actual_handle_inclusion [PathConnectedSpace N]
    (e : HandlePrism ≃ₜ B) (hN : IsClosed N) (hB : IsClosed B)
    (hwall : ∀ p : HandlePrism, (e p : Y) ∈ N ↔
      ‖(p.2 : EuclideanSpace ℝ (Fin 2))‖ = 1) (b : N) :
    Function.Surjective (FundamentalGroup.map
      (⟨Set.inclusion (subset_union_left : N ⊆ N ∪ B), continuous_inclusion _⟩ :
        C(N, ↥(N ∪ B))) b) := by
  let i : C(N, ↥(N ∪ prismCap e)) := ContinuousMap.inclusion subset_union_left
  let j : C(↥(N ∪ prismCap e), ↥(N ∪ B)) := ContinuousMap.inclusion
    (union_subset subset_union_left ((prismCap_subset e).trans subset_union_right))
  have hi : Function.Surjective (FundamentalGroup.map i b) :=
    ExteriorHandleCellAttachment.surjective_actual_inclusion
      (prismCapHomeomorph e) hN (isClosed_prismCap e) (prismCap_boundary e hwall) b
  have hj : Function.Bijective (FundamentalGroup.map j (i b)) :=
    bijective_inclusion_unionCap_union e hN hB hwall (i b)
  have hcomp : FundamentalGroup.map
      (⟨Set.inclusion (subset_union_left : N ⊆ N ∪ B), continuous_inclusion _⟩ :
        C(N, ↥(N ∪ B))) b =
      (FundamentalGroup.map j (i b)).comp (FundamentalGroup.map i b) := by
    ext g
    induction g using Path.Homotopic.Quotient.ind with
    | mk p => rfl
  rw [hcomp]
  exact hj.2.comp hi

/-- Exact normal-closure kernel for the actual thickened handle union.
The meridian is the actual end-cap boundary loop in N, conjugated along q
from the SAME original basepoint b.  No abstract attached-space map remains. -/
theorem ker_actual_handle_inclusion_eq_normalClosure_cap_meridian [PathConnectedSpace N]
    (e : HandlePrism ≃ₜ B) (hN : IsClosed N) (hB : IsClosed B)
    (hwall : ∀ p : HandlePrism, (e p : Y) ∈ N ↔
      ‖(p.2 : EuclideanSpace ℝ (Fin 2))‖ = 1)
    (b : N)
    (q : Path b (attachedTwoCellBoundaryFreeLoop (prismCapHomeomorph e)
      hN (isClosed_prismCap e) (prismCap_boundary e hwall) 0)) :
    MonoidHom.ker (FundamentalGroup.map
      (⟨Set.inclusion (subset_union_left : N ⊆ N ∪ B), continuous_inclusion _⟩ :
        C(N, ↥(N ∪ B))) b) =
      Subgroup.normalClosure
        ({loopRepresentativeAlong q
          (⟨attachedTwoCellBoundaryFreeLoop (prismCapHomeomorph e)
            hN (isClosed_prismCap e) (prismCap_boundary e hwall), rfl⟩ :
            basedCircleLoop (attachedTwoCellBoundaryFreeLoop (prismCapHomeomorph e)
              hN (isClosed_prismCap e) (prismCap_boundary e hwall) 0))} :
          Set (FundamentalGroup N b)) := by
  let i : C(N, ↥(N ∪ prismCap e)) := ContinuousMap.inclusion subset_union_left
  let j : C(↥(N ∪ prismCap e), ↥(N ∪ B)) := ContinuousMap.inclusion
    (union_subset subset_union_left ((prismCap_subset e).trans subset_union_right))
  have hj : Function.Bijective (FundamentalGroup.map j (i b)) :=
    bijective_inclusion_unionCap_union e hN hB hwall (i b)
  have hcomp : FundamentalGroup.map
      (⟨Set.inclusion (subset_union_left : N ⊆ N ∪ B), continuous_inclusion _⟩ :
        C(N, ↥(N ∪ B))) b =
      (FundamentalGroup.map j (i b)).comp (FundamentalGroup.map i b) := by
    ext g
    induction g using Path.Homotopic.Quotient.ind with
    | mk p => rfl
  have hker : MonoidHom.ker (FundamentalGroup.map
      (⟨Set.inclusion (subset_union_left : N ⊆ N ∪ B), continuous_inclusion _⟩ :
        C(N, ↥(N ∪ B))) b) = MonoidHom.ker (FundamentalGroup.map i b) := by
    rw [hcomp]
    ext g
    change (FundamentalGroup.map j (i b)) ((FundamentalGroup.map i b) g) = 1 ↔
      (FundamentalGroup.map i b) g = 1
    constructor
    · intro hg
      exact hj.1 (hg.trans (map_one (FundamentalGroup.map j (i b))).symm)
    · intro hg
      rw [hg, map_one]
  rw [hker]
  exact ExteriorHandleCellAttachment.ker_actual_inclusion_eq_normalClosure_boundary_meridian
    (prismCapHomeomorph e) hN (isClosed_prismCap e) (prismCap_boundary e hwall) b q

/-- The identified meridian really lies in the attaching locus N intersect B. -/
theorem actual_cap_meridian_mem_attaching_locus
    (e : HandlePrism ≃ₜ B) (hN : IsClosed N)
    (hwall : ∀ p : HandlePrism, (e p : Y) ∈ N ↔
      ‖(p.2 : EuclideanSpace ℝ (Fin 2))‖ = 1) (θ : loopCircle) :
    ((attachedTwoCellBoundaryFreeLoop (prismCapHomeomorph e)
      hN (isClosed_prismCap e) (prismCap_boundary e hwall) θ : N) : Y) ∈ N ∩ B := by
  refine ⟨(attachedTwoCellBoundaryFreeLoop (prismCapHomeomorph e)
    hN (isClosed_prismCap e) (prismCap_boundary e hwall) θ).property, ?_⟩
  exact prismCap_subset e (attachedTwoCellBoundaryFreeLoop_mem_attached_cell
    (prismCapHomeomorph e) hN (isClosed_prismCap e) (prismCap_boundary e hwall) θ)

/-- The original inclusion into U factors through the ACTUAL handle union,
with the original basepoint b; no chosen group section is used. -/
theorem actual_handle_inclusion_comp {U : Set Y}
    (hNU : N ⊆ U) (hBU : B ⊆ U) (b : N) :
    (FundamentalGroup.map
      (⟨Set.inclusion (union_subset hNU hBU), continuous_inclusion _⟩ :
        C(↥(N ∪ B), U)) ⟨b, Or.inl b.property⟩).comp
      (FundamentalGroup.map
        (⟨Set.inclusion (subset_union_left : N ⊆ N ∪ B), continuous_inclusion _⟩ :
          C(N, ↥(N ∪ B))) b) =
      FundamentalGroup.map
        (⟨Set.inclusion hNU, continuous_inclusion _⟩ : C(N, U)) b :=
  ExteriorHandleCellAttachment.actual_inclusion_comp hNU hBU b

end ActualUnion


section PLThickening

open DifferentialGeometry.Topology.PiecewiseLinear

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E]
    {N B W : Set E} {f : (Fin 3 → ℝ) × ℝ → E}

/-- Give the fixed upstream homeomorphism its exact local topology instances. -/
def simplexClosedCellHomeomorph :
    ↥(stdSimplex ℝ (Fin 3)) ≃ₜ ClosedCell 2 :=
  DifferentialGeometry.Cell.stdSimplexClosedCellHomeomorph 2

/-- Standardization of exactly the product parameterization supplied by the
accepted exterior thickening.  The endpoint at t=0 is its actual lower cap. -/
def simplexPrismHomeomorph
    (hf : IsPLHomeomorphOn f (stdSimplex ℝ (Fin 3) ×ˢ Icc (-1 : ℝ) 1) B) :
    HandlePrism ≃ₜ B :=
  ((Homeomorph.prodComm _ _).trans
    ((closedCellBallHomeomorph.symm.trans
      simplexClosedCellHomeomorph.symm).prodCongr
      (iccHomeoI (-1 : ℝ) 1 (by norm_num)).symm)).trans
    ((Homeomorph.Set.prod (stdSimplex ℝ (Fin 3)) (Icc (-1 : ℝ) 1)).symm.trans
      hf.homeomorph)


/-- The chosen standard bottom is precisely the supplied parameterization's
lower endpoint, not an unrelated disk in the thickening. -/
theorem simplexPrismHomeomorph_zero_apply
    (hf : IsPLHomeomorphOn f (stdSimplex ℝ (Fin 3) ×ˢ Icc (-1 : ℝ) 1) B)
    (d : CoreBall) :
    (simplexPrismHomeomorph hf (0, d) : E) =
      f ((simplexClosedCellHomeomorph.symm
        (closedCellBallHomeomorph.symm d) : Fin 3 → ℝ), -1) := by
  change f (_, ((iccHomeoI (-1 : ℝ) 1 (by norm_num)).symm 0 : ℝ)) = _
  rw [iccHomeoI_symm_apply_coe]
  norm_num
  rfl

/-- Exact identification with the ACTUAL lower cap from f. -/
theorem prismCap_simplexPrismHomeomorph_eq_lowerCap
    (hf : IsPLHomeomorphOn f (stdSimplex ℝ (Fin 3) ×ˢ Icc (-1 : ℝ) 1) B) :
    prismCap (simplexPrismHomeomorph hf) =
      f '' (stdSimplex ℝ (Fin 3) ×ˢ ({(-1 : ℝ)} : Set ℝ)) := by
  apply Set.ext
  intro x
  constructor
  · rintro ⟨d, rfl⟩
    let s := simplexClosedCellHomeomorph.symm
      (closedCellBallHomeomorph.symm d)
    exact ⟨(s.val, -1), ⟨s.property, rfl⟩,
      (simplexPrismHomeomorph_zero_apply hf d).symm⟩
  · rintro ⟨⟨s, t⟩, ⟨hs, ht⟩, rfl⟩
    have ht' : t = -1 := ht
    subst t
    let d := simplexClosedCellHomeomorph ⟨s, hs⟩
    refine ⟨closedCellBallHomeomorph d, ?_⟩
    change (simplexPrismHomeomorph hf (0, closedCellBallHomeomorph d) : E) = f (s, -1)
    rw [simplexPrismHomeomorph_zero_apply]
    have hsd : simplexClosedCellHomeomorph.symm
        (closedCellBallHomeomorph.symm (closedCellBallHomeomorph d)) = ⟨s, hs⟩ := by
      rw [closedCellBallHomeomorph.symm_apply_apply]
      exact simplexClosedCellHomeomorph.symm_apply_apply _
    exact congrArg (fun z : stdSimplex ℝ (Fin 3) => f (z.val, -1)) hsd

/-- The full-core intersection and the product wall formula pay the exact
side trace required by the actual relative deformation. -/
theorem simplexPrism_mem_core_iff
    (hf : IsPLHomeomorphOn f (stdSimplex ℝ (Fin 3) ×ˢ Icc (-1 : ℝ) 1) B)
    (hBN : B ∩ N = W)
    (hW : W = f '' (stdSimplexBoundary 2 ×ˢ Icc (-1 : ℝ) 1))
    (p : HandlePrism) :
    (simplexPrismHomeomorph hf p : E) ∈ N ↔
      ‖(p.2 : EuclideanSpace ℝ (Fin 2))‖ = 1 := by
  let d : ClosedCell 2 := closedCellBallHomeomorph.symm p.2
  let s := simplexClosedCellHomeomorph.symm d
  let t := (iccHomeoI (-1 : ℝ) 1 (by norm_num)).symm p.1
  have heval : (simplexPrismHomeomorph hf p : E) = f (s.val, t.val) := rfl
  have hsboundary : s.val ∈ stdSimplexBoundary 2 ↔
      ‖(p.2 : EuclideanSpace ℝ (Fin 2))‖ = 1 := by
    have h := stdSimplexClosedCellHomeomorph_norm_eq_one_iff s
    change ‖(simplexClosedCellHomeomorph s : EuclideanSpace ℝ (Fin 2))‖ = 1 ↔
      s ∈ DifferentialGeometry.Simplex.boundary (Fin 3) at h
    have hsd : simplexClosedCellHomeomorph s = d :=
      simplexClosedCellHomeomorph.apply_symm_apply d
    rw [hsd] at h
    exact ⟨fun hx => h.mpr hx.2, fun hx => ⟨s.property, h.mp hx⟩⟩
  rw [heval]
  constructor
  · intro hx
    have hxW : f (s.val, t.val) ∈ W :=
      hBN.subset ⟨hf.bijOn.mapsTo ⟨s.property, t.property⟩, hx⟩
    rw [hW] at hxW
    obtain ⟨z, hz, hzf⟩ := hxW
    have heq : z = (s.val, t.val) :=
      hf.bijOn.injOn ⟨hz.1.1, hz.2⟩ ⟨s.property, t.property⟩ hzf
    apply hsboundary.mp
    simpa only [heq] using hz.1
  · intro hx
    have hxW : f (s.val, t.val) ∈ W := by
      rw [hW]
      exact ⟨(s.val, t.val), ⟨hsboundary.mpr hx, t.property⟩, rfl⟩
    exact (hBN.symm.subset hxW).2

/-- The actual end-cap meridian selected by the upstream geometric generator,
viewed as a free loop in the original N. -/
noncomputable def thickeningCapBoundaryLoop
    (hf : IsPLHomeomorphOn f (stdSimplex ℝ (Fin 3) ×ˢ Icc (-1 : ℝ) 1) B)
    (hBN : B ∩ N = W)
    (hW : W = f '' (stdSimplexBoundary 2 ×ˢ Icc (-1 : ℝ) 1))
    (hN : IsClosed N) : freeLoop N :=
  attachedTwoCellBoundaryFreeLoop (prismCapHomeomorph (simplexPrismHomeomorph hf))
    hN (isClosed_prismCap (simplexPrismHomeomorph hf))
      (prismCap_boundary (simplexPrismHomeomorph hf) (simplexPrism_mem_core_iff hf hBN hW))

/-- Direct consumer of the accepted actual thickening data. -/
theorem surjective_actual_thickening_inclusion [PathConnectedSpace N]
    (hf : IsPLHomeomorphOn f (stdSimplex ℝ (Fin 3) ×ˢ Icc (-1 : ℝ) 1) B)
    (hBN : B ∩ N = W)
    (hW : W = f '' (stdSimplexBoundary 2 ×ˢ Icc (-1 : ℝ) 1))
    (hN : IsClosed N) (hB : IsClosed B) (b : N) :
    Function.Surjective (FundamentalGroup.map
      (⟨Set.inclusion (subset_union_left : N ⊆ N ∪ B), continuous_inclusion _⟩ :
        C(N, ↥(N ∪ B))) b) :=
  surjective_actual_handle_inclusion (simplexPrismHomeomorph hf) hN hB
    (simplexPrism_mem_core_iff hf hBN hW) b

/-- Exact kernel of the original inclusion into the actual thickened union.
The same original basepoint b is retained, and q remains any chosen path in N. -/
theorem ker_actual_thickening_inclusion_eq_normalClosure_meridian [PathConnectedSpace N]
    (hf : IsPLHomeomorphOn f (stdSimplex ℝ (Fin 3) ×ˢ Icc (-1 : ℝ) 1) B)
    (hBN : B ∩ N = W)
    (hW : W = f '' (stdSimplexBoundary 2 ×ˢ Icc (-1 : ℝ) 1))
    (hN : IsClosed N) (hB : IsClosed B)
    (b : N) (q : Path b (thickeningCapBoundaryLoop hf hBN hW hN 0)) :
    MonoidHom.ker (FundamentalGroup.map
      (⟨Set.inclusion (subset_union_left : N ⊆ N ∪ B), continuous_inclusion _⟩ :
        C(N, ↥(N ∪ B))) b) =
      Subgroup.normalClosure
        ({loopRepresentativeAlong q
          (⟨thickeningCapBoundaryLoop hf hBN hW hN, rfl⟩ :
            basedCircleLoop (thickeningCapBoundaryLoop hf hBN hW hN 0))} :
          Set (FundamentalGroup N b)) :=
  ker_actual_handle_inclusion_eq_normalClosure_cap_meridian
    (simplexPrismHomeomorph hf) hN hB (simplexPrism_mem_core_iff hf hBN hW) b q

/-- The killed relation is carried by the actual attaching annulus W. -/
theorem thickeningCapBoundaryLoop_mem_wall
    (hf : IsPLHomeomorphOn f (stdSimplex ℝ (Fin 3) ×ˢ Icc (-1 : ℝ) 1) B)
    (hBN : B ∩ N = W)
    (hW : W = f '' (stdSimplexBoundary 2 ×ˢ Icc (-1 : ℝ) 1))
    (hN : IsClosed N) (θ : loopCircle) :
    (thickeningCapBoundaryLoop hf hBN hW hN θ : E) ∈ W := by
  have h := actual_cap_meridian_mem_attaching_locus
    (simplexPrismHomeomorph hf) hN (simplexPrism_mem_core_iff hf hBN hW) θ
  exact hBN.subset ⟨h.2, h.1⟩


/-- Original-subset certificate with the end cap written literally in f's
coordinates.  One actual cap loop works at every original basepoint; the
chosen connector is arbitrary.  The last equality retains the original map
to U.  No statement here identifies this loop with a separately supplied
central-disk parameterization. -/
theorem actual_thickening_pi1_certificate [PathConnectedSpace N]
    {U : Set E}
    (hf : IsPLHomeomorphOn f (stdSimplex ℝ (Fin 3) ×ˢ Icc (-1 : ℝ) 1) B)
    (hBN : B ∩ N = W)
    (hW : W = f '' (stdSimplexBoundary 2 ×ˢ Icc (-1 : ℝ) 1))
    (hN : IsClosed N) (hB : IsClosed B) (hNU : N ⊆ U) (hBU : B ⊆ U) :
    ∃ (e₀ : ClosedCell 2 ≃ₜ
        ↥(f '' (stdSimplex ℝ (Fin 3) ×ˢ ({(-1 : ℝ)} : Set ℝ))))
      (L : freeLoop N),
      (∀ d : ClosedCell 2, (e₀ d : E) ∈ N ↔
        ‖(d : EuclideanSpace ℝ (Fin 2))‖ = 1) ∧
      (∀ θ : loopCircle, (L θ : E) ∈
        (f '' (stdSimplex ℝ (Fin 3) ×ˢ ({(-1 : ℝ)} : Set ℝ))) ∩ W) ∧
      ∀ b : N,
        Function.Surjective (FundamentalGroup.map
          (⟨Set.inclusion (subset_union_left : N ⊆ N ∪ B), continuous_inclusion _⟩ :
            C(N, ↥(N ∪ B))) b) ∧
        (∀ q : Path b (L 0),
          MonoidHom.ker (FundamentalGroup.map
            (⟨Set.inclusion (subset_union_left : N ⊆ N ∪ B), continuous_inclusion _⟩ :
              C(N, ↥(N ∪ B))) b) =
            Subgroup.normalClosure
              ({loopRepresentativeAlong q (⟨L, rfl⟩ : basedCircleLoop (L 0))} :
                Set (FundamentalGroup N b))) ∧
        (FundamentalGroup.map
          (⟨Set.inclusion (union_subset hNU hBU), continuous_inclusion _⟩ :
            C(↥(N ∪ B), U)) ⟨b, Or.inl b.property⟩).comp
          (FundamentalGroup.map
            (⟨Set.inclusion (subset_union_left : N ⊆ N ∪ B), continuous_inclusion _⟩ :
              C(N, ↥(N ∪ B))) b) =
          FundamentalGroup.map
            (⟨Set.inclusion hNU, continuous_inclusion _⟩ : C(N, U)) b := by
  let e := simplexPrismHomeomorph hf
  have hw : ∀ p : HandlePrism, (e p : E) ∈ N ↔
      ‖(p.2 : EuclideanSpace ℝ (Fin 2))‖ = 1 := simplexPrism_mem_core_iff hf hBN hW
  let L : freeLoop N := attachedTwoCellBoundaryFreeLoop
    (prismCapHomeomorph e) hN (isClosed_prismCap e) (prismCap_boundary e hw)
  have hnorm : ∃ (e₀ : ClosedCell 2 ≃ₜ prismCap e) (L : freeLoop N),
      (∀ d : ClosedCell 2, (e₀ d : E) ∈ N ↔
        ‖(d : EuclideanSpace ℝ (Fin 2))‖ = 1) ∧
      (∀ θ : loopCircle, (L θ : E) ∈ prismCap e ∩ W) ∧
      ∀ b : N,
        Function.Surjective (FundamentalGroup.map
          (⟨Set.inclusion (subset_union_left : N ⊆ N ∪ B), continuous_inclusion _⟩ :
            C(N, ↥(N ∪ B))) b) ∧
        (∀ q : Path b (L 0),
          MonoidHom.ker (FundamentalGroup.map
            (⟨Set.inclusion (subset_union_left : N ⊆ N ∪ B), continuous_inclusion _⟩ :
              C(N, ↥(N ∪ B))) b) =
            Subgroup.normalClosure
              ({loopRepresentativeAlong q (⟨L, rfl⟩ : basedCircleLoop (L 0))} :
                Set (FundamentalGroup N b))) ∧
        (FundamentalGroup.map
          (⟨Set.inclusion (union_subset hNU hBU), continuous_inclusion _⟩ :
            C(↥(N ∪ B), U)) ⟨b, Or.inl b.property⟩).comp
          (FundamentalGroup.map
            (⟨Set.inclusion (subset_union_left : N ⊆ N ∪ B), continuous_inclusion _⟩ :
              C(N, ↥(N ∪ B))) b) =
          FundamentalGroup.map
            (⟨Set.inclusion hNU, continuous_inclusion _⟩ : C(N, U)) b := by
    refine ⟨prismCapHomeomorph e, L, prismCap_boundary e hw, ?_, ?_⟩
    · intro θ
      have hcap := attachedTwoCellBoundaryFreeLoop_mem_attached_cell
        (prismCapHomeomorph e) hN (isClosed_prismCap e) (prismCap_boundary e hw) θ
      exact ⟨hcap, hBN.subset ⟨prismCap_subset e hcap, (L θ).property⟩⟩
    · intro b
      exact ⟨surjective_actual_handle_inclusion e hN hB hw b,
        fun q => ker_actual_handle_inclusion_eq_normalClosure_cap_meridian e hN hB hw b q,
        actual_handle_inclusion_comp hNU hBU b⟩
  obtain ⟨e₀, L₀, hboundary₀, hL₀, hgroups⟩ := hnorm
  have hcap : prismCap e =
      f '' (stdSimplex ℝ (Fin 3) ×ˢ ({(-1 : ℝ)} : Set ℝ)) :=
    prismCap_simplexPrismHomeomorph_eq_lowerCap hf
  refine ⟨e₀.trans (Homeomorph.setCongr hcap), L₀, ?_, ?_, hgroups⟩
  · intro d
    exact hboundary₀ d
  · intro θ
    exact ⟨hcap.subset (hL₀ θ).1, (hL₀ θ).2⟩


/-- Connectedness is retained by the actual union: the actual product wall is
nonempty and supplies a point common to N and B. -/
theorem isConnected_actual_thickening_union
    (hNc : IsConnected N) (hB : IsPLBall 3 B)
    (hBN : B ∩ N = W)
    (hW : W = f '' (stdSimplexBoundary 2 ×ˢ Icc (-1 : ℝ) 1)) :
    IsConnected (N ∪ B) := by
  obtain ⟨s, hs⟩ := stdSimplexBoundary_two_nonempty
  have hz : f (s, 0) ∈ W := by
    rw [hW]
    exact ⟨(s, 0), ⟨hs, by constructor <;> norm_num⟩, rfl⟩
  have hboth := hBN.symm.subset hz
  exact IsConnected.union ⟨f (s, 0), hboth.2, hboth.1⟩ hNc hB.isConnected

end PLThickening

end RauzyN4.ExteriorHandlePi1
