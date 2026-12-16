import RauzyN4.OriginalRootCompleteHitGermCharts

/-! Restrict the exact affine full-carrier map to ACTUAL open neighborhoods
of the marked point. Both neighborhoods and the puncture are retained.
The target is a coface carrier, not a plane or a certified standard germ. -/
noncomputable section
open Set Filter Topology
namespace RauzyN4.PunctureGeometry.CompleteHitTower
open Coloured.Common.OriginalLC1
set_option autoImplicit false
set_option maxHeartbeats 12000000

def rootEnvelopeOpen (r : Fin 12) (n : ℕ) (x : rootContact r) :
    Set (rootGermEnvelope r n x) := Subtype.val ⁻¹' rootGermOpen r n x

theorem rootEnvelopeOpen_isOpen (r : Fin 12) (n : ℕ) (x : rootContact r) :
    IsOpen (rootEnvelopeOpen r n x) :=
  (rootGermOpen_isOpen r n x).preimage continuous_subtype_val

def rootOpenFromEnvelope (r : Fin 12) (n : ℕ) (x : rootContact r) :
    rootEnvelopeOpen r n x ≃ₜ rootGermOpen r n x where
  toFun z := ⟨z.val.val,z.property⟩
  invFun z := ⟨⟨z.val,rootGermOpen_subset r n x z.property⟩,z.property⟩
  left_inv z := rfl
  right_inv z := rfl
  continuous_toFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := (continuous_subtype_val.subtype_mk _).subtype_mk _

variable {r : Fin 12} {n : ℕ} {x : rootContact r}

def Position.modelOpen (P : Position r n x) : Set (K P.index) :=
  P.rowEnvelopeHomeomorph ⁻¹' rootEnvelopeOpen r n x

theorem Position.modelOpen_isOpen (P : Position r n x) : IsOpen P.modelOpen :=
  (rootEnvelopeOpen_isOpen r n x).preimage P.rowEnvelopeHomeomorph.continuous

theorem Position.normalizedPoint_in_modelOpen (P : Position r n x) :
    P.normalizedPoint ∈ P.modelOpen := by
  change P.rowEnvelopeHomeomorph P.normalizedPoint ∈ rootEnvelopeOpen r n x
  rw [P.normalizedPoint_maps]
  exact rootGermOpen_self r n x

def Position.germChart (P : Position r n x) :
    P.modelOpen ≃ₜ rootGermOpen r n x :=
  (P.rowEnvelopeHomeomorph.subtype (fun _ => Iff.rfl)).trans (rootOpenFromEnvelope r n x)

@[simp] theorem Position.germChart_value (P : Position r n x) (z : P.modelOpen) :
    (P.germChart z).val.val = affineValue n P.shift z.val.val := rfl

theorem Position.germChart_point (P : Position r n x) :
    P.germChart ⟨P.normalizedPoint,P.normalizedPoint_in_modelOpen⟩ =
      ⟨x,rootGermOpen_self r n x⟩ := by
  apply Subtype.ext
  exact congrArg (fun z : rootGermEnvelope r n x => z.val) P.normalizedPoint_maps

def Position.puncturedGermChart (P : Position r n x) :
    ({(⟨P.normalizedPoint,P.normalizedPoint_in_modelOpen⟩ : P.modelOpen)}ᶜ : Set P.modelOpen) ≃ₜ
    ({(⟨x,rootGermOpen_self r n x⟩ : rootGermOpen r n x)}ᶜ : Set (rootGermOpen r n x)) := by
  refine P.germChart.subtype (fun z => ?_)
  change z ≠ ⟨P.normalizedPoint,P.normalizedPoint_in_modelOpen⟩ ↔
    P.germChart z ≠ ⟨x,rootGermOpen_self r n x⟩
  constructor
  · intro hz he
    apply hz
    apply P.germChart.injective
    exact he.trans P.germChart_point.symm
  · intro hz he
    apply hz
    rw [he]
    exact P.germChart_point

/-- Every all-address original point at every integer scale has a pointed
open germ chart in one existing finite-table carrier. The point is NOT discarded. -/
theorem every_original_point_has_pointed_germ_chart (r : Fin 12) (n : ℕ) (x : rootContact r) :
    ∃ i : Fin 1220, ∃ q : K i, ∃ U : Set (rootContact r), ∃ V : Set (K i),
      ∃ hx : x ∈ U, ∃ hq : q ∈ V,
        IsOpen U ∧ IsOpen V ∧ ∃ e : V ≃ₜ U, e ⟨q,hq⟩ = ⟨x,hx⟩ := by
  let P := trace r x n
  exact ⟨P.index,P.normalizedPoint,rootGermOpen r n x,P.modelOpen,
    rootGermOpen_self r n x,P.normalizedPoint_in_modelOpen,
    rootGermOpen_isOpen r n x,P.modelOpen_isOpen,P.germChart,P.germChart_point⟩

/-- These are genuinely shrinking neighborhoods in the original root. -/
theorem rootGermOpen_distance_bound (r : Fin 12) (m : ℕ) (x : rootContact r)
    (y : rootContact r) (hy : y ∈ rootGermOpen r (16*m) x) :
    dist y x ≤ 36*(1/9:ℝ)^m :=
  RootCovers.envelope_diameter r m (exactHitLabel r (16*m) x)
    (rootGermOpen_subset r (16*m) x hy)
    (rootGermOpen_subset r (16*m) x (rootGermOpen_self r (16*m) x))

/-- Normalized pointed charts are available subordinate to EVERY actual
root neighborhood; this is not a single fixed open patch. -/
theorem rootGermOpen_neighborhood_basis (r : Fin 12) (x : rootContact r)
    (U : Set (rootContact r)) (hU : U ∈ 𝓝 x) :
    ∃ m : ℕ, rootGermOpen r (16*m) x ⊆ U := by
  obtain ⟨ε,hε,hball⟩ := Metric.mem_nhds_iff.mp hU
  have ht : Tendsto (fun m : ℕ => 36*(1/9:ℝ)^m) atTop (𝓝 0) := by
    have h := tendsto_pow_atTop_nhds_zero_of_abs_lt_one (by norm_num : |(1/9:ℝ)|<1)
    simpa using h.const_mul 36
  obtain ⟨m,hm⟩ := (ht.eventually (Iio_mem_nhds hε)).exists
  exact ⟨m,fun y hy => hball (lt_of_le_of_lt (rootGermOpen_distance_bound r m x y hy) hm)⟩

end RauzyN4.PunctureGeometry.CompleteHitTower
