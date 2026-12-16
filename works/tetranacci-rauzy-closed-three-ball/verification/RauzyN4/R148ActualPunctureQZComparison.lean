import RauzyN4.R148NeighborhoodHomotopy
import RauzyN4.R148ActualPunctureNeighborhoods
import RauzyN4.R148QZHomotopy
import RauzyN4.R148QZReducedH0

/-! Actual neighborhood retraction and homotopy identities for the open
boundary-puncture stages.  The shrinking neighborhood is open in the
stable plane.  No compactness or uniform-radius assumption on the stage
is used, and no full Cech or Alexander comparison is asserted.
-/

noncomputable section
open Set CategoryTheory

namespace RauzyN4.R148ActualPunctureQZComparison

open BoundaryPunctureExhaustion R148ActualPunctureNeighborhoods
open R148NeighborhoodHomotopy R148InjectiveHomologyDual R148QZHomotopy

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

/-- Only supply the linear structure on the existing plane carrier. -/
private def planeSubmodule : Submodule ℝ R4 where
  carrier := stablePlane
  zero_mem' := by simp [stablePlane, total]
  add_mem' := by
    intro x y hx hy
    change total x = 0 at hx
    change total y = 0 at hy
    change total (x + y) = 0
    rw [total_add, hx, hy, add_zero]
  smul_mem' := by
    intro a x hx
    change total x = 0 at hx
    change total (a • x) = 0
    rw [total_smul, hx, mul_zero]

private def originalPlaneMetric : MetricSpace stablePlane := inferInstance
private def originalPlaneTopology : TopologicalSpace stablePlane := inferInstance

local instance planeNormedAddCommGroup : NormedAddCommGroup stablePlane :=
  inferInstanceAs (NormedAddCommGroup planeSubmodule)

local instance planeNormedSpace : NormedSpace ℝ stablePlane :=
  inferInstanceAs (NormedSpace ℝ planeSubmodule)

/-- The local linear structure retains the original subtype metric. -/
private theorem planeMetric_unchanged :
    planeNormedAddCommGroup.toMetricSpace = originalPlaneMetric := rfl

/-- In particular no different topology is used by the continuous maps. -/
private theorem planeTopology_unchanged :
    (inferInstance : TopologicalSpace stablePlane) = originalPlaneTopology := rfl

/-- The distance in this construction is still the original R4 distance. -/
theorem stablePlane_dist_coe (x y : stablePlane) :
    dist x y = dist (x : R4) (y : R4) := rfl

/-- All actual maps and their geometric identifications, before passing to
cohomology.  `W` is an ambient open set, not merely an abstract copy of one. -/
structure ComparisonData (p : BoundarySpace) (n : ℕ) (U : Set stablePlane) where
  N : Set stablePlane
  N_isOpen : IsOpen N
  j : C(On p n, N)
  r : C(N, On p n)
  j_val : ∀ a, (j a).val = onAmbientInclusion p n a
  retract : r.comp j = ContinuousMap.id (On p n)
  W : Set stablePlane
  W_isOpen : IsOpen W
  W_subset_N : W ⊆ N
  W_subset_U : W ⊆ U
  contains : Set.range (onAmbientInclusion p n) ⊆ W
  i : C(On p n, U)
  i_val : ∀ a, (i a).val = onAmbientInclusion p n a
  k : C(W, U)
  k_val : ∀ w, (k w).val = w.val
  rW : C(W, On p n)
  rW_apply : ∀ w, rW w = r ⟨w.val, W_subset_N w.property⟩
  jW : C(On p n, W)
  jW_val : ∀ a, (jW a).val = onAmbientInclusion p n a
  rW_comp_jW : rW.comp jW = ContinuousMap.id (On p n)
  homotopy : k.Homotopy (i.comp rW)

/-- Apply the existing open-track construction to a supplied actual
neighborhood retraction.  This also records the original retraction. -/
def comparisonOfRetraction (p : BoundarySpace) (n : ℕ)
    (U : Set stablePlane) (hU : IsOpen U)
    (hAU : Set.range (onAmbientInclusion p n) ⊆ U)
    (N : Set stablePlane) (hN : IsOpen N)
    (j : C(On p n, N)) (r : C(N, On p n))
    (hj : ∀ a, (j a).val = onAmbientInclusion p n a)
    (hr : r.comp j = ContinuousMap.id (On p n)) : ComparisonData p n U := by
  let f : C(N, stablePlane) := ⟨Subtype.val, continuous_subtype_val⟩
  let g : C(N, stablePlane) := (onAmbientInclusion p n).comp r
  let H : f.Homotopy g := linearHomotopy f g
  let V : Set N := trackNeighborhood H.toContinuousMap U
  have hV : IsOpen V := trackNeighborhood_isOpen H.toContinuousMap U hU
  have hrj (a : On p n) : r (j a) = a :=
    congrArg (fun z : C(On p n, On p n) => z a) hr
  have hjV : Set.range j ⊆ V := by
    apply linear_trackNeighborhood_contains f g (Set.range j)
    · rintro y ⟨a, rfl⟩
      change (j a).val = onAmbientInclusion p n (r (j a))
      rw [hj a, hrj a]
    · rintro y ⟨a, rfl⟩
      change (j a).val ∈ U
      rw [hj a]
      exact hAU ⟨a, rfl⟩
  let W : Set stablePlane := Subtype.val '' V
  have hW : IsOpen W := hN.isOpenEmbedding_subtypeVal.isOpenMap V hV
  have hWN : W ⊆ N := by
    rintro y ⟨z, hz, rfl⟩
    exact z.property
  have hWV (w : W) : (⟨w.val, hWN w.property⟩ : N) ∈ V := by
    obtain ⟨z, hz, hzw⟩ := w.property
    have heq : (⟨w.val, hWN w.property⟩ : N) = z := Subtype.ext hzw.symm
    rw [heq]
    exact hz
  have hWU : W ⊆ U := by
    rintro y ⟨z, hz, rfl⟩
    exact ((startMap H U) ⟨z, hz⟩).property
  have hAW : Set.range (onAmbientInclusion p n) ⊆ W := by
    rintro y ⟨a, rfl⟩
    exact ⟨j a, hjV ⟨a, rfl⟩, hj a⟩
  let ν : C(W, N) :=
    ⟨fun w => ⟨w.val, hWN w.property⟩, continuous_subtype_val.subtype_mk _⟩
  let τ : C(W, V) :=
    ⟨fun w => ⟨ν w, hWV w⟩, ν.continuous.subtype_mk _⟩
  let i : C(On p n, U) :=
    ⟨fun a => ⟨onAmbientInclusion p n a, hAU ⟨a, rfl⟩⟩,
      (onAmbientInclusion p n).continuous.subtype_mk _⟩
  let k : C(W, U) := (startMap H U).comp τ
  let rW : C(W, On p n) := r.comp ν
  let jW : C(On p n, W) :=
    ⟨fun a => ⟨onAmbientInclusion p n a, hAW ⟨a, rfl⟩⟩,
      (onAmbientInclusion p n).continuous.subtype_mk _⟩
  have hrWjW : rW.comp jW = ContinuousMap.id (On p n) := by
    apply ContinuousMap.ext
    intro a
    change r (ν (jW a)) = a
    have hjν : ν (jW a) = j a := by
      apply Subtype.ext
      exact (hj a).symm
    rw [hjν, hrj a]
  have hend : (endMap H U).comp τ = i.comp rW := by
    apply ContinuousMap.ext
    intro w
    apply Subtype.ext
    rfl
  exact {
    N := N
    N_isOpen := hN
    j := j
    r := r
    j_val := hj
    retract := hr
    W := W
    W_isOpen := hW
    W_subset_N := hWN
    W_subset_U := hWU
    contains := hAW
    i := i
    i_val := fun _ => rfl
    k := k
    k_val := fun _ => rfl
    rW := rW
    rW_apply := fun _ => rfl
    jW := jW
    jW_val := fun _ => rfl
    rW_comp_jW := hrWjW
    homotopy := ((restrictedHomotopy H U).compContinuousMap τ).cast rfl hend }

/-- The existing actual ANR retraction supplies the construction for every
open ambient neighborhood of the entire open puncture stage. -/
theorem exists_comparisonData (p : BoundarySpace) (n : ℕ)
    (U : Set stablePlane) (hU : IsOpen U)
    (hAU : Set.range (onAmbientInclusion p n) ⊆ U) :
    Nonempty (ComparisonData p n U) := by
  obtain ⟨N, hN, j, r, hj, hr⟩ := exists_ambient_neighborhood_retraction p n
  exact ⟨comparisonOfRetraction p n U hU hAU N hN j r hj hr⟩

namespace ComparisonData

variable {p : BoundarySpace} {n : ℕ} {U : Set stablePlane}

/-- The neighborhood map is exactly the existing subspace-inclusion map. -/
theorem k_eq_setInclusion (D : ComparisonData p n U) :
    TopCat.ofHom D.k = IntegerHomology.setInclusion D.W_subset_U := by
  apply TopCat.hom_ext
  apply ContinuousMap.ext
  intro w
  exact Subtype.ext (D.k_val w)

/-- The actual inclusion on the retract is unchanged by the construction. -/
theorem k_comp_jW (D : ComparisonData p n U) : D.k.comp D.jW = D.i := by
  apply ContinuousMap.ext
  intro a
  apply Subtype.ext
  exact (D.k_val (D.jW a)).trans ((D.jW_val a).trans (D.i_val a).symm)

/-- In categorical order this says `k* = rW* ∘ i*`.  Every map is the
specified actual continuous map, in every degree. -/
theorem qz_square (D : ComparisonData p n U) (degree : ℕ) :
    qzSingularCohomologyMap degree (TopCat.ofHom D.k) =
      qzSingularCohomologyMap degree (TopCat.ofHom D.i) ≫
        qzSingularCohomologyMap degree (TopCat.ofHom D.rW) := by
  calc
    qzSingularCohomologyMap degree (TopCat.ofHom D.k) =
        qzSingularCohomologyMap degree (TopCat.ofHom (D.i.comp D.rW)) :=
      qzContinuousMap_homotopy D.homotopy degree
    _ = _ := qzSingularCohomologyMap_comp degree
      (TopCat.ofHom D.rW) (TopCat.ofHom D.i)

/-- The square with the literal accepted subspace-inclusion constructor. -/
theorem qz_actualInclusion_square (D : ComparisonData p n U) (degree : ℕ) :
    qzSingularCohomologyMap degree (IntegerHomology.setInclusion D.W_subset_U) =
      qzSingularCohomologyMap degree (TopCat.ofHom D.i) ≫
        qzSingularCohomologyMap degree (TopCat.ofHom D.rW) := by
  rw [← D.k_eq_setInclusion]
  exact D.qz_square degree

/-- In categorical order this says `jW* ∘ rW* = id`. -/
theorem qz_retract (D : ComparisonData p n U) (degree : ℕ) :
    qzSingularCohomologyMap degree (TopCat.ofHom D.rW) ≫
        qzSingularCohomologyMap degree (TopCat.ofHom D.jW) =
      𝟙 (qzSingularCohomology (TopCat.of (On p n)) degree) := by
  rw [← qzSingularCohomologyMap_comp]
  change qzSingularCohomologyMap degree (TopCat.ofHom (D.rW.comp D.jW)) = _
  rw [D.rW_comp_jW]
  exact qzSingularCohomologyMap_id degree (TopCat.of (On p n))

/-- The restriction of the actual neighborhood inclusion is the specified
stage inclusion; this is also a strict cohomology identity. -/
theorem qz_restriction (D : ComparisonData p n U) (degree : ℕ) :
    qzSingularCohomologyMap degree (TopCat.ofHom D.k) ≫
        qzSingularCohomologyMap degree (TopCat.ofHom D.jW) =
      qzSingularCohomologyMap degree (TopCat.ofHom D.i) := by
  rw [← qzSingularCohomologyMap_comp]
  change qzSingularCohomologyMap degree (TopCat.ofHom (D.k.comp D.jW)) = _
  rw [D.k_comp_jW]

end ComparisonData

end RauzyN4.R148ActualPunctureQZComparison
