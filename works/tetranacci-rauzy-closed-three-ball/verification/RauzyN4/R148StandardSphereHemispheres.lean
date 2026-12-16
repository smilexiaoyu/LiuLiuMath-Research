import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Topology.Homeomorph.Lemmas
import Mathlib.Tactic

/-!
The actual standard closed disk is homeomorphic to each actual standard
closed hemisphere of the Euclidean unit two-sphere.  The maps use the
whole coordinate lifts `(p₀,p₁,±sqrt (1-‖p‖²))`, and their continuous
inverses are the two-coordinate projection.  All boundary, overlap, and
cover assertions concern complete sets.  No hemisphere chart is supplied.

This is exclusively standard Euclidean geometry.  It does not identify an
abstract BoundarySpace, any actual Cell complement, or any ambient ball.
-/

noncomputable section
open Set Topology

namespace RauzyN4.R148StandardSphereHemispheres

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
set_option maxRecDepth 4000

abbrev Plane2 := EuclideanSpace ℝ (Fin 2)
abbrev Space3 := EuclideanSpace ℝ (Fin 3)

def unitDisk : Set Plane2 := Metric.closedBall 0 1
def unitCircle : Set Plane2 := Metric.sphere 0 1
def unitSphere : Set Space3 := Metric.sphere 0 1
def upperHemisphere : Set Space3 := unitSphere ∩ {q | 0 ≤ q 2}
def lowerHemisphere : Set Space3 := unitSphere ∩ {q | q 2 ≤ 0}
def equator : Set Space3 := unitSphere ∩ {q | q 2 = 0}

/-- Coordinate assembly retains the original complete plane point. -/
def assemble (p : Plane2) (z : ℝ) : Space3 := !₂[p 0,p 1,z]

def projection (q : Space3) : Plane2 := !₂[q 0,q 1]

@[simp] theorem assemble_zero (p : Plane2) (z : ℝ) : assemble p z 0 = p 0 := rfl
@[simp] theorem assemble_one (p : Plane2) (z : ℝ) : assemble p z 1 = p 1 := rfl
@[simp] theorem assemble_two (p : Plane2) (z : ℝ) : assemble p z 2 = z := rfl
@[simp] theorem projection_zero (q : Space3) : projection q 0 = q 0 := rfl
@[simp] theorem projection_one (q : Space3) : projection q 1 = q 1 := rfl

@[simp] theorem projection_assemble (p : Plane2) (z : ℝ) : projection (assemble p z) = p := by
  ext i
  fin_cases i <;> rfl

theorem assemble_projection (q : Space3) : assemble (projection q) (q 2) = q := by
  ext i
  fin_cases i <;> rfl

theorem norm_sq_assemble (p : Plane2) (z : ℝ) :
    ‖assemble p z‖ ^ 2 = ‖p‖ ^ 2 + z ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq,EuclideanSpace.real_norm_sq_eq]
  simp [Fin.sum_univ_two,Fin.sum_univ_three,assemble,PiLp.toLp_apply]

theorem norm_sq_projection (q : Space3) :
    ‖projection q‖ ^ 2 + (q 2) ^ 2 = ‖q‖ ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq,EuclideanSpace.real_norm_sq_eq]
  simp [Fin.sum_univ_two,Fin.sum_univ_three,projection,PiLp.toLp_apply]

universe u

theorem continuous_assemble {X : Type u} [TopologicalSpace X]
    {f : X → Plane2} {g : X → ℝ} (hf : Continuous f) (hg : Continuous g) :
    Continuous (fun x => assemble (f x) (g x)) := by
  unfold assemble
  apply (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp
  refine continuous_pi ?_
  intro i
  fin_cases i
  · simpa [Function.comp_def] using (PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) 0).comp hf
  · simpa [Function.comp_def] using (PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) 1).comp hf
  · simpa using hg

theorem continuous_projection : Continuous projection := by
  unfold projection
  apply (PiLp.continuous_toLp 2 (fun _ : Fin 2 => ℝ)).comp
  refine continuous_pi ?_
  intro i
  fin_cases i
  · simpa using (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 0)
  · simpa using (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 1)

def height (p : Plane2) : ℝ := Real.sqrt (1 - ‖p‖ ^ 2)
def upperLift (p : Plane2) : Space3 := assemble p (height p)
def lowerLift (p : Plane2) : Space3 := assemble p (-height p)
def equatorLift (p : Plane2) : Space3 := assemble p 0

theorem continuous_height : Continuous height :=
  (continuous_const.sub (continuous_norm.pow 2)).sqrt

theorem continuous_upperLift : Continuous upperLift :=
  continuous_assemble continuous_id continuous_height

theorem continuous_lowerLift : Continuous lowerLift :=
  continuous_assemble continuous_id continuous_height.neg

theorem continuous_equatorLift : Continuous equatorLift :=
  continuous_assemble continuous_id continuous_const

theorem height_nonneg (p : Plane2) : 0 ≤ height p := Real.sqrt_nonneg _

theorem remainder_nonneg {p : Plane2} (hp : p ∈ unitDisk) : 0 ≤ 1 - ‖p‖ ^ 2 := by
  have hn : ‖p‖ ≤ 1 := mem_closedBall_zero_iff.mp hp
  nlinarith [norm_nonneg p]

theorem height_sq {p : Plane2} (hp : p ∈ unitDisk) :
    height p ^ 2 = 1 - ‖p‖ ^ 2 := Real.sq_sqrt (remainder_nonneg hp)

theorem upperLift_mem_sphere {p : Plane2} (hp : p ∈ unitDisk) :
    upperLift p ∈ unitSphere := by
  rw [unitSphere,mem_sphere_zero_iff_norm]
  apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
  have hh := height_sq hp
  rw [upperLift,norm_sq_assemble]
  nlinarith

theorem lowerLift_mem_sphere {p : Plane2} (hp : p ∈ unitDisk) :
    lowerLift p ∈ unitSphere := by
  rw [unitSphere,mem_sphere_zero_iff_norm]
  apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
  have hh := height_sq hp
  rw [lowerLift,norm_sq_assemble]
  nlinarith

theorem upperLift_mem {p : Plane2} (hp : p ∈ unitDisk) : upperLift p ∈ upperHemisphere :=
  ⟨upperLift_mem_sphere hp,height_nonneg p⟩

theorem lowerLift_mem {p : Plane2} (hp : p ∈ unitDisk) : lowerLift p ∈ lowerHemisphere :=
  ⟨lowerLift_mem_sphere hp,neg_nonpos.mpr (height_nonneg p)⟩

theorem projection_mem_disk {q : Space3} (hq : q ∈ unitSphere) :
    projection q ∈ unitDisk := by
  apply mem_closedBall_zero_iff.mpr
  apply (sq_le_one_iff₀ (norm_nonneg _)).mp
  have hn : ‖q‖ = 1 := mem_sphere_zero_iff_norm.mp hq
  have hh := norm_sq_projection q
  rw [hn] at hh
  nlinarith [sq_nonneg (q 2)]

theorem height_projection {q : Space3} (hq : q ∈ unitSphere) :
    height (projection q) = |q 2| := by
  have hn : ‖q‖ = 1 := mem_sphere_zero_iff_norm.mp hq
  have hh := norm_sq_projection q
  rw [hn] at hh
  have he : 1 - ‖projection q‖ ^ 2 = (q 2) ^ 2 := by nlinarith
  unfold height
  rw [he,Real.sqrt_sq_eq_abs]

theorem upperLift_projection {q : Space3} (hq : q ∈ upperHemisphere) :
    upperLift (projection q) = q := by
  unfold upperLift
  rw [height_projection hq.1,abs_of_nonneg hq.2]
  exact assemble_projection q

theorem lowerLift_projection {q : Space3} (hq : q ∈ lowerHemisphere) :
    lowerLift (projection q) = q := by
  unfold lowerLift
  rw [height_projection hq.1,abs_of_nonpos hq.2,neg_neg]
  exact assemble_projection q

/-- A genuine two-sided continuous equivalence, with projection as inverse. -/
def upperHomeomorph : ↥unitDisk ≃ₜ ↥upperHemisphere where
  toFun p := ⟨upperLift p,upperLift_mem p.property⟩
  invFun q := ⟨projection q,projection_mem_disk q.property.1⟩
  left_inv p := Subtype.ext (projection_assemble p (height p))
  right_inv q := Subtype.ext (upperLift_projection q.property)
  continuous_toFun := (continuous_upperLift.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := (continuous_projection.comp continuous_subtype_val).subtype_mk _

def lowerHomeomorph : ↥unitDisk ≃ₜ ↥lowerHemisphere where
  toFun p := ⟨lowerLift p,lowerLift_mem p.property⟩
  invFun q := ⟨projection q,projection_mem_disk q.property.1⟩
  left_inv p := Subtype.ext (projection_assemble p (-height p))
  right_inv q := Subtype.ext (lowerLift_projection q.property)
  continuous_toFun := (continuous_lowerLift.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := (continuous_projection.comp continuous_subtype_val).subtype_mk _

@[simp] theorem upperHomeomorph_apply (p : ↥unitDisk) :
    (upperHomeomorph p : Space3) = upperLift p := rfl

@[simp] theorem lowerHomeomorph_apply (p : ↥unitDisk) :
    (lowerHomeomorph p : Space3) = lowerLift p := rfl

@[simp] theorem upperHomeomorph_symm_apply (q : ↥upperHemisphere) :
    (upperHomeomorph.symm q : Plane2) = projection q := rfl

@[simp] theorem lowerHomeomorph_symm_apply (q : ↥lowerHemisphere) :
    (lowerHomeomorph.symm q : Plane2) = projection q := rfl

/-! Exact complete hemisphere and boundary geometry. -/

theorem upperLift_image_disk : upperLift '' unitDisk = upperHemisphere := by
  apply Subset.antisymm
  · rintro q ⟨p,hp,rfl⟩
    exact upperLift_mem hp
  · intro q hq
    exact ⟨projection q,projection_mem_disk hq.1,upperLift_projection hq⟩

theorem lowerLift_image_disk : lowerLift '' unitDisk = lowerHemisphere := by
  apply Subset.antisymm
  · rintro q ⟨p,hp,rfl⟩
    exact lowerLift_mem hp
  · intro q hq
    exact ⟨projection q,projection_mem_disk hq.1,lowerLift_projection hq⟩

theorem height_zero_iff {p : Plane2} (hp : p ∈ unitDisk) :
    height p = 0 ↔ p ∈ unitCircle := by
  constructor
  · intro hz
    rw [unitCircle,mem_sphere_zero_iff_norm]
    apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
    have hh := height_sq hp
    rw [hz] at hh
    nlinarith
  · intro hp'
    have hn : ‖p‖ = 1 := mem_sphere_zero_iff_norm.mp hp'
    simp [height,hn]

theorem upperLift_eq_equatorLift {p : Plane2} (hp : p ∈ unitCircle) :
    upperLift p = equatorLift p := by
  unfold upperLift equatorLift
  rw [(height_zero_iff (Metric.sphere_subset_closedBall hp)).mpr hp]

theorem lowerLift_eq_equatorLift {p : Plane2} (hp : p ∈ unitCircle) :
    lowerLift p = equatorLift p := by
  unfold lowerLift equatorLift
  rw [(height_zero_iff (Metric.sphere_subset_closedBall hp)).mpr hp,neg_zero]

theorem equatorLift_mem {p : Plane2} (hp : p ∈ unitCircle) : equatorLift p ∈ equator := by
  refine ⟨?_,rfl⟩
  rw [← upperLift_eq_equatorLift hp]
  exact upperLift_mem_sphere (Metric.sphere_subset_closedBall hp)

theorem projection_mem_circle {q : Space3} (hq : q ∈ equator) :
    projection q ∈ unitCircle := by
  rw [unitCircle,mem_sphere_zero_iff_norm]
  apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
  have hn : ‖q‖ = 1 := mem_sphere_zero_iff_norm.mp hq.1
  have hz : q 2 = 0 := hq.2
  have hh := norm_sq_projection q
  rw [hn,hz] at hh
  nlinarith

theorem equatorLift_projection {q : Space3} (hq : q ∈ equator) :
    equatorLift (projection q) = q := by
  ext i
  fin_cases i
  · rfl
  · rfl
  · exact hq.2.symm

theorem upperLift_mem_equator_iff {p : Plane2} (hp : p ∈ unitDisk) :
    upperLift p ∈ equator ↔ p ∈ unitCircle := by
  constructor
  · intro hq
    exact (height_zero_iff hp).mp hq.2
  · intro hp'
    rw [upperLift_eq_equatorLift hp']
    exact equatorLift_mem hp'

theorem lowerLift_mem_equator_iff {p : Plane2} (hp : p ∈ unitDisk) :
    lowerLift p ∈ equator ↔ p ∈ unitCircle := by
  constructor
  · intro hq
    exact (height_zero_iff hp).mp (neg_eq_zero.mp hq.2)
  · intro hp'
    rw [lowerLift_eq_equatorLift hp']
    exact equatorLift_mem hp'

theorem upperLift_image_circle : upperLift '' unitCircle = equator := by
  apply Subset.antisymm
  · rintro q ⟨p,hp,rfl⟩
    rw [upperLift_eq_equatorLift hp]
    exact equatorLift_mem hp
  · intro q hq
    refine ⟨projection q,projection_mem_circle hq,?_⟩
    exact upperLift_projection ⟨hq.1,hq.2.symm.le⟩

theorem lowerLift_image_circle : lowerLift '' unitCircle = equator := by
  apply Subset.antisymm
  · rintro q ⟨p,hp,rfl⟩
    rw [lowerLift_eq_equatorLift hp]
    exact equatorLift_mem hp
  · intro q hq
    refine ⟨projection q,projection_mem_circle hq,?_⟩
    exact lowerLift_projection ⟨hq.1,hq.2.le⟩

/-- The two WHOLE disk-boundary maps agree point for point. -/
theorem lifts_agree_on_whole_circle (p : Plane2) (hp : p ∈ unitCircle) :
    upperLift p = lowerLift p :=
  (upperLift_eq_equatorLift hp).trans (lowerLift_eq_equatorLift hp).symm

theorem homeomorphs_agree_on_whole_boundary (p : ↥unitCircle) :
    (upperHomeomorph (Set.inclusion Metric.sphere_subset_closedBall p) : Space3) =
      (lowerHomeomorph (Set.inclusion Metric.sphere_subset_closedBall p) : Space3) :=
  lifts_agree_on_whole_circle p p.property

/-- A single actual equator homeomorphism describes both boundary maps. -/
def equatorHomeomorph : ↥unitCircle ≃ₜ ↥equator where
  toFun p := ⟨equatorLift p,equatorLift_mem p.property⟩
  invFun q := ⟨projection q,projection_mem_circle q.property⟩
  left_inv p := Subtype.ext (projection_assemble p 0)
  right_inv q := Subtype.ext (equatorLift_projection q.property)
  continuous_toFun := (continuous_equatorLift.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := (continuous_projection.comp continuous_subtype_val).subtype_mk _

theorem upper_boundary_eq_equatorHomeomorph (p : ↥unitCircle) :
    (upperHomeomorph (Set.inclusion Metric.sphere_subset_closedBall p) : Space3) =
      (equatorHomeomorph p : Space3) := upperLift_eq_equatorLift p.property

theorem lower_boundary_eq_equatorHomeomorph (p : ↥unitCircle) :
    (lowerHomeomorph (Set.inclusion Metric.sphere_subset_closedBall p) : Space3) =
      (equatorHomeomorph p : Space3) := lowerLift_eq_equatorLift p.property

theorem upperHemisphere_subset_sphere : upperHemisphere ⊆ unitSphere := inter_subset_left
theorem lowerHemisphere_subset_sphere : lowerHemisphere ⊆ unitSphere := inter_subset_left
theorem equator_subset_sphere : equator ⊆ unitSphere := inter_subset_left

theorem upperHemisphere_union_lower : upperHemisphere ∪ lowerHemisphere = unitSphere := by
  apply Subset.antisymm
  · exact union_subset upperHemisphere_subset_sphere lowerHemisphere_subset_sphere
  · intro q hq
    rcases le_total 0 (q 2) with hz | hz
    · exact Or.inl ⟨hq,hz⟩
    · exact Or.inr ⟨hq,hz⟩

theorem upperHemisphere_inter_lower : upperHemisphere ∩ lowerHemisphere = equator := by
  ext q
  constructor
  · rintro ⟨hu,hl⟩
    exact ⟨hu.1,le_antisymm hl.2 hu.2⟩
  · intro hq
    exact ⟨⟨hq.1,hq.2.symm.le⟩,⟨hq.1,hq.2.le⟩⟩

theorem upperHemisphere_isClosed : IsClosed upperHemisphere :=
  Metric.isClosed_sphere.inter (isClosed_le continuous_const (PiLp.continuous_apply 2 _ 2))

theorem lowerHemisphere_isClosed : IsClosed lowerHemisphere :=
  Metric.isClosed_sphere.inter (isClosed_le (PiLp.continuous_apply 2 _ 2) continuous_const)

theorem equator_isClosed : IsClosed equator :=
  Metric.isClosed_sphere.inter (isClosed_eq (PiLp.continuous_apply 2 _ 2) continuous_const)

/-- Both hemisphere maps regarded in the SAME standard sphere type. -/
def upperSphereMap (p : ↥unitDisk) : ↥unitSphere :=
  Set.inclusion upperHemisphere_subset_sphere (upperHomeomorph p)

def lowerSphereMap (p : ↥unitDisk) : ↥unitSphere :=
  Set.inclusion lowerHemisphere_subset_sphere (lowerHomeomorph p)

theorem continuous_upperSphereMap : Continuous upperSphereMap :=
  (continuous_subtype_val.comp upperHomeomorph.continuous).subtype_mk _

theorem continuous_lowerSphereMap : Continuous lowerSphereMap :=
  (continuous_subtype_val.comp lowerHomeomorph.continuous).subtype_mk _

/-- Literal equality in the common sphere type, at EVERY boundary point. -/
theorem sphereMaps_agree_on_whole_boundary (p : ↥unitCircle) :
    upperSphereMap (Set.inclusion Metric.sphere_subset_closedBall p) =
      lowerSphereMap (Set.inclusion Metric.sphere_subset_closedBall p) :=
  Subtype.ext (homeomorphs_agree_on_whole_boundary p)

theorem upperHomeomorph_mem_equator_iff (p : ↥unitDisk) :
    (upperHomeomorph p : Space3) ∈ equator ↔ (p : Plane2) ∈ unitCircle :=
  upperLift_mem_equator_iff p.property

theorem lowerHomeomorph_mem_equator_iff (p : ↥unitDisk) :
    (lowerHomeomorph p : Space3) ∈ equator ↔ (p : Plane2) ∈ unitCircle :=
  lowerLift_mem_equator_iff p.property

/-- A cross-hemisphere equality occurs precisely at the SAME entire disk
boundary point.  No gluing or boundary correspondence is an input. -/
theorem upper_lower_eq_iff (u v : ↥unitDisk) :
    (upperHomeomorph u : Space3) = (lowerHomeomorph v : Space3) ↔
      u = v ∧ (u : Plane2) ∈ Metric.sphere (0 : Plane2) 1 := by
  change upperLift (u : Plane2) = lowerLift (v : Plane2) ↔
    u = v ∧ (u : Plane2) ∈ unitCircle
  constructor
  · intro h
    have hp := congrArg projection h
    have huv : u = v := Subtype.ext (by
      simpa only [upperLift,lowerLift,projection_assemble] using hp)
    have hz : height (u : Plane2) = -height (v : Plane2) := by
      simpa only [upperLift,lowerLift,assemble_two] using
        congrArg (fun q : Space3 => q 2) h
    rw [← huv] at hz
    exact ⟨huv,(height_zero_iff u.property).mp (by linarith)⟩
  · rintro ⟨huv,hp⟩
    rw [← huv]
    exact lifts_agree_on_whole_circle u hp

theorem upperSphereMap_eq_lowerSphereMap_iff (u v : ↥unitDisk) :
    upperSphereMap u = lowerSphereMap v ↔
      u = v ∧ (u : Plane2) ∈ Metric.sphere (0 : Plane2) 1 := by
  constructor
  · intro h
    exact (upper_lower_eq_iff u v).mp
      (congrArg (fun z : ↥unitSphere => (z : Space3)) h)
  · intro h
    exact Subtype.ext ((upper_lower_eq_iff u v).mpr h)

theorem upperSphereMap_injective : Function.Injective upperSphereMap := by
  intro u v h
  apply upperHomeomorph.injective
  exact Subtype.ext (congrArg (fun z : ↥unitSphere => (z : Space3)) h)

theorem lowerSphereMap_injective : Function.Injective lowerSphereMap := by
  intro u v h
  apply lowerHomeomorph.injective
  exact Subtype.ext (congrArg (fun z : ↥unitSphere => (z : Space3)) h)

/-- The complete image of the upper disk map inside the common sphere. -/
theorem range_upperSphereMap : range upperSphereMap = Subtype.val ⁻¹' upperHemisphere := by
  ext q
  constructor
  · rintro ⟨p,rfl⟩
    exact (upperHomeomorph p).property
  · intro hq
    obtain ⟨p,hp⟩ := upperHomeomorph.surjective ⟨(q : Space3),hq⟩
    exact ⟨p,Subtype.ext (congrArg (fun z : ↥upperHemisphere => (z : Space3)) hp)⟩

theorem range_lowerSphereMap : range lowerSphereMap = Subtype.val ⁻¹' lowerHemisphere := by
  ext q
  constructor
  · rintro ⟨p,rfl⟩
    exact (lowerHomeomorph p).property
  · intro hq
    obtain ⟨p,hp⟩ := lowerHomeomorph.surjective ⟨(q : Space3),hq⟩
    exact ⟨p,Subtype.ext (congrArg (fun z : ↥lowerHemisphere => (z : Space3)) hp)⟩

theorem ranges_cover_sphere : range upperSphereMap ∪ range lowerSphereMap = univ := by
  rw [range_upperSphereMap,range_lowerSphereMap,← preimage_union,upperHemisphere_union_lower]
  ext q
  exact iff_true_intro q.property

theorem ranges_inter_eq_equator :
    range upperSphereMap ∩ range lowerSphereMap = Subtype.val ⁻¹' equator := by
  rw [range_upperSphereMap,range_lowerSphereMap,← preimage_inter,upperHemisphere_inter_lower]

theorem range_upperSphereMap_isClosed : IsClosed (range upperSphereMap) := by
  rw [range_upperSphereMap]
  exact upperHemisphere_isClosed.preimage continuous_subtype_val

theorem range_lowerSphereMap_isClosed : IsClosed (range lowerSphereMap) := by
  rw [range_lowerSphereMap]
  exact lowerHemisphere_isClosed.preimage continuous_subtype_val

end RauzyN4.R148StandardSphereHemispheres
