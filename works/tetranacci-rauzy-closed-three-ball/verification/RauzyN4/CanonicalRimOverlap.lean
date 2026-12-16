import RauzyN4.CanonicalRimCover
import DifferentialGeometry.Topology.FundamentalGroup.Circle

noncomputable section
open Set Topology
open scoped ContinuousMap
namespace RauzyN4.CanonicalRim
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 3000000

def overlapOuter : C(RawOverlap,RawOuter) :=
  ⟨fun z => ⟨z.val,z.property.1⟩,continuous_subtype_val.subtype_mk _⟩
def rawOverlapDirection : C(RawOverlap,Circle) :=
  ⟨fun z => ⟨((rawPush 1 (overlapOuter z)).val : ℂ),
    mem_sphere_zero_iff_norm.mpr (rawPush_one_norm (overlapOuter z))⟩,
    (continuous_subtype_val.comp (continuous_subtype_val.comp
      (continuous_rawPush.comp (continuous_const.prodMk overlapOuter.continuous)))).subtype_mk _⟩

def halfDisk (z : Circle) : Disk := ⟨(1/2 : ℝ) • (z : ℂ),by
  norm_num [Metric.mem_closedBall,dist_zero_right,norm_smul,Circle.norm_coe]⟩
@[simp] theorem norm_halfDisk (z : Circle) : ‖(halfDisk z : ℂ)‖ = 1/2 := by
  simp [halfDisk,norm_smul,Circle.norm_coe]
def halfCircle : C(Circle,RawOverlap) :=
  ⟨fun z => ⟨halfDisk z,by rw [norm_halfDisk]; constructor <;> norm_num⟩,
    by unfold halfDisk; fun_prop⟩

@[simp] theorem direction_halfCircle (z : Circle) : rawOverlapDirection (halfCircle z) = z := by
  apply Subtype.ext
  change radialValue 1 (overlapOuter (halfCircle z)) = (z : ℂ)
  dsimp only [radialValue,radialScale,overlapOuter,halfCircle,ContinuousMap.coe_mk]
  rw [norm_halfDisk]
  norm_num [halfDisk,smul_smul] <;> ring

def midScale (t : unitInterval) (z : RawOverlap) : ℝ :=
  (1-(t:ℝ)) + (t:ℝ) / (2 * ‖(z.val : ℂ)‖)
def midValue (t : unitInterval) (z : RawOverlap) : ℂ := midScale t z • (z.val : ℂ)
theorem midScale_nonneg (t : unitInterval) (z : RawOverlap) : 0 ≤ midScale t z := by
  exact add_nonneg (sub_nonneg.mpr t.property.2)
    (div_nonneg t.property.1 (mul_nonneg (by norm_num) (le_of_lt z.property.1)))
theorem norm_midValue (t : unitInterval) (z : RawOverlap) :
    ‖midValue t z‖ = (1-(t:ℝ))*‖(z.val : ℂ)‖ + (t:ℝ)/2 := by
  rw [midValue,norm_smul,Real.norm_eq_abs,abs_of_nonneg (midScale_nonneg t z)]
  dsimp only [midScale]
  field_simp [ne_of_gt z.property.1]
  <;> ring
theorem midValue_bounds (t : unitInterval) (z : RawOverlap) :
    0 < ‖midValue t z‖ ∧ ‖midValue t z‖ < 1 := by
  rw [norm_midValue]
  have h0 := mul_nonneg (sub_nonneg.mpr t.property.2) (le_of_lt z.property.1)
  have h1 := mul_nonneg (sub_nonneg.mpr t.property.2) (le_of_lt (sub_pos.mpr z.property.2))
  by_cases ht : (t:ℝ) = 0
  · simpa [ht] using z.property
  · have htpos : 0 < (t:ℝ) := lt_of_le_of_ne t.property.1 (Ne.symm ht)
    constructor <;> nlinarith

def midPush (t : unitInterval) (z : RawOverlap) : RawOverlap :=
  ⟨⟨midValue t z,by simpa only [Metric.mem_closedBall,dist_zero_right]
    using (le_of_lt (midValue_bounds t z).2)⟩,midValue_bounds t z⟩
theorem continuous_midPush : Continuous (fun p : unitInterval × RawOverlap => midPush p.1 p.2) := by
  have ht : Continuous (fun p : unitInterval × RawOverlap => (p.1 : ℝ)) :=
    continuous_subtype_val.comp continuous_fst
  have hz : Continuous (fun p : unitInterval × RawOverlap => (p.2.val : ℂ)) :=
    continuous_subtype_val.comp (continuous_subtype_val.comp continuous_snd)
  have hc : Continuous (fun p : unitInterval × RawOverlap => midScale p.1 p.2) :=
    (continuous_const.sub ht).add
      (ht.div (continuous_const.mul hz.norm) (fun p => mul_ne_zero (by norm_num) (ne_of_gt p.2.property.1)))
  exact (hc.smul hz).subtype_mk _ |>.subtype_mk _

def midHomotopy : ContinuousMap.Homotopy (ContinuousMap.id RawOverlap)
    (halfCircle.comp rawOverlapDirection) where
  toFun p := midPush p.1 p.2
  continuous_toFun := continuous_midPush
  map_zero_left z := by
    apply Subtype.ext; apply Subtype.ext
    simp [midPush,midValue,midScale]
  map_one_left z := by
    apply Subtype.ext; apply Subtype.ext
    change midValue 1 z = (1/2 : ℝ) • radialValue 1 (overlapOuter z)
    dsimp only [midValue,midScale,radialValue,radialScale,overlapOuter,ContinuousMap.coe_mk]
    norm_num only [show ((1 : unitInterval) : ℝ) = 1 from rfl,sub_self,zero_add,smul_smul]
    congr 1
    field_simp [ne_of_gt z.property.1]

def rawOverlapCircleEquiv : RawOverlap ≃ₕ Circle where
  toFun := rawOverlapDirection
  invFun := halfCircle
  left_inv := ⟨midHomotopy.symm⟩
  right_inv := by
    have he : rawOverlapDirection.comp halfCircle = ContinuousMap.id Circle := by
      apply ContinuousMap.ext; intro z; exact direction_halfCircle z
    rw [he]

variable (R : Disk → Disk → Prop) (hR : BoundaryOnly R)
def overlapCircleEquiv : ↥(overlap R hR) ≃ₕ Circle :=
  (overlapHomeomorph R hR).symm.toHomotopyEquiv.trans rawOverlapCircleEquiv
def overlapCircleMap : C(Circle,↥(overlap R hR)) :=
  (rawOverlapMap R hR).comp halfCircle
def overlapToOuter : C(↥(overlap R hR),↥(outer R hR)) :=
  ⟨fun z => ⟨z.val,z.property.1⟩,continuous_subtype_val.subtype_mk _⟩

theorem overlap_equiv_inverse_literal :
    (overlapCircleEquiv R hR).invFun = overlapCircleMap R hR := rfl

/-- Every angle on the inner comparison circle returns to exactly the same
angle of the original attaching circle. This is stronger than a group isomorphism. -/
theorem retraction_overlap_circle (z : Circle) :
    rimRetraction R hR (overlapToOuter R hR (overlapCircleMap R hR z)) =
      rimCircleMap R hR z := by
  apply Subtype.ext
  change (pushed R hR 1 (rawOuterMap R hR (overlapOuter (halfCircle z)))).val =
    mk R (diskOfCircle z)
  rw [pushed_mk]
  apply congrArg (mk R)
  apply Subtype.ext
  exact congrArg (fun w : Circle => (w : ℂ)) (direction_halfCircle z)

theorem retraction_overlap_circle_map :
    (rimRetraction R hR).comp ((overlapToOuter R hR).comp (overlapCircleMap R hR)) =
      rimCircleMap R hR := by
  apply ContinuousMap.ext; intro z; exact retraction_overlap_circle R hR z

end RauzyN4.CanonicalRim
