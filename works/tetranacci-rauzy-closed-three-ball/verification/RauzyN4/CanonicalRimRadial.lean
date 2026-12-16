import RauzyN4.CanonicalRimFoundation
import DifferentialGeometry.Topology.Homotopy.DeformationRetract

noncomputable section
open Set Topology
open scoped ContinuousMap
namespace RauzyN4.CanonicalRim
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 3000000

def radialScale (t : unitInterval) (z : RawOuter) : ℝ :=
  (1 - (t : ℝ)) + (t : ℝ) / ‖(z.val : ℂ)‖
def radialValue (t : unitInterval) (z : RawOuter) : ℂ :=
  radialScale t z • (z.val : ℂ)

theorem radialScale_nonneg (t : unitInterval) (z : RawOuter) :
    0 ≤ radialScale t z :=
  add_nonneg (sub_nonneg.mpr t.property.2) (div_nonneg t.property.1 (le_of_lt z.property))
theorem norm_radialValue (t : unitInterval) (z : RawOuter) :
    ‖radialValue t z‖ = (1 - (t : ℝ)) * ‖(z.val : ℂ)‖ + (t : ℝ) := by
  rw [radialValue,norm_smul,Real.norm_eq_abs,abs_of_nonneg (radialScale_nonneg t z)]
  dsimp only [radialScale]
  rw [add_mul,div_mul_cancel₀ _ (ne_of_gt z.property)]
theorem radialValue_pos (t : unitInterval) (z : RawOuter) :
    0 < ‖radialValue t z‖ := by
  rw [norm_radialValue]
  have hr := norm_le_one z.val
  have h := mul_nonneg t.property.1 (sub_nonneg.mpr hr)
  nlinarith [z.property]
theorem radialValue_le_one (t : unitInterval) (z : RawOuter) :
    ‖radialValue t z‖ ≤ 1 := by
  rw [norm_radialValue]
  have h := mul_nonneg (sub_nonneg.mpr t.property.2)
    (sub_nonneg.mpr (norm_le_one z.val))
  nlinarith

def rawPush (t : unitInterval) (z : RawOuter) : RawOuter :=
  ⟨⟨radialValue t z,by simpa only [Metric.mem_closedBall,dist_zero_right]
    using radialValue_le_one t z⟩,radialValue_pos t z⟩

theorem continuous_rawPush : Continuous (fun p : unitInterval × RawOuter => rawPush p.1 p.2) := by
  have ht : Continuous (fun p : unitInterval × RawOuter => (p.1 : ℝ)) :=
    continuous_subtype_val.comp continuous_fst
  have hz : Continuous (fun p : unitInterval × RawOuter => (p.2.val : ℂ)) :=
    continuous_subtype_val.comp (continuous_subtype_val.comp continuous_snd)
  have hc : Continuous (fun p : unitInterval × RawOuter => radialScale p.1 p.2) :=
    (continuous_const.sub ht).add (ht.div hz.norm (fun p => ne_of_gt p.2.property))
  exact (hc.smul hz).subtype_mk _ |>.subtype_mk _

@[simp] theorem rawPush_zero (z : RawOuter) : rawPush 0 z = z := by
  apply Subtype.ext; apply Subtype.ext
  simp [rawPush,radialValue,radialScale]
theorem rawPush_fixed (t : unitInterval) (z : RawOuter)
    (hz : ‖(z.val : ℂ)‖ = 1) : rawPush t z = z := by
  apply Subtype.ext; apply Subtype.ext
  simp [rawPush,radialValue,radialScale,hz]
theorem rawPush_one_norm (z : RawOuter) : ‖((rawPush 1 z).val : ℂ)‖ = 1 := by
  change ‖radialValue 1 z‖ = 1
  simp [norm_radialValue]

variable (R : Disk → Disk → Prop) (hR : BoundaryOnly R)
def rawPushed (t : unitInterval) : C(RawOuter,↥(outer R hR)) :=
  (rawOuterMap R hR).comp
    ⟨rawPush t,continuous_rawPush.comp (continuous_const.prodMk continuous_id)⟩

theorem rawPushed_factors (t : unitInterval) :
    Function.FactorsThrough (rawPushed R hR t) (rawOuterMap R hR) := by
  intro x y he
  have hxy : mk R x.val = mk R y.val := congrArg Subtype.val he
  rcases eqvGen_eq_or_boundary R hR (Quot.eqvGen_exact hxy) with h | h
  · have heq : x = y := Subtype.ext h
    rw [heq]
  · change rawOuterMap R hR (rawPush t x) = rawOuterMap R hR (rawPush t y)
    rw [rawPush_fixed t x h.1,rawPush_fixed t y h.2]
    exact he

def pushed (t : unitInterval) : C(↥(outer R hR),↥(outer R hR)) :=
  (rawOuter_quotient R hR).lift (rawPushed R hR t) (rawPushed_factors R hR t)

@[simp] theorem pushed_mk (t : unitInterval) (z : RawOuter) :
    pushed R hR t (rawOuterMap R hR z) = rawOuterMap R hR (rawPush t z) := by
  exact congrArg (fun f : C(RawOuter,↥(outer R hR)) => f z)
    ((rawOuter_quotient R hR).lift_comp (rawPushed R hR t) (rawPushed_factors R hR t))

theorem continuous_pushed :
    Continuous (fun p : unitInterval × ↥(outer R hR) => pushed R hR p.1 p.2) := by
  apply (rawOuter_quotient R hR).continuous_lift_prod_right
  simp only [pushed_mk]
  exact (rawOuterMap R hR).continuous.comp continuous_rawPush

@[simp] theorem pushed_zero (x : ↥(outer R hR)) : pushed R hR 0 x = x := by
  obtain ⟨z,rfl⟩ := (rawOuter_quotient R hR).surjective x
  rw [pushed_mk,rawPush_zero]
theorem pushed_fixed (t : unitInterval) (x : ↥(outer R hR))
    (hx : radius R hR x.val = 1) : pushed R hR t x = x := by
  obtain ⟨z,rfl⟩ := (rawOuter_quotient R hR).surjective x
  change ‖(z.val : ℂ)‖ = 1 at hx
  rw [pushed_mk,rawPush_fixed t z hx]
theorem pushed_one_rim (x : ↥(outer R hR)) :
    radius R hR (pushed R hR 1 x).val = 1 := by
  obtain ⟨z,rfl⟩ := (rawOuter_quotient R hR).surjective x
  rw [pushed_mk]
  exact rawPush_one_norm z

def rimInOuter : Set ↥(outer R hR) := {x | radius R hR x.val = 1}

/-- Strong deformation retraction of the actual punctured quotient onto its
actual rim. Every rim point is fixed for the entire homotopy. -/
def rimStrongRetract :
    DifferentialGeometry.Topology.Homotopy.StrongDeformationRetract (rimInOuter R hR) where
  retraction := ⟨fun x => ⟨pushed R hR 1 x,pushed_one_rim R hR x⟩,
    (pushed R hR 1).continuous.subtype_mk _⟩
  homotopy := {
    toHomotopy := {
      toContinuousMap := ⟨fun p => pushed R hR p.1 p.2,continuous_pushed R hR⟩
      map_zero_left := pushed_zero R hR
      map_one_left := fun _ => rfl }
    prop' := fun t x hx => pushed_fixed R hR t x hx }

end RauzyN4.CanonicalRim
