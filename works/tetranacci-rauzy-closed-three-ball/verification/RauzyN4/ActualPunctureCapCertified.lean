import RauzyN4.ActualSurfaceOneRelationCertified
import Mathlib.Analysis.Normed.Module.Normalize
import Mathlib.Topology.Homotopy.Equiv
import DifferentialGeometry.Topology.FundamentalGroup.HomotopyEquiv
import RauzyN4.ActualSurfaceOneRelation
import RauzyN4.FrozenActualPuncturePi1Goal
import Mathlib.Geometry.Manifold.HasGroupoid
import RauzyN4.CompletionSurfaceOneRelation
import RauzyN4.IntrinsicInfinityCertified

/-! The complete new increment, assembled from retained exact source parts.
Only internal imports are removed. Each file-level noncomputable section
is explicitly closed at its original source boundary. -/

/- BEGIN SOURCE PART: puncture_work/ActualSurfacePunctureHomotopy.lean -/

/-! A strong deformation retraction on the actual punctured surface.
The complete disk complement is fixed pointwise, including its attaching rim.
No free group, triangulation, presentation or classification is assumed. -/
noncomputable section
open Set Topology
open scoped ContinuousMap
namespace RauzyN4.ActualSurfacePunctureHomotopy
open SurfaceDiskGoal ActualSurfaceDiskGeometry
open NormedSpace
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 3000000
attribute [local instance] Classical.propDecidable

variable {S : Type} [TopologicalSpace S] [T2Space S]

def punctured (d : ChartDisk S) : Set S := {d.chart 0}ᶜ

theorem center_mem_hole (d : ChartDisk S) : d.chart 0 ∈ hole d :=
  ⟨0, by simp, rfl⟩

theorem core_subset_punctured (d : ChartDisk S) : core d ⊆ punctured d := by
  intro x hx
  change x ≠ d.chart 0
  intro h
  apply hx
  rw [h]
  exact center_mem_hole d

def coreToPunctured (d : ChartDisk S) : C(↥(core d), ↥(punctured d)) where
  toFun x := ⟨x.val, core_subset_punctured d x.property⟩
  continuous_toFun := continuous_subtype_val.subtype_mk _

theorem coordinate_mem_closedBall (d : ChartDisk S) (x : S) (hx : x ∈ disk d) :
    d.chart.symm x ∈ Metric.closedBall (0 : SurfaceDiskGoal.Plane) 1 := by
  obtain ⟨v,hv,rfl⟩ := hx
  rw [d.chart.left_inv (unitDisk_source d hv)]
  exact hv

theorem chart_coordinate (d : ChartDisk S) (x : S) (hx : x ∈ disk d) :
    d.chart (d.chart.symm x) = x := by
  obtain ⟨v,hv,rfl⟩ := hx
  rw [d.chart.left_inv (unitDisk_source d hv)]

theorem disk_subset_chart_target (d : ChartDisk S) : disk d ⊆ d.chart.target := by
  rintro x ⟨v,hv,rfl⟩
  exact d.chart.mapsTo (unitDisk_source d hv)

theorem coordinate_ne_zero (d : ChartDisk S) (x : ↥(punctured d))
    (hx : x.val ∈ disk d) : d.chart.symm x.val ≠ 0 := by
  intro hz
  have h := chart_coordinate d x.val hx
  rw [hz] at h
  exact x.property h.symm

theorem coordinate_norm_le_one (d : ChartDisk S) (x : S) (hx : x ∈ disk d) :
    ‖d.chart.symm x‖ ≤ 1 := by
  simpa only [Metric.mem_closedBall, dist_eq_norm, sub_zero] using
    coordinate_mem_closedBall d x hx

theorem coordinate_norm_eq_one (d : ChartDisk S) (x : S)
    (hx : x ∈ disk d) (hc : x ∈ core d) : ‖d.chart.symm x‖ = 1 := by
  apply le_antisymm (coordinate_norm_le_one d x hx)
  by_contra hn
  have hlt : ‖d.chart.symm x‖ < 1 := lt_of_not_ge hn
  apply hc
  refine ⟨d.chart.symm x, ?_, chart_coordinate d x hx⟩
  simpa only [Metric.mem_ball, dist_eq_norm, sub_zero] using hlt

/-- Radial interpolation in the *same* disk coordinates. -/
def radialPoint (t : unitInterval) (v : SurfaceDiskGoal.Plane) : SurfaceDiskGoal.Plane :=
  ((1 - (t : ℝ)) * ‖v‖ + (t : ℝ)) • normalize v

theorem radial_scale_nonneg (t : unitInterval) (v : SurfaceDiskGoal.Plane) :
    0 ≤ (1 - (t : ℝ)) * ‖v‖ + (t : ℝ) :=
  add_nonneg (mul_nonneg (sub_nonneg.mpr t.property.2) (norm_nonneg v)) t.property.1

theorem radial_scale_pos (t : unitInterval) (v : SurfaceDiskGoal.Plane) (hv : v ≠ 0) :
    0 < (1 - (t : ℝ)) * ‖v‖ + (t : ℝ) := by
  by_cases ht : (t : ℝ) = 1
  · simp [ht]
  · have hlt : (t : ℝ) < 1 := lt_of_le_of_ne t.property.2 ht
    exact add_pos_of_pos_of_nonneg
      (mul_pos (sub_pos.mpr hlt) (norm_pos_iff.mpr hv)) t.property.1

theorem norm_radialPoint (t : unitInterval) (v : SurfaceDiskGoal.Plane) (hv : v ≠ 0) :
    ‖radialPoint t v‖ = (1 - (t : ℝ)) * ‖v‖ + (t : ℝ) := by
  rw [radialPoint, norm_smul, Real.norm_of_nonneg (radial_scale_nonneg t v),
    norm_normalize hv, mul_one]

theorem radialPoint_ne_zero (t : unitInterval) (v : SurfaceDiskGoal.Plane) (hv : v ≠ 0) :
    radialPoint t v ≠ 0 := by
  apply norm_pos_iff.mp
  rw [norm_radialPoint t v hv]
  exact radial_scale_pos t v hv

theorem radialPoint_mem_closedBall (t : unitInterval) (v : SurfaceDiskGoal.Plane)
    (hv : v ≠ 0) (hle : ‖v‖ ≤ 1) :
    radialPoint t v ∈ Metric.closedBall (0 : SurfaceDiskGoal.Plane) 1 := by
  rw [Metric.mem_closedBall, dist_eq_norm, sub_zero, norm_radialPoint t v hv]
  calc
    (1 - (t : ℝ)) * ‖v‖ + (t : ℝ) ≤ (1 - (t : ℝ)) * 1 + (t : ℝ) := by
      have hm := mul_le_mul_of_nonneg_left hle (sub_nonneg.mpr t.property.2)
      linarith
    _ = 1 := by ring

@[simp] theorem radialPoint_zero (v : SurfaceDiskGoal.Plane) : radialPoint 0 v = v := by
  simp [radialPoint]

@[simp] theorem radialPoint_one (v : SurfaceDiskGoal.Plane) :
    radialPoint 1 v = normalize v := by simp [radialPoint]

theorem radialPoint_of_norm_one (t : unitInterval) (v : SurfaceDiskGoal.Plane)
    (hv : ‖v‖ = 1) : radialPoint t v = v := by
  rw [radialPoint, hv, normalize_eq_self_of_norm_eq_one hv]
  have h : (1 - (t : ℝ)) * 1 + (t : ℝ) = 1 := by ring
  rw [h, one_smul]

def motionRegion (d : ChartDisk S) : Set (unitInterval × ↥(punctured d)) :=
  {z | z.2.val ∈ hole d}

def chartMotion (d : ChartDisk S) (z : unitInterval × ↥(punctured d)) : S :=
  d.chart (radialPoint z.1 (d.chart.symm z.2.val))

def rawMotion (d : ChartDisk S) : unitInterval × ↥(punctured d) → S :=
  (motionRegion d).piecewise (chartMotion d) (fun z => z.2.val)

theorem closure_motionRegion (d : ChartDisk S) :
    closure (motionRegion d) ⊆ {z | z.2.val ∈ disk d} := by
  apply closure_minimal
  · intro z hz
    exact hole_subset_disk d hz
  · exact (disk_closed d).preimage (continuous_subtype_val.comp continuous_snd)

theorem rawMotion_continuous (d : ChartDisk S) : Continuous (rawMotion d) := by
  have hp : Continuous (fun z : unitInterval × ↥(punctured d) => z.2.val) :=
    continuous_subtype_val.comp continuous_snd
  have ho : IsOpen (motionRegion d) := (hole_open d).preimage hp
  have hfront : ∀ z ∈ frontier (motionRegion d), chartMotion d z = z.2.val := by
    intro z hz
    have hd := closure_motionRegion d (frontier_subset_closure hz)
    have hc : z.2.val ∈ core d := by
      change z ∉ motionRegion d
      intro hm
      exact Set.disjoint_left.mp disjoint_interior_frontier
        (ho.interior_eq.symm ▸ hm) hz
    change d.chart (radialPoint z.1 (d.chart.symm z.2.val)) = z.2.val
    rw [radialPoint_of_norm_one z.1 _ (coordinate_norm_eq_one d _ hd hc)]
    exact chart_coordinate d _ hd
  have hchart : ContinuousOn (chartMotion d) (closure (motionRegion d)) := by
    intro z hz
    have hd := closure_motionRegion d hz
    have htgt := disk_subset_chart_target d hd
    have hn := coordinate_ne_zero d z.2 hd
    have hco : ContinuousAt
        (fun w : unitInterval × ↥(punctured d) => d.chart.symm w.2.val) z :=
      ContinuousAt.comp
        (f := fun w : unitInterval × ↥(punctured d) => w.2.val) (x := z)
        (d.chart.continuousOn_symm.continuousAt
          (d.chart.open_target.mem_nhds htgt)) hp.continuousAt
    have ht : ContinuousAt (fun w : unitInterval × ↥(punctured d) => (w.1 : ℝ)) z :=
      continuous_subtype_val.continuousAt.comp continuous_fst.continuousAt
    have hnorm : ContinuousAt
        (fun w : unitInterval × ↥(punctured d) => normalize (d.chart.symm w.2.val)) z := by
      change ContinuousAt
        (fun w : unitInterval × ↥(punctured d) =>
          ‖d.chart.symm w.2.val‖⁻¹ • d.chart.symm w.2.val) z
      exact (hco.norm.inv₀ (norm_ne_zero_iff.mpr hn)).smul hco
    have hrad : ContinuousAt
        (fun w : unitInterval × ↥(punctured d) =>
          radialPoint w.1 (d.chart.symm w.2.val)) z :=
      (((continuousAt_const.sub ht).mul hco.norm).add ht).smul hnorm
    have hs : radialPoint z.1 (d.chart.symm z.2.val) ∈ d.chart.source :=
      unitDisk_source d (radialPoint_mem_closedBall z.1 _ hn
        (coordinate_norm_le_one d _ hd))
    exact (ContinuousAt.comp
      (f := fun w : unitInterval × ↥(punctured d) =>
        radialPoint w.1 (d.chart.symm w.2.val)) (x := z)
      (d.chart.continuousOn.continuousAt
        (d.chart.open_source.mem_nhds hs)) hrad).continuousWithinAt
  exact continuous_piecewise hfront hchart hp.continuousOn

theorem rawMotion_mem_punctured (d : ChartDisk S)
    (z : unitInterval × ↥(punctured d)) : rawMotion d z ∈ punctured d := by
  by_cases hz : z.2.val ∈ hole d
  · have hd := hole_subset_disk d hz
    have hn := coordinate_ne_zero d z.2 hd
    have hs : radialPoint z.1 (d.chart.symm z.2.val) ∈ d.chart.source :=
      unitDisk_source d (radialPoint_mem_closedBall z.1 _ hn
        (coordinate_norm_le_one d _ hd))
    have hzero : (0 : SurfaceDiskGoal.Plane) ∈ d.chart.source :=
      unitDisk_source d (by simp)
    change rawMotion d z ≠ d.chart 0
    simp only [rawMotion, Set.piecewise, motionRegion, Set.mem_setOf_eq, hz, if_true,
      chartMotion]
    intro he
    exact radialPoint_ne_zero z.1 _ hn (d.chart.injOn hs hzero he)
  · simpa [rawMotion, Set.piecewise, motionRegion, hz] using z.2.property

theorem rawMotion_zero (d : ChartDisk S) (x : ↥(punctured d)) :
    rawMotion d (0,x) = x.val := by
  by_cases hx : x.val ∈ hole d
  · simp [rawMotion, Set.piecewise, motionRegion, chartMotion, hx,
      chart_coordinate d x.val (hole_subset_disk d hx)]
  · simp [rawMotion, Set.piecewise, motionRegion, hx]

theorem rawMotion_fixed (d : ChartDisk S) (t : unitInterval)
    (x : ↥(punctured d)) (hx : x.val ∈ core d) : rawMotion d (t,x) = x.val := by
  have hn : x.val ∉ hole d := hx
  simp [rawMotion, Set.piecewise, motionRegion, hn]

theorem rawMotion_one_mem_core (d : ChartDisk S) (x : ↥(punctured d)) :
    rawMotion d (1,x) ∈ core d := by
  by_cases hx : x.val ∈ hole d
  · have hd := hole_subset_disk d hx
    have hn := coordinate_ne_zero d x hd
    have hr : d.chart (normalize (d.chart.symm x.val)) ∈ rim d := by
      refine ⟨normalize (d.chart.symm x.val), ?_, rfl⟩
      simpa only [Metric.mem_sphere, dist_eq_norm, sub_zero] using norm_normalize hn
    rw [← core_inter_disk d] at hr
    simpa [rawMotion, Set.piecewise, motionRegion, chartMotion, hx] using hr.1
  · simpa [rawMotion, Set.piecewise, motionRegion, core, hx] using hx

def punctureRetraction (d : ChartDisk S) : C(↥(punctured d), ↥(core d)) where
  toFun x := ⟨rawMotion d (1,x), rawMotion_one_mem_core d x⟩
  continuous_toFun :=
    ((rawMotion_continuous d).comp (continuous_const.prodMk continuous_id)).subtype_mk _

theorem punctureRetraction_coreToPunctured (d : ChartDisk S) :
    Function.LeftInverse (punctureRetraction d) (coreToPunctured d) := by
  intro x
  apply Subtype.ext
  exact rawMotion_fixed d 1 (coreToPunctured d x) x.property

def punctureHomotopy (d : ChartDisk S) :
    (ContinuousMap.id ↥(punctured d)).Homotopy
      ((coreToPunctured d).comp (punctureRetraction d)) where
  toFun z := ⟨rawMotion d z, rawMotion_mem_punctured d z⟩
  continuous_toFun := (rawMotion_continuous d).subtype_mk _
  map_zero_left x := Subtype.ext (rawMotion_zero d x)
  map_one_left x := rfl

theorem punctureHomotopy_fixed (d : ChartDisk S) (t : unitInterval)
    (x : ↥(core d)) :
    punctureHomotopy d (t,coreToPunctured d x) = coreToPunctured d x := by
  apply Subtype.ext
  exact rawMotion_fixed d t (coreToPunctured d x) x.property

/-- The forward map is definitionally the original inclusion. -/
def punctureHomotopyEquiv (d : ChartDisk S) : ↥(core d) ≃ₕ ↥(punctured d) where
  toFun := coreToPunctured d
  invFun := punctureRetraction d
  left_inv := by
    have he : (punctureRetraction d).comp (coreToPunctured d) =
        ContinuousMap.id ↥(core d) := by
      ext x
      exact congrArg Subtype.val (punctureRetraction_coreToPunctured d x)
    rw [he]
  right_inv := ⟨(punctureHomotopy d).symm⟩

end RauzyN4.ActualSurfacePunctureHomotopy
end
/- END SOURCE PART: puncture_work/ActualSurfacePunctureHomotopy.lean -/

/- BEGIN SOURCE PART: puncture_work/ActualSurfacePuncturePi1.lean -/

/-! The inclusion of the complete chart-disk complement into the actual
punctured surface is a based fundamental-group isomorphism.  Both maps use
the original points; no basepoint path or conjugation is chosen. -/
noncomputable section
open Set Topology
open scoped ContinuousMap
open DifferentialGeometry.Topology
namespace RauzyN4.ActualSurfacePuncturePi1
open SurfaceDiskGoal ActualSurfaceDiskGeometry ActualSurfacePunctureHomotopy
set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000

variable {S : Type} [TopologicalSpace S] [T2Space S] (d : ChartDisk S)

/-- The original inclusion of the point complement into the same surface. -/
def punctureInclusion : C(↥(punctured d), S) :=
  ⟨Subtype.val, continuous_subtype_val⟩

/-- The literal inclusion map on based loops, at an unchanged core point. -/
def corePuncturePi1Hom (a : ↥(core d)) :
    FundamentalGroup ↥(core d) a →*
      FundamentalGroup ↥(punctured d) (coreToPunctured d a) :=
  FundamentalGroup.map (coreToPunctured d) a

theorem corePuncturePi1_bijective (a : ↥(core d)) :
    Function.Bijective (corePuncturePi1Hom d a) := by
  have h := fundamentalGroup_mapOfEq_bijective_of_homotopyEquiv
    (punctureHomotopyEquiv d) a (coreToPunctured d a) rfl
  change Function.Bijective (FundamentalGroup.mapOfEq (coreToPunctured d)
    (rfl : coreToPunctured d a = coreToPunctured d a)) at h
  have heq : FundamentalGroup.mapOfEq (coreToPunctured d)
      (rfl : coreToPunctured d a = coreToPunctured d a) =
      FundamentalGroup.map (coreToPunctured d) a := by
    ext g
    rw [FundamentalGroup.mapOfEq_apply, Path.Homotopic.Quotient.cast_rfl_rfl]
    rfl
  rwa [heq] at h

/-- Its forward map is exactly the original continuous inclusion on loops. -/
def corePuncturePi1Equiv (a : ↥(core d)) :
    FundamentalGroup ↥(core d) a ≃*
      FundamentalGroup ↥(punctured d) (coreToPunctured d a) :=
  MulEquiv.ofBijective (corePuncturePi1Hom d a) (corePuncturePi1_bijective d a)

@[simp] theorem corePuncturePi1Equiv_apply (a : ↥(core d))
    (g : FundamentalGroup ↥(core d) a) :
    corePuncturePi1Equiv d a g = FundamentalGroup.map (coreToPunctured d) a g := rfl

/-- The target basepoint is the original surface point `a.val`. -/
def puncturePi1Hom (a : ↥(core d)) :
    FundamentalGroup ↥(punctured d) (coreToPunctured d a) →*
      FundamentalGroup S a.val :=
  FundamentalGroup.map (punctureInclusion d) (coreToPunctured d a)

theorem original_inclusion_factorization (a : ↥(core d)) :
    (puncturePi1Hom d a).comp (corePuncturePi1Hom d a) =
      FundamentalGroup.map (coreInclusion d) a := by
  ext g
  induction g using Path.Homotopic.Quotient.ind with
  | mk p => rfl

theorem original_inclusion_factorization_apply (a : ↥(core d))
    (g : FundamentalGroup ↥(core d) a) :
    puncturePi1Hom d a (corePuncturePi1Equiv d a g) =
      FundamentalGroup.map (coreInclusion d) a g :=
  DFunLike.congr_fun (original_inclusion_factorization d a) g

end RauzyN4.ActualSurfacePuncturePi1
end
/- END SOURCE PART: puncture_work/ActualSurfacePuncturePi1.lean -/

/- BEGIN SOURCE PART: puncture_work/ActualSurfacePunctureRelation.lean -/

/-! Remove the actual centre point, not a model disk.  The source is now the
genuine open punctured surface.  Its literal inclusion into the original
closed surface is surjective on pi1 and has exactly one geometric meridian
as normal relation.  Freeness and standard surface-word recognition are not
assumed or asserted. -/
noncomputable section
open Set Topology
open scoped ContinuousMap Manifold
open DifferentialGeometry.Topology
namespace RauzyN4.ActualSurfacePunctureRelation
open SurfaceDiskGoal ActualSurfaceDiskGeometry SurfaceDiskRelationGoal
open ActualSurfacePunctureHomotopy ActualSurfacePuncturePi1
set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000

variable {S : Type} [TopologicalSpace S] [T2Space S] (d : ChartDisk S)

/-- The image of the same parametrized rim, with the same original connector. -/
def punctureMeridian (a : ↥(core d)) (q : Path a (boundaryLoop d 0)) :
    FundamentalGroup ↥(punctured d) (coreToPunctured d a) :=
  corePuncturePi1Equiv d a (meridian d a q)

section Surface
variable [ChartedSpace SurfaceDiskGoal.Plane S] [PathConnectedSpace S]

theorem puncture_pi1_surjective (a : ↥(core d)) :
    Function.Surjective (puncturePi1Hom d a) := by
  intro g
  obtain ⟨h, hh⟩ := ActualSurfaceDiskRelation.actual_pi1_surjective d a g
  exact ⟨corePuncturePi1Equiv d a h,
    (original_inclusion_factorization_apply d a h).trans hh⟩

theorem puncture_kernel_exact (a : ↥(core d)) (q : Path a (boundaryLoop d 0)) :
    (puncturePi1Hom d a).ker = Subgroup.normalClosure {punctureMeridian d a q} := by
  have hmapker : (FundamentalGroup.map (coreInclusion d) a).ker.map
      (corePuncturePi1Hom d a) = (puncturePi1Hom d a).ker := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      change puncturePi1Hom d a (corePuncturePi1Hom d a x) = 1
      rw [show puncturePi1Hom d a (corePuncturePi1Hom d a x) =
        FundamentalGroup.map (coreInclusion d) a x from
          DFunLike.congr_fun (original_inclusion_factorization d a) x]
      exact hx
    · intro hy
      obtain ⟨x, rfl⟩ := (corePuncturePi1_bijective d a).2 y
      refine ⟨x, ?_, rfl⟩
      change FundamentalGroup.map (coreInclusion d) a x = 1
      have hx : puncturePi1Hom d a (corePuncturePi1Equiv d a x) = 1 := hy
      exact (original_inclusion_factorization_apply d a x).symm.trans hx
  rw [← hmapker, ActualSurfaceDiskRelation.actual_kernel_exact d a q,
    Subgroup.map_normalClosure _ _ (corePuncturePi1_bijective d a).2]
  simp only [image_singleton]
  rfl

theorem puncture_quotient_equivalence (a : ↥(core d))
    (q : Path a (boundaryLoop d 0)) :
    ∃ E : (FundamentalGroup ↥(punctured d) (coreToPunctured d a) ⧸
        Subgroup.normalClosure {punctureMeridian d a q}) ≃* FundamentalGroup S a.val,
      ∀ g, E (QuotientGroup.mk g) = puncturePi1Hom d a g := by
  let f := puncturePi1Hom d a
  let Q := QuotientGroup.quotientMulEquivOfEq (puncture_kernel_exact d a q).symm
  let E := QuotientGroup.quotientKerEquivOfSurjective f (puncture_pi1_surjective d a)
  refine ⟨Q.trans E, ?_⟩
  intro g
  rfl

/-- The unique actual extension criterion for every target group. -/
theorem puncture_descends_iff_kills_meridian (a : ↥(core d))
    (q : Path a (boundaryLoop d 0)) {G : Type*} [Group G]
    (rho : FundamentalGroup ↥(punctured d) (coreToPunctured d a) →* G) :
    (∃! phi : FundamentalGroup S a.val →* G,
      phi.comp (puncturePi1Hom d a) = rho) ↔ rho (punctureMeridian d a q) = 1 := by
  let f := puncturePi1Hom d a
  have hf := puncture_pi1_surjective d a
  have hk := puncture_kernel_exact d a q
  constructor
  · rintro ⟨phi, hphi, _⟩
    have hm : f (punctureMeridian d a q) = 1 := by
      change punctureMeridian d a q ∈ f.ker
      rw [hk]
      exact Subgroup.subset_normalClosure (mem_singleton _)
    have hv := DFunLike.congr_fun hphi (punctureMeridian d a q)
    change phi (f (punctureMeridian d a q)) = _ at hv
    rw [hm] at hv
    exact hv.symm.trans (map_one phi)
  · intro hkill
    have hker : f.ker ≤ rho.ker := by
      rw [hk]
      apply Subgroup.normalClosure_le_normal
      rintro x rfl
      exact hkill
    let phi := f.liftOfSurjective hf ⟨rho, hker⟩
    have hp (g : FundamentalGroup ↥(punctured d) (coreToPunctured d a)) :
        phi (f g) = rho g :=
      f.liftOfRightInverse_comp_apply (Function.surjInv hf)
        (Function.rightInverse_surjInv hf) ⟨rho, hker⟩ g
    refine ⟨phi, MonoidHom.ext hp, ?_⟩
    intro psi hpsi
    apply MonoidHom.ext
    intro y
    obtain ⟨g, rfl⟩ := hf y
    exact (DFunLike.congr_fun hpsi g).trans (hp g).symm

theorem puncture_connector_independent_relation (a : ↥(core d))
    (q q' : Path a (boundaryLoop d 0)) :
    Subgroup.normalClosure {punctureMeridian d a q} =
      Subgroup.normalClosure {punctureMeridian d a q'} :=
  (puncture_kernel_exact d a q).symm.trans (puncture_kernel_exact d a q')

end Surface

theorem original_frozen_goal : PuncturePi1Goal.FrozenActualPuncturePi1Goal := by
  intro S _ _ _ _ d a q
  exact ⟨corePuncturePi1_bijective d a, puncture_pi1_surjective d a,
    puncture_kernel_exact d a q, puncture_quotient_equivalence d a q⟩

/-- Every basepoint of the original compact surface is retained. The actual
puncture and chart disk are produced away from it, internally. -/
theorem original_based_puncture_quotient
    (S : Type) [TopologicalSpace S] [T2Space S]
    [ChartedSpace SurfaceDiskGoal.Plane S] [CompactSpace S] [PathConnectedSpace S]
    (b : S) :
    ∃ (d : ChartDisk S) (hb : b ∈ core d),
      ∃ q : Path (⟨b,hb⟩ : ↥(core d)) (boundaryLoop d 0),
        ∃ E : (FundamentalGroup ↥(punctured d) (coreToPunctured d ⟨b,hb⟩) ⧸
            Subgroup.normalClosure {punctureMeridian d ⟨b,hb⟩ q}) ≃* FundamentalGroup S b,
          ∀ g, E (QuotientGroup.mk g) = puncturePi1Hom d ⟨b,hb⟩ g := by
  obtain ⟨d, hb, _, hpc, _, _, _⟩ := ActualSurfaceOneRelation.original_frozen_goal S b
  letI : PathConnectedSpace ↥(core d) := isPathConnected_iff_pathConnectedSpace.mp hpc
  let q : Path (⟨b,hb⟩ : ↥(core d)) (boundaryLoop d 0) :=
    PathConnectedSpace.somePath _ _
  obtain ⟨E, hE⟩ := puncture_quotient_equivalence d ⟨b,hb⟩ q
  exact ⟨d, hb, q, E, hE⟩

end RauzyN4.ActualSurfacePunctureRelation
end
/- END SOURCE PART: puncture_work/ActualSurfacePunctureRelation.lean -/

/- BEGIN SOURCE PART: puncture_work/ActualPuncturedSurfaceGeometry.lean -/

/-! The point complement is an actual open, path-connected, noncompact
surface domain.  Noncompactness is derived from the original chart and
Hausdorffness, not postulated from a model-surface classification. -/
noncomputable section
open Set Topology
open scoped ContinuousMap
open DifferentialGeometry.Topology
namespace RauzyN4.ActualPuncturedSurfaceGeometry
open SurfaceDiskGoal ActualSurfaceDiskGeometry ActualSurfacePunctureHomotopy
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 3000000

variable {S : Type} [TopologicalSpace S] [T2Space S] (d : ChartDisk S)

theorem punctured_isOpen : IsOpen (punctured d) := isOpen_compl_singleton

def puncturedOpen : TopologicalSpace.Opens S := ⟨punctured d, punctured_isOpen d⟩

/-- Restrict the original plane charts to the actual open point complement.
This is data that can be installed as the charted-space instance in a later
noncompact-surface theorem; no model homeomorphism is supplied. -/
@[instance_reducible] def puncturedAtlas [ChartedSpace SurfaceDiskGoal.Plane S] :
    ChartedSpace SurfaceDiskGoal.Plane ↥(punctured d) := by
  exact inferInstanceAs (ChartedSpace SurfaceDiskGoal.Plane (puncturedOpen d))

theorem punctured_pathConnected [ChartedSpace SurfaceDiskGoal.Plane S]
    [PathConnectedSpace S] : IsPathConnected (punctured d) := by
  letI : PathConnectedSpace ↥(core d) :=
    isPathConnected_iff_pathConnectedSpace.mp (core_pathConnected d)
  letI : PathConnectedSpace ↥(punctured d) :=
    pathConnectedSpace_of_homotopyEquiv (punctureHomotopyEquiv d)
  exact isPathConnected_iff_pathConnectedSpace.mpr inferInstance

/-- No global compactness or manifold structure is needed for this local
obstruction: the supplied two-dimensional chart already makes its centre
nonisolated. -/
theorem punctured_not_isCompact : ¬ IsCompact (punctured d) := by
  intro hc
  have hopen : IsOpen ({d.chart 0} : Set S) := by
    simpa only [punctured, compl_compl] using hc.isClosed.isOpen_compl
  have hzero : (0 : SurfaceDiskGoal.Plane) ∈ d.chart.source :=
    unitDisk_source d (by simp)
  have hset : d.chart.source ∩ d.chart ⁻¹' ({d.chart 0} : Set S) =
      ({0} : Set SurfaceDiskGoal.Plane) := by
    ext v
    constructor
    · rintro ⟨hv, he⟩
      change d.chart v = d.chart 0 at he
      exact d.chart.injOn hv hzero he
    · intro hv
      have he : v = 0 := hv
      subst v
      exact ⟨hzero, rfl⟩
  have hoplane : IsOpen ({0} : Set SurfaceDiskGoal.Plane) := by
    rw [← hset]
    exact d.chart.isOpen_inter_preimage hopen
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hoplane 0 (mem_singleton 0)
  obtain ⟨v, hv⟩ := exists_norm_eq SurfaceDiskGoal.Plane (half_pos hr).le
  have hvball : v ∈ Metric.ball (0 : SurfaceDiskGoal.Plane) r := by
    rw [Metric.mem_ball, dist_eq_norm, sub_zero, hv]
    linarith
  have hvzero : v = 0 := hball hvball
  rw [hvzero, norm_zero] at hv
  linarith

end RauzyN4.ActualPuncturedSurfaceGeometry
end
/- END SOURCE PART: puncture_work/ActualPuncturedSurfaceGeometry.lean -/

/- BEGIN SOURCE PART: puncture_work/CompletionSurfacePuncture.lean -/

/-! Apply the actual point-removal homotopy and meridian relation to every
literal component of the supplied completion boundary.  Completion existence
remains an explicit external obligation, not a consequence asserted here. -/
noncomputable section
open Set Topology
open scoped ContinuousMap Manifold
open DifferentialGeometry.Topology
namespace RauzyN4.CompletionSurfacePuncture
open CompletionGluing CompletionBoundaryCharts CompletionBoundaryDecompositionGoal
open ActualCompletionBoundaryComponents SurfaceDiskGoal SurfaceDiskRelationGoal
open ActualSurfacePunctureHomotopy ActualSurfacePuncturePi1
open ActualSurfacePunctureRelation ActualPuncturedSurfaceGeometry
set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000

/-- A concrete inherited plane atlas on the same punctured component. -/
@[instance_reducible] def actual_component_puncturedAtlas
    {X : Type} [TopologicalSpace X] (c : Completion X)
    (bc : BoundaryCharts halfInterior c) (i : ComponentIndex c)
    (d : ChartDisk ↥(componentSet c i)) :
    ChartedSpace SurfaceDiskGoal.Plane ↥(punctured d) := by
  letI := componentAtlas c bc i
  exact puncturedAtlas d

/-- Every literal boundary component and every original basepoint, unchanged. -/
theorem actual_component_based_puncture_quotient
    {X : Type} [TopologicalSpace X] (c : Completion X)
    (bc : BoundaryCharts halfInterior c) (i : ComponentIndex c)
    (b : ↥(componentSet c i)) :
    ∃ (d : ChartDisk ↥(componentSet c i)) (hb : b ∈ core d),
      ∃ q : Path (⟨b,hb⟩ : ↥(core d)) (boundaryLoop d 0),
        ∃ E : (FundamentalGroup ↥(punctured d) (coreToPunctured d ⟨b,hb⟩) ⧸
            Subgroup.normalClosure {punctureMeridian d ⟨b,hb⟩ q}) ≃*
            FundamentalGroup ↥(componentSet c i) b,
          ∀ g, E (QuotientGroup.mk g) = puncturePi1Hom d ⟨b,hb⟩ g := by
  letI := componentAtlas c bc i
  have h := component_surface c bc i
  letI := h.2.1
  letI := h.2.2.2
  exact original_based_puncture_quotient ↥(componentSet c i) b

/-- The produced carrier is genuinely open and noncompact; its full compact
disk complement is retained and strongly deformation retracts it. -/
theorem actual_component_puncture_geometry
    {X : Type} [TopologicalSpace X] (c : Completion X)
    (bc : BoundaryCharts halfInterior c) (i : ComponentIndex c)
    (d : ChartDisk ↥(componentSet c i)) :
    IsOpen (punctured d) ∧ IsPathConnected (punctured d) ∧
      ¬ IsCompact (punctured d) ∧ IsCompact (core d) ∧
      Nonempty (↥(core d) ≃ₕ ↥(punctured d)) := by
  letI := componentAtlas c bc i
  have h := component_surface c bc i
  letI := h.2.1
  letI := h.2.2.2
  exact ⟨punctured_isOpen d, punctured_pathConnected d, punctured_not_isCompact d,
    ActualSurfaceDiskGeometry.core_compact d, ⟨punctureHomotopyEquiv d⟩⟩

end RauzyN4.CompletionSurfacePuncture
end
/- END SOURCE PART: puncture_work/CompletionSurfacePuncture.lean -/

/- BEGIN SOURCE PART: terminal_work/CapComplementPartition.lean -/

/-! Exact conservation of the ACTUAL complementary path components under a
cap cut.  This constructs the component bijection before taking cardinalities.
No compactification, surface classification, or end identification is assumed. -/
noncomputable section
open Set Topology
open scoped Classical
open DifferentialGeometry.Topology
namespace RauzyN4.CapComplementPartition
open ComplementRank TuckerCompactSurgery R148ActualFinitePairPathComponents
open R148ActualSphereCompactification SphericalCoreDomains FiniteCapDecomposition
set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 8000000

section Partition
variable {X : Type*} [TopologicalSpace X]
    {A B T : Set X} (hAT : A ⊆ T) (hBT : B ⊆ T)
    (hAsat : ∀ x ∈ A, pathComponentIn T x ⊆ A)
    (hBsat : ∀ x ∈ B, pathComponentIn T x ⊆ B)
    (hdisjoint : Disjoint A B) (hcover : A ∪ B = T)

/-- Both branches are mapped by the unchanged literal subset inclusion. -/
def componentSumMap :
    ZerothHomotopy ↥A ⊕ ZerothHomotopy ↥B → ZerothHomotopy ↥T :=
  Sum.elim (componentInclusion hAT) (componentInclusion hBT)

include hAsat hdisjoint in
private theorem different_branches (u : ZerothHomotopy ↥A)
    (v : ZerothHomotopy ↥B) :
    componentInclusion hAT u ≠ componentInclusion hBT v := by
  obtain ⟨x,rfl⟩ := ZerothHomotopy.mk_surjective u
  obtain ⟨y,rfl⟩ := ZerothHomotopy.mk_surjective v
  intro hxy
  have hp : Joined (⟨x.val,hAT x.property⟩ : ↥T)
      ⟨y.val,hBT y.property⟩ :=
    (zerothHomotopy_mk_eq_iff_joined _ _).mp hxy
  have hyA : y.val ∈ A := hAsat x.val x.property
    ((joinedIn_iff_joined (hAT x.property) (hBT y.property)).mpr hp)
  exact Set.disjoint_left.mp hdisjoint hyA y.property

include hAsat hBsat hdisjoint in
theorem componentSumMap_injective :
    Function.Injective (componentSumMap hAT hBT) := by
  intro u v huv
  cases u with
  | inl u =>
    cases v with
    | inl v =>
      exact congrArg Sum.inl (componentInclusion_injective hAT hAsat huv)
    | inr v =>
      exact False.elim (different_branches hAT hBT hAsat hdisjoint u v huv)
  | inr u =>
    cases v with
    | inl v =>
      exact False.elim (different_branches hAT hBT hAsat hdisjoint v u huv.symm)
    | inr v =>
      exact congrArg Sum.inr (componentInclusion_injective hBT hBsat huv)

include hcover in
theorem componentSumMap_surjective :
    Function.Surjective (componentSumMap hAT hBT) := by
  intro u
  obtain ⟨x,rfl⟩ := ZerothHomotopy.mk_surjective u
  have hx : x.val ∈ A ∪ B := hcover.symm.subset x.property
  rcases hx with hxA | hxB
  · exact ⟨Sum.inl (ZerothHomotopy.mk (⟨x.val,hxA⟩ : ↥A)),rfl⟩
  · exact ⟨Sum.inr (ZerothHomotopy.mk (⟨x.val,hxB⟩ : ↥B)),rfl⟩

/-- The exact path-component partition is valid without a finiteness input. -/
def componentPartitionEquiv :
    ZerothHomotopy ↥A ⊕ ZerothHomotopy ↥B ≃ ZerothHomotopy ↥T :=
  Equiv.ofBijective (componentSumMap hAT hBT)
    ⟨componentSumMap_injective hAT hBT hAsat hBsat hdisjoint,
      componentSumMap_surjective hAT hBT hcover⟩

@[simp] theorem componentPartitionEquiv_inl (u : ZerothHomotopy ↥A) :
    componentPartitionEquiv hAT hBT hAsat hBsat hdisjoint hcover (Sum.inl u) =
      componentInclusion hAT u := rfl

@[simp] theorem componentPartitionEquiv_inr (v : ZerothHomotopy ↥B) :
    componentPartitionEquiv hAT hBT hAsat hBsat hdisjoint hcover (Sum.inr v) =
      componentInclusion hBT v := rfl

include hAT hBT hAsat hBsat hdisjoint hcover in
theorem component_rank_add [Finite (ZerothHomotopy ↥T)] :
    Nat.card (ZerothHomotopy ↥A) + Nat.card (ZerothHomotopy ↥B) =
      Nat.card (ZerothHomotopy ↥T) := by
  letI : Finite (ZerothHomotopy ↥A) :=
    Finite.of_injective (componentInclusion hAT) (componentInclusion_injective hAT hAsat)
  letI : Finite (ZerothHomotopy ↥B) :=
    Finite.of_injective (componentInclusion hBT) (componentInclusion_injective hBT hBsat)
  have he := Nat.card_congr (componentPartitionEquiv hAT hBT hAsat hBsat hdisjoint hcover)
  simpa only [Nat.card_sum] using he

end Partition

section ClosedCap
variable {X : Type*} [TopologicalSpace X]
    (O D : Set X) (hD : IsClosed D) (hfr : frontier D ⊆ O)

include hD hfr in
theorem left_complement_saturated :
    ∀ x ∈ (O ∪ D)ᶜ, pathComponentIn Oᶜ x ⊆ (O ∪ D)ᶜ := by
  intro x hx y hy
  have hx' : x ∈ Oᶜ \ D := ⟨fun h => hx (Or.inl h),fun h => hx (Or.inr h)⟩
  have havoid : Oᶜ ⊆ Oᶜ \ frontier D :=
    fun z hz => ⟨hz,fun hf => hz (hfr hf)⟩
  have h := outside_saturated Oᶜ D hD x hx' (hy.mono havoid)
  exact fun hyUnion => hyUnion.elim h.1 h.2

include hD hfr in
theorem right_complement_saturated :
    ∀ x ∈ (O ∪ Dᶜ)ᶜ, pathComponentIn Oᶜ x ⊆ (O ∪ Dᶜ)ᶜ := by
  intro x hx y hy
  have hxO : x ∈ Oᶜ := fun h => hx (Or.inl h)
  have hxD : x ∈ D := by
    by_contra hn
    exact hx (Or.inr hn)
  have hyO : y ∈ Oᶜ := pathComponentIn_subset hy
  have hyD : y ∈ D := by
    by_contra hn
    have havoid : Oᶜ ⊆ Oᶜ \ frontier D :=
      fun z hz => ⟨hz,fun hf => hz (hfr hf)⟩
    have h := outside_saturated Oᶜ D hD y ⟨hyO,hn⟩ (hy.symm.mono havoid)
    exact h.2 hxD
  intro hu
  rcases hu with hyO' | hynD
  · exact hyO hyO'
  · exact hynD hyD

/-- Actual cap complements split the entire old complement, including all
path components.  The functions are the literal ambient inclusions. -/
def twoCapsComponentEquiv :
    ZerothHomotopy ↥((O ∪ D)ᶜ) ⊕ ZerothHomotopy ↥((O ∪ Dᶜ)ᶜ) ≃
      ZerothHomotopy ↥(Oᶜ) :=
  componentPartitionEquiv
    (show (O ∪ D)ᶜ ⊆ Oᶜ from fun _ hx h => hx (Or.inl h))
    (show (O ∪ Dᶜ)ᶜ ⊆ Oᶜ from fun _ hx h => hx (Or.inl h))
    (left_complement_saturated O D hD hfr)
    (right_complement_saturated O D hD hfr)
    (by
      apply Set.disjoint_left.mpr
      intro x hxL hxR
      have hnD : x ∉ D := fun hxD => hxL (Or.inr hxD)
      exact hxR (Or.inr hnD))
    (by ext x; simp only [Set.mem_union,Set.mem_compl_iff]; tauto)

include hD hfr in
theorem two_caps_rank_add [Finite (ZerothHomotopy ↥(Oᶜ))] :
    Nat.card (ZerothHomotopy ↥((O ∪ D)ᶜ)) +
        Nat.card (ZerothHomotopy ↥((O ∪ Dᶜ)ᶜ)) =
      Nat.card (ZerothHomotopy ↥(Oᶜ)) := by
  let hL : (O ∪ D)ᶜ ⊆ Oᶜ := fun _ hx h => hx (Or.inl h)
  let hR : (O ∪ Dᶜ)ᶜ ⊆ Oᶜ := fun _ hx h => hx (Or.inl h)
  letI : Finite (ZerothHomotopy ↥((O ∪ D)ᶜ)) :=
    Finite.of_injective (componentInclusion hL)
      (componentInclusion_injective hL (left_complement_saturated O D hD hfr))
  letI : Finite (ZerothHomotopy ↥((O ∪ Dᶜ)ᶜ)) :=
    Finite.of_injective (componentInclusion hR)
      (componentInclusion_injective hR (right_complement_saturated O D hD hfr))
  have he := Nat.card_congr (twoCapsComponentEquiv O D hD hfr)
  simpa only [Nat.card_sum] using he

end ClosedCap

/-- The map is specialized to the actual geometric ball stored by CapCut. -/
def actualCapComponentEquiv {O : Set SphereThree} (c : CapCut O) :
    ZerothHomotopy ↥(c.leftᶜ) ⊕ ZerothHomotopy ↥(c.rightᶜ) ≃
      ZerothHomotopy ↥(Oᶜ) :=
  twoCapsComponentEquiv O (chartMap c.pole '' c.ball)
    (c.compact_ball.image (chartMap c.pole).continuous).isClosed
    (chart_cap_frontier O c.pole c.pole_outside c.ball c.compact_ball c.frontier_in_domain)

theorem actual_cap_rank_add {O : Set SphereThree} (c : CapCut O)
    (hO : ControlledDomain O) :
    complementRank c.left + complementRank c.right = complementRank O := by
  letI := hO.finite_complement
  exact two_caps_rank_add O (chartMap c.pole '' c.ball)
    (c.compact_ball.image (chartMap c.pole).continuous).isClosed
    (chart_cap_frontier O c.pole c.pole_outside c.ball c.compact_ball c.frontier_in_domain)

end RauzyN4.CapComplementPartition
end
/- END SOURCE PART: terminal_work/CapComplementPartition.lean -/

/- BEGIN SOURCE PART: terminal_work/CapTreeGlobalBudget.lean -/

/-! A global, sharp budget for the ENTIRE actual cap tree, not a bound on
one chosen branch.  Complementary path-component rank is conserved exactly.
This does not assert that any terminal leaf is compactifiable. -/
noncomputable section
open Set Topology
open scoped Classical
open DifferentialGeometry.Topology
namespace RauzyN4.CapTreeGlobalBudget
open R148ActualSphereCompactification SphericalCoreDomains FiniteCapDecomposition
open CapComplementPartition
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000

/-- The whole binary tree of actual complementary path-component spaces.
Each leaf contributes its entire original complementary component space. -/
def ComplementLeaves {O : Set SphereThree} (t : CapTree O) : Type := by
  induction t with
  | leaf U hU hn => exact ZerothHomotopy ↥(Uᶜ)
  | node hU c l r hl hr => exact hl ⊕ hr

/-- Every original complementary path component has exactly one descendant
in exactly one leaf.  No leaf is deleted and no new component is inserted. -/
def originalComponentEquiv {O : Set SphereThree} (t : CapTree O) :
    ComplementLeaves t ≃ ZerothHomotopy ↥(Oᶜ) := by
  induction t with
  | leaf U hU hn => exact Equiv.refl _
  | @node U hU c l r hl hr =>
    exact (Equiv.sumCongr hl hr).trans (actualCapComponentEquiv c)

theorem originalComponentEquiv_bijective {O : Set SphereThree} (t : CapTree O) :
    Function.Bijective (originalComponentEquiv t) :=
  (originalComponentEquiv t).bijective

def cutCount {O : Set SphereThree} (t : CapTree O) : ℕ := by
  induction t with
  | leaf U hU hn => exact 0
  | node hU c l r hl hr => exact hl + hr + 1

/-- A sum over literal leaves, retaining repeated list occurrences if any. -/
def leafRank {O : Set SphereThree} (t : CapTree O) : ℕ := by
  induction t with
  | leaf U hU hn => exact complementRank U
  | node hU c l r hl hr => exact hl + hr

theorem cutCount_add_one_eq_leaves_length {O : Set SphereThree} (t : CapTree O) :
    cutCount t + 1 = t.leaves.length := by
  induction t with
  | leaf U hU hn => simp only [cutCount,CapTree.leaves,List.length_singleton]
  | @node U hU c l r hl hr =>
    change cutCount l + cutCount r + 1 + 1 = (l.leaves ++ r.leaves).length
    rw [List.length_append]
    omega

theorem leafRank_eq_original_rank {O : Set SphereThree} (t : CapTree O) :
    leafRank t = complementRank O := by
  induction t with
  | leaf U hU hn => rfl
  | @node U hU c l r hl hr =>
    change leafRank l + leafRank r = complementRank U
    rw [hl,hr]
    exact actual_cap_rank_add c hU

theorem leafRank_eq_sum {O : Set SphereThree} (t : CapTree O) :
    leafRank t = (t.leaves.map complementRank).sum := by
  induction t with
  | leaf U hU hn => simp only [leafRank,CapTree.leaves,List.map_singleton,List.sum_singleton]
  | @node U hU c l r hl hr =>
    change leafRank l + leafRank r = ((l.leaves ++ r.leaves).map complementRank).sum
    rw [List.map_append,List.sum_append,hl,hr]

/-- Exact conservation over every terminal branch of the actual tree. -/
theorem sum_leaf_complement_ranks {O : Set SphereThree} (t : CapTree O) :
    (t.leaves.map complementRank).sum = complementRank O := by
  rw [← leafRank_eq_sum,leafRank_eq_original_rank]

theorem complementRank_pos {O : Set SphereThree} (hO : ControlledDomain O)
    (hp : Oᶜ.Nonempty) : 0 < complementRank O := by
  letI := hO.finite_complement
  obtain ⟨x,hx⟩ := hp
  letI : Nonempty (ZerothHomotopy ↥(Oᶜ)) :=
    ⟨ZerothHomotopy.mk (⟨x,hx⟩ : ↥(Oᶜ))⟩
  exact Nat.card_pos

/-- Nonempty actual leaf complements each use at least one original
complementary path component. -/
theorem leaves_length_le_original_rank {O : Set SphereThree}
    (t : CapTree O) (hp : Oᶜ.Nonempty) :
    t.leaves.length ≤ complementRank O := by
  induction t with
  | leaf U hU hn =>
    have hpos := complementRank_pos hU hp
    change 1 ≤ complementRank U
    omega
  | @node U hU c l r hl hr =>
    have hL := hl c.children_proper.1
    have hR := hr c.children_proper.2
    have hsum := actual_cap_rank_add c hU
    change (l.leaves ++ r.leaves).length ≤ complementRank U
    rw [List.length_append]
    omega

/-- Counts EVERY geometric cut in both branches of every node. -/
theorem cutCount_add_one_le_original_rank {O : Set SphereThree}
    (t : CapTree O) (hp : Oᶜ.Nonempty) :
    cutCount t + 1 ≤ complementRank O := by
  rw [cutCount_add_one_eq_leaves_length]
  exact leaves_length_le_original_rank t hp

theorem cutCount_le_original_rank_sub_one {O : Set SphereThree}
    (t : CapTree O) (hp : Oᶜ.Nonempty) :
    cutCount t ≤ complementRank O - 1 := by
  have h := cutCount_add_one_le_original_rank t hp
  omega

/-- Exact deficit identity: extra complementary components inside leaves are
the unused part of the global cut budget. -/
def residualBudget {O : Set SphereThree} (t : CapTree O) : ℕ :=
  (t.leaves.map (fun U => complementRank U - 1)).sum

theorem cutCount_add_residualBudget {O : Set SphereThree}
    (t : CapTree O) (hp : Oᶜ.Nonempty) :
    cutCount t + 1 + residualBudget t = complementRank O := by
  induction t with
  | leaf U hU hn =>
    have hpos := complementRank_pos hU hp
    simp only [cutCount,residualBudget,CapTree.leaves,List.map_singleton,List.sum_singleton]
    omega
  | @node U hU c l r hl hr =>
    have hL := hl c.children_proper.1
    have hR := hr c.children_proper.2
    have hsum := actual_cap_rank_add c hU
    change cutCount l + cutCount r + 1 + 1 +
      ((l.leaves ++ r.leaves).map (fun V => complementRank V - 1)).sum = _
    rw [List.map_append,List.sum_append]
    change cutCount l + cutCount r + 1 + 1 + (residualBudget l + residualBudget r) = _
    omega

end RauzyN4.CapTreeGlobalBudget
end
/- END SOURCE PART: terminal_work/CapTreeGlobalBudget.lean -/

/- BEGIN SOURCE PART: terminal_work/CapTreeLeafProvenance.lean -/

/-! Literal geometric provenance for the exact cap-tree component partition.
All leaf complements are disjoint, their union is the old complement, the
leaf list has no repetitions, and the component equivalence uses precisely
the original subset inclusions. -/
noncomputable section
open Set Topology
open scoped Classical
open DifferentialGeometry.Topology
namespace RauzyN4.CapTreeLeafProvenance
open ComplementRank CapComplementPartition CapTreeGlobalBudget
open R148ActualSphereCompactification SphericalCoreDomains FiniteCapDecomposition
set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 8000000

theorem left_complement_subset {O : Set SphereThree} (c : CapCut O) :
    c.leftᶜ ⊆ Oᶜ := fun _ hx h => hx (Or.inl h)

theorem right_complement_subset {O : Set SphereThree} (c : CapCut O) :
    c.rightᶜ ⊆ Oᶜ := fun _ hx h => hx (Or.inl h)

theorem cap_complements_disjoint {O : Set SphereThree} (c : CapCut O) :
    Disjoint c.leftᶜ c.rightᶜ := by
  apply Set.disjoint_left.mpr
  intro x hxL hxR
  have hnD : x ∉ chartMap c.pole '' c.ball := fun h => hxL (Or.inr h)
  exact hxR (Or.inr hnD)

/-- Every descendant is an actual enlargement of the root domain. -/
theorem leaf_complement_subset {O : Set SphereThree} (t : CapTree O)
    (V : Set SphereThree) (hV : V ∈ t.leaves) : Vᶜ ⊆ Oᶜ := by
  induction t generalizing V with
  | leaf U hU hn =>
    have he : V = U := by simpa only [CapTree.leaves,List.mem_singleton] using hV
    subst V
    exact Set.Subset.rfl
  | @node U hU c l r hl hr =>
    rcases List.mem_append.mp hV with hV | hV
    · exact (hl V hV).trans (left_complement_subset c)
    · exact (hr V hV).trans (right_complement_subset c)

/-- Pairwise refers to occurrences in the entire actual leaf list. -/
theorem leaf_complements_pairwise {O : Set SphereThree} (t : CapTree O) :
    t.leaves.Pairwise (fun V W => Disjoint Vᶜ Wᶜ) := by
  induction t with
  | leaf U hU hn => exact List.pairwise_singleton _ _
  | @node U hU c l r hl hr =>
    change (l.leaves ++ r.leaves).Pairwise _
    apply List.pairwise_append.mpr
    refine ⟨hl,hr,?_⟩
    intro V hV W hW
    exact (cap_complements_disjoint c).mono
      (leaf_complement_subset l V hV) (leaf_complement_subset r W hW)

/-- No root-complement point is lost in any branch of the cut tree. -/
theorem exists_leaf_avoiding {O : Set SphereThree} (t : CapTree O)
    {x : SphereThree} (hx : x ∉ O) : ∃ V ∈ t.leaves, x ∉ V := by
  induction t with
  | leaf U hU hn => exact ⟨U,by simp only [CapTree.leaves,List.mem_singleton],hx⟩
  | @node U hU c l r hl hr =>
    by_cases hxD : x ∈ chartMap c.pole '' c.ball
    · have hxR : x ∉ c.right := by
        intro h
        rcases h with hxU | hxnD
        · exact hx hxU
        · exact hxnD hxD
      obtain ⟨V,hV,hxV⟩ := hr hxR
      exact ⟨V,List.mem_append.mpr (Or.inr hV),hxV⟩
    · have hxL : x ∉ c.left := fun h => h.elim hx hxD
      obtain ⟨V,hV,hxV⟩ := hl hxL
      exact ⟨V,List.mem_append.mpr (Or.inl hV),hxV⟩

/-- The finite family is a literal subset partition, before quotienting
points into path components. -/
theorem leaf_complements_cover {O : Set SphereThree} (t : CapTree O) :
    (⋃ V ∈ t.leaves, Vᶜ) = Oᶜ := by
  ext x
  simp only [Set.mem_iUnion]
  constructor
  · rintro ⟨V,hV,hxV⟩
    exact leaf_complement_subset t V hV hxV
  · intro hx
    obtain ⟨V,hV,hxV⟩ := exists_leaf_avoiding t hx
    exact ⟨V,hV,hxV⟩

/-- Distinct list occurrences cannot describe the same leaf domain.
At every node both child complements are nonempty, including all descendants. -/
theorem leaves_nodup {O : Set SphereThree} (t : CapTree O) : t.leaves.Nodup := by
  induction t with
  | leaf U hU hn => simp only [CapTree.leaves,List.nodup_singleton]
  | @node U hU c l r hl hr =>
    change (l.leaves ++ r.leaves).Nodup
    apply List.nodup_append.mpr
    refine ⟨hl,hr,?_⟩
    intro V hV W hW he
    obtain ⟨x,hxV⟩ := l.leaf_proper c.children_proper.1 V hV
    have hxW : x ∈ Wᶜ := he ▸ hxV
    exact Set.disjoint_left.mp (cap_complements_disjoint c)
      (leaf_complement_subset l V hV hxV) (leaf_complement_subset r W hW hxW)

/-- A component inclusion composes as the literal original subset inclusion. -/
theorem componentInclusion_comp {X : Type*} [TopologicalSpace X]
    {A B C : Set X} (hAB : A ⊆ B) (hBC : B ⊆ C)
    (u : ZerothHomotopy ↥A) :
    componentInclusion hBC (componentInclusion hAB u) =
      componentInclusion (hAB.trans hBC) u := by
  obtain ⟨x,rfl⟩ := ZerothHomotopy.mk_surjective u
  rfl

@[simp] theorem actualCapComponentEquiv_inl {O : Set SphereThree} (c : CapCut O)
    (u : ZerothHomotopy ↥(c.leftᶜ)) :
    actualCapComponentEquiv c (Sum.inl u) =
      componentInclusion (left_complement_subset c) u := rfl

@[simp] theorem actualCapComponentEquiv_inr {O : Set SphereThree} (c : CapCut O)
    (u : ZerothHomotopy ↥(c.rightᶜ)) :
    actualCapComponentEquiv c (Sum.inr u) =
      componentInclusion (right_complement_subset c) u := rfl

@[simp] theorem originalComponentEquiv_leaf {O : Set SphereThree}
    (hO : ControlledDomain O) (hn : ¬ Nonempty (CapCut O))
    (u : ZerothHomotopy ↥(Oᶜ)) :
    originalComponentEquiv (CapTree.leaf O hO hn) u = u := rfl

@[simp] theorem originalComponentEquiv_node_inl {O : Set SphereThree}
    (hO : ControlledDomain O) (c : CapCut O)
    (l : CapTree c.left) (r : CapTree c.right) (u : ComplementLeaves l) :
    originalComponentEquiv (CapTree.node hO c l r) (Sum.inl u) =
      componentInclusion (left_complement_subset c) (originalComponentEquiv l u) := rfl

@[simp] theorem originalComponentEquiv_node_inr {O : Set SphereThree}
    (hO : ControlledDomain O) (c : CapCut O)
    (l : CapTree c.left) (r : CapTree c.right) (u : ComplementLeaves r) :
    originalComponentEquiv (CapTree.node hO c l r) (Sum.inr u) =
      componentInclusion (right_complement_subset c) (originalComponentEquiv r u) := rfl

/-- Place an actual leaf component in the unique location of the component
tree corresponding to its literal original inclusion. Branch lemmas below
verify that this definition uses the actual left/right route. -/
def leafComponentMap {O : Set SphereThree} (t : CapTree O)
    (V : Set SphereThree) (hV : V ∈ t.leaves)
    (u : ZerothHomotopy ↥(Vᶜ)) : ComplementLeaves t :=
  (originalComponentEquiv t).symm (componentInclusion (leaf_complement_subset t V hV) u)

@[simp] theorem originalComponentEquiv_leafComponentMap {O : Set SphereThree}
    (t : CapTree O) (V : Set SphereThree) (hV : V ∈ t.leaves)
    (u : ZerothHomotopy ↥(Vᶜ)) :
    originalComponentEquiv t (leafComponentMap t V hV u) =
      componentInclusion (leaf_complement_subset t V hV) u :=
  (originalComponentEquiv t).apply_symm_apply _

/-- The point is unchanged. Only the proof of membership is transported. -/
@[simp] theorem originalComponentEquiv_leafComponentMap_mk {O : Set SphereThree}
    (t : CapTree O) (V : Set SphereThree) (hV : V ∈ t.leaves) (x : ↥(Vᶜ)) :
    originalComponentEquiv t (leafComponentMap t V hV (ZerothHomotopy.mk x)) =
      ZerothHomotopy.mk (⟨x.val,leaf_complement_subset t V hV x.property⟩ : ↥(Oᶜ)) := by
  rw [originalComponentEquiv_leafComponentMap]
  rfl

@[simp] theorem leafComponentMap_node_left {O : Set SphereThree}
    (hO : ControlledDomain O) (c : CapCut O) (l : CapTree c.left) (r : CapTree c.right)
    (V : Set SphereThree) (hV : V ∈ l.leaves) (u : ZerothHomotopy ↥(Vᶜ)) :
    leafComponentMap (CapTree.node hO c l r) V (List.mem_append.mpr (Or.inl hV)) u =
      Sum.inl (leafComponentMap l V hV u) := by
  apply (originalComponentEquiv (CapTree.node hO c l r)).injective
  rw [originalComponentEquiv_leafComponentMap,originalComponentEquiv_node_inl,
    originalComponentEquiv_leafComponentMap]
  exact (componentInclusion_comp (leaf_complement_subset l V hV) (left_complement_subset c) u).symm

@[simp] theorem leafComponentMap_node_right {O : Set SphereThree}
    (hO : ControlledDomain O) (c : CapCut O) (l : CapTree c.left) (r : CapTree c.right)
    (V : Set SphereThree) (hV : V ∈ r.leaves) (u : ZerothHomotopy ↥(Vᶜ)) :
    leafComponentMap (CapTree.node hO c l r) V (List.mem_append.mpr (Or.inr hV)) u =
      Sum.inr (leafComponentMap r V hV u) := by
  apply (originalComponentEquiv (CapTree.node hO c l r)).injective
  rw [originalComponentEquiv_leafComponentMap,originalComponentEquiv_node_inr,
    originalComponentEquiv_leafComponentMap]
  exact (componentInclusion_comp (leaf_complement_subset r V hV) (right_complement_subset c) u).symm

end RauzyN4.CapTreeLeafProvenance
end
/- END SOURCE PART: terminal_work/CapTreeLeafProvenance.lean -/

/- BEGIN SOURCE PART: terminal_work/OriginalCapTreeBudgetCertified.lean -/

/-! Original n4 both-side consumers for exact complementary-component
conservation and the complete-tree cut budget.  TerminalCompletion is not
an input and is not a conclusion. -/
noncomputable section
open Set Topology
open scoped Classical
open DifferentialGeometry.Topology
namespace RauzyN4.OriginalCapTreeBudgetCertified
open R148ActualSphereCompactification SphericalCoreDomains FiniteCapDecomposition
open GlobalPairEmbedding GlobalSafeRemainder GlobalLocalCapture ActualConnectedCapture
open CapTreeGlobalBudget
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000

theorem actual_component_globally_bounded_cap_tree
    (q : ℕ) (A : Finset GCell) (hA : ∀ c ∈ A, GlobalStops q c)
    (x : stablePlane) (hx : x ∈ interior (carrier A)) :
    ∃ t : CapTree (planeToSphere '' pathComponentIn (interior (carrier A)) x),
      Function.Bijective (originalComponentEquiv t) ∧
      (t.leaves.map complementRank).sum =
        complementRank (planeToSphere '' pathComponentIn (interior (carrier A)) x) ∧
      cutCount t + 1 = t.leaves.length ∧
      t.leaves.length ≤
        complementRank (planeToSphere '' pathComponentIn (interior (carrier A)) x) ∧
      cutCount t + 1 + residualBudget t =
        complementRank (planeToSphere '' pathComponentIn (interior (carrier A)) x) ∧
      ∀ V ∈ t.leaves, ControlledDomain V ∧ ChartwiseSphereFilling V ∧ ¬ IsCompact V := by
  obtain ⟨t,_,_⟩ := actual_component_finite_cap_decomposition q A hA x hx
  have hp : (planeToSphere '' pathComponentIn (interior (carrier A)) x)ᶜ.Nonempty := by
    refine ⟨infinity,?_⟩
    rintro ⟨y,hy,he⟩
    exact planeToSphere_ne_infinity y he
  exact ⟨t,originalComponentEquiv_bijective t,sum_leaf_complement_ranks t,
    cutCount_add_one_eq_leaves_length t,leaves_length_le_original_rank t hp,
    cutCount_add_residualBudget t hp,fun V hV =>
      ⟨(t.leaf_domains V hV).1,(t.leaf_domains V hV).2,t.leaf_noncompact hp V hV⟩⟩

theorem original_both_sides_globally_bounded_cap_tree
    (central : Z4) (hc : IsA3 central) (inside : Bool)
    (p : stablePlane) (hp : p ∈ frontier (planeTranslate central))
    (ε : ℝ) (hε : 0 < ε) :
    ∃ (q : ℕ) (A : Finset GCell) (a : stablePlane) (δ : ℝ),
      0 < δ ∧ (∀ c ∈ A, GlobalStops q c) ∧ a ∈ interior (carrier A) ∧
      side central inside ∩ Metric.ball p δ ⊆ pathComponentIn (interior (carrier A)) a ∧
      pathComponentIn (interior (carrier A)) a ⊆ side central inside ∩ Metric.ball p ε ∧
      ∃ t : CapTree (planeToSphere '' pathComponentIn (interior (carrier A)) a),
        Function.Bijective (originalComponentEquiv t) ∧
        (t.leaves.map complementRank).sum =
          complementRank (planeToSphere '' pathComponentIn (interior (carrier A)) a) ∧
        cutCount t + 1 = t.leaves.length ∧
        t.leaves.length ≤
          complementRank (planeToSphere '' pathComponentIn (interior (carrier A)) a) ∧
        cutCount t + 1 + residualBudget t =
          complementRank (planeToSphere '' pathComponentIn (interior (carrier A)) a) ∧
        ∀ V ∈ t.leaves, ControlledDomain V ∧ ChartwiseSphereFilling V ∧ ¬ IsCompact V := by
  obtain ⟨q,A,a,δ,hδ,hA,ha,hcap,hsmall,t,_,_⟩ :=
    original_both_sides_finite_cap_decomposition central hc inside p hp ε hε
  have hproper : (planeToSphere '' pathComponentIn (interior (carrier A)) a)ᶜ.Nonempty := by
    refine ⟨infinity,?_⟩
    rintro ⟨y,hy,he⟩
    exact planeToSphere_ne_infinity y he
  exact ⟨q,A,a,δ,hδ,hA,ha,hcap,hsmall,t,originalComponentEquiv_bijective t,
    sum_leaf_complement_ranks t,cutCount_add_one_eq_leaves_length t,
    leaves_length_le_original_rank t hproper,cutCount_add_residualBudget t hproper,
    fun V hV => ⟨(t.leaf_domains V hV).1,(t.leaf_domains V hV).2,
      t.leaf_noncompact hproper V hV⟩⟩

end RauzyN4.OriginalCapTreeBudgetCertified
end
/- END SOURCE PART: terminal_work/OriginalCapTreeBudgetCertified.lean -/

noncomputable section
namespace RauzyN4.ActualPunctureCapCertified
set_option autoImplicit false
set_option Elab.async false
theorem actual_puncture_exact_original_pi1 : PuncturePi1Goal.FrozenActualPuncturePi1Goal :=
  ActualSurfacePunctureRelation.original_frozen_goal
theorem inherited_original_boundary_sphere : Goals.RelativeBoundarySphere :=
  ActualSurfaceOneRelationCertified.inherited_original_boundary_sphere
end RauzyN4.ActualPunctureCapCertified
end
