import RauzyN4.AnnularPrismClosedCut
import Mathlib.Analysis.Convex.Basic

/-!
The actual open bands in an actual product neighborhood are homotopy
equivalent to their actual fiber.  The forward map is the literal
product-coordinate projection.  Consequently, every inclusion of a
nonempty open subinterval band into another such band induces a
bijection on fundamental groups, at every actual basepoint.

Neither a deformation retract nor a fundamental-group isomorphism is
assumed.  The section and the entire linear homotopy are constructed
inside the specified band.
-/

noncomputable section
open Set Topology Classical
open scoped ContinuousMap
open DifferentialGeometry.Topology DifferentialGeometry.Topology.VanKampen

namespace RauzyN4.AnnularPrismBandHomotopy

open RauzyN4.AnnularPrismClosedCut

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000

variable {A X : Type*} [TopologicalSpace A] [TopologicalSpace X]
  {W : Set X} (e : (A × unitInterval) ≃ₜ W)

theorem band_subset (a b : ℝ) : band e a b ⊆ W := by
  rintro x ⟨p, hp, rfl⟩
  exact (e p).property

/-- The original product coordinates, restricted to the literal band. -/
def coordinates (a b : ℝ) : C(↥(band e a b), A × unitInterval) :=
  ⟨fun x => e.symm ⟨(x : X), band_subset e a b x.property⟩,
    e.symm.continuous.comp
      (continuous_subtype_val.subtype_mk (fun x => band_subset e a b x.property))⟩

theorem rebuild (a b : ℝ) (x : band e a b) :
    (e (coordinates e a b x) : X) = (x : X) := by
  exact congrArg Subtype.val (e.apply_symm_apply
    ⟨(x : X), band_subset e a b x.property⟩)

theorem coordinates_mem (a b : ℝ) (x : band e a b) :
    a < ((coordinates e a b x).2 : ℝ) ∧
      ((coordinates e a b x).2 : ℝ) < b := by
  apply (mem_band e a b (coordinates e a b x)).mp
  rw [rebuild]
  exact x.property

theorem coordinates_apply (a b : ℝ) (p : A × unitInterval)
    (hp : a < (p.2 : ℝ) ∧ (p.2 : ℝ) < b) :
    coordinates e a b ⟨(e p : X), (mem_band e a b p).mpr hp⟩ = p := by
  exact e.symm_apply_apply p

def projection (a b : ℝ) : C(↥(band e a b), A) :=
  ⟨fun x => (coordinates e a b x).1,
    continuous_fst.comp (coordinates e a b).continuous⟩

private def midpoint {a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ 1) (hab : a < b) :
    unitInterval :=
  ⟨(a + b) / 2, by constructor <;> linarith⟩

private theorem midpoint_mem {a b : ℝ}
    (ha : 0 ≤ a) (hb : b ≤ 1) (hab : a < b) :
    a < (midpoint ha hb hab : ℝ) ∧ (midpoint ha hb hab : ℝ) < b := by
  dsimp [midpoint]
  constructor <;> linarith

/-- The actual middle slice, with the original fiber coordinate. -/
def sectionMap {a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ 1) (hab : a < b) :
    C(A, ↥(band e a b)) :=
  ⟨fun x => ⟨(e (x, midpoint ha hb hab) : X),
      (mem_band e a b (x, midpoint ha hb hab)).mpr (midpoint_mem ha hb hab)⟩,
    ((continuous_subtype_val.comp e.continuous).comp
      (continuous_id.prodMk continuous_const)).subtype_mk _⟩

theorem projection_sectionMap {a b : ℝ}
    (ha : 0 ≤ a) (hb : b ≤ 1) (hab : a < b) (x : A) :
    projection e a b (sectionMap e ha hb hab x) = x := by
  exact congrArg Prod.fst
    (coordinates_apply e a b (x, midpoint ha hb hab) (midpoint_mem ha hb hab))

private def interpolatedTime {a b : ℝ}
    (ha : 0 ≤ a) (hb : b ≤ 1) (hab : a < b)
    (s : unitInterval) (x : band e a b) : unitInterval := by
  let r : ℝ := (1 - (s : ℝ)) * (midpoint ha hb hab : ℝ) +
    (s : ℝ) * ((coordinates e a b x).2 : ℝ)
  have hr : r ∈ Ioo a b := by
    simpa only [r, smul_eq_mul] using
      (convex_Ioo a b : Convex ℝ (Ioo a b)) (midpoint_mem ha hb hab)
        (coordinates_mem e a b x) (sub_nonneg.mpr s.property.2)
        s.property.1 (by ring)
  exact ⟨r, ha.trans hr.1.le, hr.2.le.trans hb⟩

private theorem interpolatedTime_mem {a b : ℝ}
    (ha : 0 ≤ a) (hb : b ≤ 1) (hab : a < b)
    (s : unitInterval) (x : band e a b) :
    a < (interpolatedTime e ha hb hab s x : ℝ) ∧
      (interpolatedTime e ha hb hab s x : ℝ) < b := by
  simpa only [interpolatedTime, smul_eq_mul, mem_Ioo] using
    (convex_Ioo a b : Convex ℝ (Ioo a b)) (midpoint_mem ha hb hab)
      (coordinates_mem e a b x) (sub_nonneg.mpr s.property.2)
      s.property.1 (by ring)

private theorem continuous_interpolatedTime {a b : ℝ}
    (ha : 0 ≤ a) (hb : b ≤ 1) (hab : a < b) :
    Continuous (fun q : unitInterval × ↥(band e a b) =>
      interpolatedTime e ha hb hab q.1 q.2) := by
  apply Continuous.subtype_mk
  change Continuous (fun q : unitInterval × ↥(band e a b) =>
    (1 - (q.1 : ℝ)) * (midpoint ha hb hab : ℝ) +
      (q.1 : ℝ) * ((coordinates e a b q.2).2 : ℝ))
  fun_prop

/-- Linear interpolation of the actual product coordinate, entirely
inside the specified open band. -/
def sectionProjectionHomotopy {a b : ℝ}
    (ha : 0 ≤ a) (hb : b ≤ 1) (hab : a < b) :
    ((sectionMap e ha hb hab).comp (projection e a b)).Homotopy
      (ContinuousMap.id ↥(band e a b)) where
  toFun q := ⟨(e ((coordinates e a b q.2).1,
    interpolatedTime e ha hb hab q.1 q.2) : X),
      (mem_band e a b _).mpr (interpolatedTime_mem e ha hb hab q.1 q.2)⟩
  continuous_toFun :=
    ((continuous_subtype_val.comp e.continuous).comp
      ((continuous_fst.comp ((coordinates e a b).continuous.comp continuous_snd)).prodMk
        (continuous_interpolatedTime e ha hb hab))).subtype_mk _
  map_zero_left x := by
    apply Subtype.ext
    change (e ((coordinates e a b x).1, interpolatedTime e ha hb hab 0 x) : X) =
      (e ((coordinates e a b x).1, midpoint ha hb hab) : X)
    apply congrArg (fun p : A × unitInterval => (e p : X))
    refine Prod.ext rfl ?_
    apply Subtype.ext
    simp [interpolatedTime]
  map_one_left x := by
    apply Subtype.ext
    change (e ((coordinates e a b x).1, interpolatedTime e ha hb hab 1 x) : X) =
      (x : X)
    calc
      (e ((coordinates e a b x).1, interpolatedTime e ha hb hab 1 x) : X) =
          (e (coordinates e a b x) : X) := by
        apply congrArg (fun p : A × unitInterval => (e p : X))
        refine Prod.ext rfl ?_
        apply Subtype.ext
        simp [interpolatedTime]
      _ = (x : X) := rebuild e a b x

/-- An actual band is homotopy equivalent to its original fiber, with
literal product-coordinate projection as the forward map. -/
def homotopyEquiv {a b : ℝ}
    (ha : 0 ≤ a) (hb : b ≤ 1) (hab : a < b) :
    ↥(band e a b) ≃ₕ A where
  toFun := projection e a b
  invFun := sectionMap e ha hb hab
  left_inv := ⟨sectionProjectionHomotopy e ha hb hab⟩
  right_inv := by
    have heq : (projection e a b).comp (sectionMap e ha hb hab) =
        ContinuousMap.id A := by
      apply ContinuousMap.ext
      intro x
      exact projection_sectionMap e ha hb hab x
    rw [heq]

private theorem mapOfEq_rfl {Y Z : Type*} [TopologicalSpace Y] [TopologicalSpace Z]
    (f : C(Y, Z)) (x : Y) :
    FundamentalGroup.mapOfEq f (rfl : f x = f x) = FundamentalGroup.map f x := by
  apply MonoidHom.ext
  intro p
  simp only [FundamentalGroup.mapOfEq_apply, Path.Homotopic.Quotient.cast_rfl_rfl]
  rfl

theorem fundamentalGroup_projection_bijective {a b : ℝ}
    (ha : 0 ≤ a) (hb : b ≤ 1) (hab : a < b) (x : band e a b) :
    Function.Bijective (FundamentalGroup.map (projection e a b) x) := by
  have h := fundamentalGroup_mapOfEq_bijective_of_homotopyEquiv
    (homotopyEquiv e ha hb hab) x (projection e a b x) rfl
  change Function.Bijective (FundamentalGroup.mapOfEq (projection e a b) rfl) at h
  rw [mapOfEq_rfl] at h
  exact h

theorem band_mono {a b c d : ℝ} (hca : c ≤ a) (hbd : b ≤ d) :
    band e a b ⊆ band e c d := by
  rintro x ⟨p, hp, rfl⟩
  exact ⟨p, ⟨hca.trans_lt hp.1, hp.2.trans_le hbd⟩, rfl⟩

/-- Literal inclusion of the smaller actual band into the larger one. -/
def inclusion {a b c d : ℝ} (hca : c ≤ a) (hbd : b ≤ d) :
    C(↥(band e a b), ↥(band e c d)) :=
  ⟨fun x => ⟨(x : X), band_mono e hca hbd x.property⟩,
    continuous_subtype_val.subtype_mk _⟩

theorem projection_inclusion {a b c d : ℝ}
    (hca : c ≤ a) (hbd : b ≤ d) :
    (projection e c d).comp (inclusion e hca hbd) = projection e a b := by
  apply ContinuousMap.ext
  intro x
  rfl

theorem fundamentalGroup_projection_inclusion {a b c d : ℝ}
    (hca : c ≤ a) (hbd : b ≤ d) (x : band e a b)
    (g : FundamentalGroup ↥(band e a b) x) :
    FundamentalGroup.map (projection e c d) (inclusion e hca hbd x)
        (FundamentalGroup.map (inclusion e hca hbd) x g) =
      FundamentalGroup.map (projection e a b) x g := by
  induction g using Path.Homotopic.Quotient.ind with
  | mk p =>
      change Path.Homotopic.Quotient.mk
          ((p.map (inclusion e hca hbd).continuous).map (projection e c d).continuous) =
        Path.Homotopic.Quotient.mk (p.map (projection e a b).continuous)
      apply congrArg Path.Homotopic.Quotient.mk
      apply Path.ext
      funext t
      rfl

/-- Every actual interval-band inclusion induces an isomorphism of
fundamental groups.  This applies without connectivity assumptions on
the fiber and at every specified source basepoint. -/
theorem fundamentalGroup_inclusion_bijective {a b c d : ℝ}
    (hc : 0 ≤ c) (hd : d ≤ 1) (hca : c ≤ a) (hbd : b ≤ d)
    (hab : a < b) (x : band e a b) :
    Function.Bijective (FundamentalGroup.map (inclusion e hca hbd) x) := by
  have hsmall := fundamentalGroup_projection_bijective e
    (hc.trans hca) (hbd.trans hd) hab x
  have hlarge := fundamentalGroup_projection_bijective e hc hd
    (hca.trans_lt (hab.trans_le hbd)) (inclusion e hca hbd x)
  constructor
  · intro g h heq
    apply hsmall.1
    rw [← fundamentalGroup_projection_inclusion e hca hbd x g,
      ← fundamentalGroup_projection_inclusion e hca hbd x h, heq]
  · intro g
    obtain ⟨h, hh⟩ := hsmall.2
      (FundamentalGroup.map (projection e c d) (inclusion e hca hbd x) g)
    refine ⟨h, hlarge.1 ?_⟩
    rw [fundamentalGroup_projection_inclusion]
    exact hh

theorem fundamentalGroup_lower_half_bijective (x : band e 0 (1 / 2 : ℝ)) :
    Function.Bijective (FundamentalGroup.map
      (inclusion e (a := 0) (b := 1 / 2) (c := 0) (d := 1)
        (by norm_num) (by norm_num)) x) := by
  exact fundamentalGroup_inclusion_bijective e
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) x

theorem fundamentalGroup_upper_half_bijective (x : band e (1 / 2 : ℝ) 1) :
    Function.Bijective (FundamentalGroup.map
      (inclusion e (a := 1 / 2) (b := 1) (c := 0) (d := 1)
        (by norm_num) (by norm_num)) x) := by
  exact fundamentalGroup_inclusion_bijective e
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) x

end RauzyN4.AnnularPrismBandHomotopy
