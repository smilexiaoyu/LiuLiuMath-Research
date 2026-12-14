import FiniteOrbitNorm
import Mathlib.Topology.Maps.Proper.Basic
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Topology.Connected.Clopen
import Mathlib.Tactic.NormNum

/-!
# First circle cohomology of compact connected products

Authors: Chunqing Liu, Chuyu Liu.

The main topological argument uses actual continuous functions.  Compactness
makes the class of a slice locally constant in its parameter.  Connectedness
then makes all normalized slices lift, and uniqueness of normalized real
lifts glues them continuously.  No Künneth or Čech conclusion is assumed.
-/

set_option autoImplicit false
noncomputable section

open LiuLiuMath.CRC.Suspension Topology Set Filter
open scoped Topology TensorProduct

namespace Pisot79.CechBridge

def circleCut : Circle := ((-(1 / 2 : ℝ) : ℝ) : Circle)

theorem circleCut_ne_zero : circleCut ≠ 0 := by
  intro h
  have hh : (-(1 / 2 : ℝ)) = 0 :=
    (AddCircle.coe_eq_coe_iff_of_mem_Ico
      (p := (1 : ℝ)) (a := -(1 / 2 : ℝ))
      (x := -(1 / 2 : ℝ)) (y := 0)
      (by norm_num) (by norm_num)).1 h
  norm_num at hh

def circleLog (z : Circle) : ℝ := AddCircle.equivIco 1 (-(1 / 2 : ℝ)) z

@[simp] theorem circleLog_lifts (z : Circle) : ((circleLog z : ℝ) : Circle) = z :=
  AddCircle.coe_equivIco

@[simp] theorem circleLog_zero : circleLog 0 = 0 := by
  exact AddCircle.equivIco_coe_of_mem (p := (1 : ℝ)) (a := -(1 / 2 : ℝ))
    (y := 0) (by norm_num)

theorem continuousAt_circleLog {z : Circle} (hz : z ≠ circleCut) :
    ContinuousAt circleLog z :=
  continuousAt_subtype_val.comp (AddCircle.continuousAt_equivIco 1 (-(1 / 2 : ℝ)) hz)

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

def slice (f : C(X × Y, Circle)) (y : Y) : C(X, Circle) :=
  f.comp ((ContinuousMap.id X).prodMk (ContinuousMap.const X y))

@[simp] theorem slice_apply (f : C(X × Y, Circle)) (y : Y) (x : X) :
    slice f y x = f (x, y) := rfl

def sliceDifference (f : C(X × Y, Circle)) (y : Y) : C(X × Y, Circle) :=
  f - (slice f y).comp ⟨Prod.fst, continuous_fst⟩

@[simp] theorem sliceDifference_apply (f : C(X × Y, Circle)) (y₀ : Y) (x : X) (y : Y) :
    sliceDifference f y₀ (x, y) = f (x, y) - f (x, y₀) := rfl

/-- Compactness supplies one neighborhood valid for all points of a slice. -/
theorem exists_slice_neighborhood [CompactSpace X] (f : C(X × Y, Circle)) (y₀ : Y) :
    ∃ V : Set Y, IsOpen V ∧ y₀ ∈ V ∧
      ∀ y ∈ V, ∀ x : X, f (x, y) - f (x, y₀) ≠ circleCut := by
  let B : Set (X × Y) := {p | sliceDifference f y₀ p = circleCut}
  let V : Set Y := (Prod.snd '' B)ᶜ
  have hB : IsClosed B := isClosed_eq (sliceDifference f y₀).continuous continuous_const
  have hV : IsOpen V := (isClosedMap_snd_of_compactSpace B hB).isOpen_compl
  refine ⟨V, hV, ?_, ?_⟩
  · rintro ⟨⟨x, y⟩, hp, rfl⟩
    have hh : (0 : Circle) = circleCut := by simpa [B] using hp
    exact circleCut_ne_zero hh.symm
  · intro y hy x hxy
    exact hy ⟨(x, y), hxy, rfl⟩

def differenceLift (f : C(X × Y, Circle)) (y₀ y : Y)
    (h : ∀ x : X, f (x, y) - f (x, y₀) ≠ circleCut) : C(X, ℝ) where
  toFun x := circleLog (f (x, y) - f (x, y₀))
  continuous_toFun := continuous_iff_continuousAt.mpr fun x =>
    (continuousAt_circleLog (h x)).comp
      (f := fun x : X => f (x, y) - f (x, y₀))
      ((slice f y).continuous.sub (slice f y₀).continuous).continuousAt

@[simp] theorem differenceLift_lifts (f : C(X × Y, Circle)) (y₀ y : Y)
    (h : ∀ x : X, f (x, y) - f (x, y₀) ≠ circleCut) (x : X) :
    ((differenceLift f y₀ y h x : ℝ) : Circle) = f (x, y) - f (x, y₀) :=
  circleLog_lifts _

theorem slice_class_locallyConstant [CompactSpace X] (f : C(X × Y, Circle)) :
    IsLocallyConstant (fun y => classMap X (slice f y)) := by
  apply (IsLocallyConstant.iff_exists_open _).mpr
  intro y₀
  obtain ⟨V, hV, hy₀, hav⟩ := exists_slice_neighborhood f y₀
  refine ⟨V, hV, hy₀, ?_⟩
  intro y hy
  apply sub_eq_zero.mp
  rw [← map_sub]
  apply (class_zero_iff _).2
  exact ⟨differenceLift f y₀ y (hav y hy), fun x => differenceLift_lifts f y₀ y _ x⟩

theorem slice_class_constant [CompactSpace X] [PreconnectedSpace Y]
    (f : C(X × Y, Circle)) (y y₀ : Y) :
    classMap X (slice f y) = classMap X (slice f y₀) :=
  (slice_class_locallyConstant f).apply_eq_of_preconnectedSpace y y₀

/-- A circle map vanishing on two crossing slices has an actual global real lift. -/
theorem normalized_product_lifts [CompactSpace X] [PreconnectedSpace X]
    [PreconnectedSpace Y] (x₀ : X) (y₀ : Y) (f : C(X × Y, Circle))
    (hx : ∀ y : Y, f (x₀, y) = 0) (hy : ∀ x : X, f (x, y₀) = 0) :
    ∃ u : C(X × Y, ℝ), ∀ p : X × Y, ((u p : ℝ) : Circle) = f p := by
  have hs : ∀ y : Y, ∃ u : C(X, ℝ), ∀ x : X, ((u x : ℝ) : Circle) = f (x, y) := by
    intro y
    apply (class_zero_iff (slice f y)).1
    rw [slice_class_constant f y y₀]
    have hz : slice f y₀ = 0 := by ext x; exact hy x
    rw [hz, map_zero]
  choose v hv using hs
  let u (y : Y) : C(X, ℝ) := v y - ContinuousMap.const X (v y x₀)
  have hu0 : ∀ y, u y x₀ = 0 := by intro y; simp [u]
  have hu : ∀ y x, ((u y x : ℝ) : Circle) = f (x, y) := by
    intro y x
    change (((v y x - v y x₀ : ℝ)) : Circle) = f (x, y)
    rw [AddCircle.coe_sub, hv, hv, hx, sub_zero]
  refine ⟨⟨fun p => u p.2 p.1, continuous_iff_continuousAt.mpr ?_⟩,
    fun p => hu p.2 p.1⟩
  intro p
  obtain ⟨V, hV, hpV, hav⟩ := exists_slice_neighborhood f p.2
  let L : X × Y → ℝ := fun z => u p.2 z.1 + circleLog (sliceDifference f p.2 z)
  have hL : ContinuousAt L p := by
    apply ((u p.2).continuous.comp continuous_fst).continuousAt.add
    apply (continuousAt_circleLog ?_).comp (sliceDifference f p.2).continuous.continuousAt
    change f (p.1, p.2) - f (p.1, p.2) ≠ circleCut
    simpa using circleCut_ne_zero.symm
  have hnear : (fun z : X × Y => u z.2 z.1) =ᶠ[𝓝 p] L := by
    have hn : ∀ᶠ z : X × Y in 𝓝 p, z.2 ∈ V :=
      continuous_snd.continuousAt.preimage_mem_nhds (hV.mem_nhds hpV)
    filter_upwards [hn] with z hz
    let w : C(X, ℝ) := u p.2 + differenceLift f p.2 z.2 (hav z.2 hz)
    have hw : ∀ x, ((w x : ℝ) : Circle) = f (x, z.2) := by
      intro x
      change (((u p.2 x + differenceLift f p.2 z.2 (hav z.2 hz) x : ℝ)) : Circle) = _
      rw [AddCircle.coe_add, hu, differenceLift_lifts]
      abel
    have hw0 : w x₀ = 0 := by
      change u p.2 x₀ + circleLog (f (x₀, z.2) - f (x₀, p.2)) = 0
      rw [hu0, hx, hx, sub_self, circleLog_zero, add_zero]
    have heq : (fun x => u z.2 x) = w :=
      (AddCircle.isCoveringMap_coe (1 : ℝ)).eq_of_comp_eq (u z.2).continuous w.continuous
        (funext fun x => (hu z.2 x).trans (hw x).symm) x₀ ((hu0 z.2).trans hw0.symm)
    exact congrFun heq z.1
  exact hL.congr_of_eventuallyEq hnear

def productResidual (x₀ : X) (y₀ : Y) (f : C(X × Y, Circle)) : C(X × Y, Circle) where
  toFun p := f p - f (p.1, y₀) - f (x₀, p.2) + f (x₀, y₀)
  continuous_toFun := by fun_prop

theorem product_class_decomposition [CompactSpace X] [PreconnectedSpace X]
    [PreconnectedSpace Y] (x₀ : X) (y₀ : Y) (f : C(X × Y, Circle)) :
    classMap (X × Y) f =
      classMap (X × Y) ((slice f y₀).comp ⟨Prod.fst, continuous_fst⟩) +
      classMap (X × Y)
        ((f.comp ⟨fun y => (x₀, y), continuous_const.prodMk continuous_id⟩).comp
          ⟨Prod.snd, continuous_snd⟩) := by
  let r := productResidual x₀ y₀ f
  obtain ⟨u, hu⟩ := normalized_product_lifts x₀ y₀ r
    (by intro y; simp [r, productResidual])
    (by intro x; simp [r, productResidual])
  apply sub_eq_zero.mp
  rw [← map_add, ← map_sub]
  apply (class_zero_iff _).2
  refine ⟨u - ContinuousMap.const (X × Y) (circleLog (f (x₀, y₀))), ?_⟩
  intro p
  change (((u p - circleLog (f (x₀, y₀)) : ℝ)) : Circle) = _
  rw [AddCircle.coe_sub, hu, circleLog_lifts]
  change (f p - f (p.1, y₀) - f (x₀, p.2) + f (x₀, y₀)) - f (x₀, y₀) =
    f p - (f (p.1, y₀) + f (x₀, p.2))
  abel

end Pisot79.CechBridge

#print axioms Pisot79.CechBridge.product_class_decomposition
