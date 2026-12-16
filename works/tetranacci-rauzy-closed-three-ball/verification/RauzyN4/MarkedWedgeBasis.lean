import RauzyN4.WedgePortVanKampenWedgeCircles
import RauzyN4.UniformCirclePaths
import RauzyN4.RimTraversal

/-! Marked geometric bouquet -> the EXACT original path-evaluation basis.
The generator-reversing automorphism accounts for the accepted walkClass
convention. No unlabelled isomorphism or genus-only identification is used. -/
noncomputable section
open Set Topology
open scoped ContinuousMap
namespace RauzyN4.MarkedWedgeBasis
open UniformCirclePaths RimTraversal
set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000

variable (A : Type)
abbrev Wedge := Hatcher.PointedWedge (fun _ : A => Circle) (fun _ => (1:Circle))
def base : Wedge A := Hatcher.PointedWedge.basepoint (fun _ : A => (1:Circle))
def inclusion (a : A) : C(Circle,Wedge A) :=
  ⟨Hatcher.PointedWedge.inclusion (fun _ : A => (1:Circle)) a,
    Hatcher.PointedWedge.continuous_inclusion (fun _ : A => (1:Circle)) a⟩
theorem inclusion_base (a : A) : inclusion A a 1 = base A :=
  Hatcher.PointedWedge.inclusion_basepoint _ a

def reverseGenerators : FreeGroup A →* FreeGroup A :=
  FreeGroup.lift (fun a => (FreeGroup.of a)⁻¹)
theorem reverse_twice : (reverseGenerators A).comp (reverseGenerators A) = MonoidHom.id _ := by
  apply FreeGroup.ext_hom
  intro a
  simp [reverseGenerators]

def reverseEquiv : FreeGroup A ≃* FreeGroup A where
  toFun := reverseGenerators A
  invFun := reverseGenerators A
  left_inv x := congrArg (fun f : FreeGroup A →* FreeGroup A => f x) (reverse_twice A)
  right_inv x := congrArg (fun f : FreeGroup A →* FreeGroup A => f x) (reverse_twice A)
  map_mul' := (reverseGenerators A).map_mul

variable {X : Type} [TopologicalSpace X] (b : X) (paths : A → Path b b)
variable (e : Wedge A ≃ₜ X) (hb : e (base A) = b)
variable (he : ∀ a z, e (inclusion A a z) = loopCircleMap (paths a) z)

def positiveBasis : FreeGroup A ≃* FundamentalGroup X b :=
  Hatcher.fundamentalGroupEquivWedgeCircles.symm.trans
    (Hatcher.fundamentalGroupMulEquivOfHomotopyEquivOfEq e.toHomotopyEquiv (base A) b hb)

theorem original_path_map (he : ∀ a z, e (inclusion A a z) = loopCircleMap (paths a) z) (a : A) :
    ((((Hatcher.Circle.loopOfInt 1).map (inclusion A a).continuous).cast
      (inclusion_base A a).symm (inclusion_base A a).symm).map e.continuous).cast
      hb.symm hb.symm = paths a := by
  apply Path.ext
  funext t
  change e (inclusion A a (Hatcher.Circle.loopOfInt 1 t)) = paths a t
  have ht : Hatcher.Circle.loopOfInt 1 t = Real.fourierChar (t:ℝ) := by
    simp [Hatcher.Circle.loopOfInt,Hatcher.Circle.expMap,Real.fourierChar_apply']
  rw [ht,he,loopCircleMap_param]

theorem positiveBasis_generator (he : ∀ a z, e (inclusion A a z) = loopCircleMap (paths a) z) (a : A) :
    positiveBasis A b e hb (FreeGroup.of a) = Path.Homotopic.Quotient.mk (paths a) := by
  let B := (Hatcher.fundamentalGroupEquivWedgeCircles (ι:=A))
  have hg : B.symm (FreeGroup.of a) = FundamentalGroup.mapOfEq (inclusion A a)
      (inclusion_base A a) (Path.Homotopic.Quotient.mk (Hatcher.Circle.loopOfInt 1)) := by
    apply B.injective
    rw [MulEquiv.apply_symm_apply]
    symm
    have h := Hatcher.fundamentalGroupEquivWedgeCircles_inclusion_loopOfInt a (1:ℤ)
    rw [zpow_one] at h
    exact h
  change Hatcher.fundamentalGroupMulEquivOfHomotopyEquivOfEq e.toHomotopyEquiv
    (base A) b hb (B.symm (FreeGroup.of a)) = _
  rw [hg,Hatcher.fundamentalGroupMulEquivOfHomotopyEquivOfEq_apply]
  simp only [FundamentalGroup.mapOfEq_apply]
  change Path.Homotopic.Quotient.mk
    (((((Hatcher.Circle.loopOfInt 1).map (inclusion A a).continuous).cast
      (inclusion_base A a).symm (inclusion_base A a).symm).map e.continuous).cast hb.symm hb.symm) = _
  rw [original_path_map A b paths e hb he]

def markedBasis : FreeGroup A ≃* FundamentalGroup X b :=
  (reverseEquiv A).trans (positiveBasis A b e hb)

theorem markedBasis_generator (he : ∀ a z, e (inclusion A a z) = loopCircleMap (paths a) z) (a : A) :
    markedBasis A b e hb (FreeGroup.of a) = walkClass (paths a) := by
  change positiveBasis A b e hb ((reverseGenerators A) (FreeGroup.of a)) = _
  simp only [reverseGenerators,FreeGroup.lift_apply_of,map_inv]
  rw [positiveBasis_generator A b paths e hb he]
  rfl

theorem markedBasis_is_original_evaluation
    (he : ∀ a z, e (inclusion A a z) = loopCircleMap (paths a) z) :
    (markedBasis A b e hb).toMonoidHom = FreeGroup.lift (fun a => walkClass (paths a)) := by
  apply FreeGroup.ext_hom
  intro a
  change markedBasis A b e hb (FreeGroup.of a) = _
  rw [FreeGroup.lift_apply_of]
  exact markedBasis_generator A b paths e hb he a

theorem original_evaluation_bijective (hb : e (base A) = b)
    (he : ∀ a z, e (inclusion A a z) = loopCircleMap (paths a) z) :
    Function.Bijective (FreeGroup.lift (fun a => walkClass (paths a))) := by
  rw [← markedBasis_is_original_evaluation A b paths e hb he]
  exact (markedBasis A b e hb).bijective

end RauzyN4.MarkedWedgeBasis
