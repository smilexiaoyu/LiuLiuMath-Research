import RauzyN4.ClosedRimWords
import RauzyN4.CanonicalRimPresentation

/-! All closed canonical genera: the ACTUAL boundary relator is now a product
of handle commutators or crosscap squares of explicit original edge loops.
This is not yet a proof that these loops freely generate the actual rim. -/
noncomputable section
open Set Topology
open scoped ContinuousMap
open LeanEval.Topology.ClassificationOfSurfaces
namespace RauzyN4.ClosedRimEdges
open CanonicalRim CanonicalRimStandard RimTraversal CanonicalRimPresentation
set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000

def handleRelator (p : ℕ) : FundamentalGroup (OrientableRim p 0) (oBase p) :=
  (List.ofFn (fun i : Fin p => aClass p i * bClass p i * (aClass p i)⁻¹ * (bClass p i)⁻¹)).prod
def crosscapRelator (p : ℕ) : FundamentalGroup (NonorientableRim p 0) (nBase p) :=
  (List.ofFn (fun i : Fin p => cClass p i ^ 2)).prod

@[simp] theorem oPrefix_zero (p : ℕ) : oPrefix p 0 = 1 := by
  simpa [oPrefix] using arcClass_same (oPoint p) (oBase p) 0 (by simpa using oVertexBase p 0 (Nat.zero_le p))
@[simp] theorem nPrefix_zero (p : ℕ) : nPrefix p 0 = 1 := by
  simpa [nPrefix] using arcClass_same (nPoint p) (nBase p) 0 (by simpa using nVertexBase p 0 (Nat.zero_le p))

theorem handleRelator_full_traversal (p : ℕ) : handleRelator p = oPrefix p (Fin.last p) := by
  have h (i : Fin p) : aClass p i * bClass p i * (aClass p i)⁻¹ * (bClass p i)⁻¹ =
      (oPrefix p i.castSucc)⁻¹ * oPrefix p i.succ := by
    rw [← oHandle_word]
    have he := oPrefix_step p i
    exact (eq_inv_mul_iff_mul_eq).mpr he
  calc
    handleRelator p = (List.ofFn (fun i : Fin p => (oPrefix p i.castSucc)⁻¹ * oPrefix p i.succ)).prod := by
      unfold handleRelator; congr 1; exact congrArg List.ofFn (funext h)
    _ = (oPrefix p 0)⁻¹ * oPrefix p (Fin.last p) := telescoping_product p (oPrefix p)
    _ = _ := by rw [oPrefix_zero,inv_one,one_mul]

theorem crosscapRelator_full_traversal (p : ℕ) : crosscapRelator p = nPrefix p (Fin.last p) := by
  have h (i : Fin p) : cClass p i ^ 2 = (nPrefix p i.castSucc)⁻¹ * nPrefix p i.succ := by
    rw [← nCrosscap_word]
    exact (eq_inv_mul_iff_mul_eq).mpr (nPrefix_step p i)
  calc
    crosscapRelator p = (List.ofFn (fun i : Fin p => (nPrefix p i.castSucc)⁻¹ * nPrefix p i.succ)).prod := by
      unfold crosscapRelator; congr 1; exact congrArg List.ofFn (funext h)
    _ = (nPrefix p 0)⁻¹ * nPrefix p (Fin.last p) := telescoping_product p (nPrefix p)
    _ = _ := by rw [nPrefix_zero,inv_one,one_mul]

theorem full_angle_path (R : Disk → Disk → Prop) (hR : BoundaryOnly R)
    (D : ℝ) (hD : D ≠ 0) (hend : angleMap R hR D D = rimBase R hR) :
    loopArc (angleMap R hR D) (rimBase R hR) 0 D (angleMap_zero R hR D) hend =
      (Hatcher.Circle.loopOfInt 1).map (rimCircleMap R hR).continuous := by
  apply Path.ext; funext t
  have he : (AffineMap.lineMap (0:ℝ) D (t:ℝ))/D = (t:ℝ) := by
    simp only [AffineMap.lineMap_apply_module,smul_eq_mul,mul_zero,zero_add]
    exact mul_div_cancel_right₀ _ hD
  change rimCircleMap R hR (Real.fourierChar ((AffineMap.lineMap (0:ℝ) D (t:ℝ))/D)) =
    rimCircleMap R hR (Hatcher.Circle.expMap (((1:ℤ):ℝ)*(t:ℝ)))
  rw [he]
  norm_num only [Int.cast_one,one_mul]
  rfl


theorem oPrefix_last_eq_circle (p : ℕ) (hp : 0 < p) :
    oPrefix p (Fin.last p) =
      (FundamentalGroup.map (rimCircleMap (OrientableRel p 0) (orientable_boundaryOnly p 0)) 1 oneTurnClass)⁻¹ := by
  change walkClass (loopArc (oPoint p) (oBase p) 0 (4*(p:ℝ)) _ _) = _
  rw [full_angle_path _ _ _ (by positivity)]
  rfl

theorem nPrefix_last_eq_circle (p : ℕ) (hp : 0 < p) :
    nPrefix p (Fin.last p) =
      (FundamentalGroup.map (rimCircleMap (NonOrientableRel p 0) (nonorientable_boundaryOnly p 0)) 1 oneTurnClass)⁻¹ := by
  change walkClass (loopArc (nPoint p) (nBase p) 0 (2*(p:ℝ)) _ _) = _
  rw [full_angle_path _ _ _ (by positivity)]
  rfl

/-- Actual all-genus closed orientable relation, no assumed free basis. -/
theorem orientable_meridian_word (p : ℕ) (hp : 0 < p) :
    Subgroup.normalClosure {rimMeridian (OrientableRel p 0) (orientable_boundaryOnly p 0)} =
      Subgroup.normalClosure {handleRelator p} := by
  rw [handleRelator_full_traversal,oPrefix_last_eq_circle p hp,normalClosure_inverse]
  exact actual_meridian_normalClosure _ _

/-- Actual all-genus closed nonorientable relation, including p=1. -/
theorem nonorientable_meridian_word (p : ℕ) (hp : 0 < p) :
    Subgroup.normalClosure {rimMeridian (NonOrientableRel p 0) (nonorientable_boundaryOnly p 0)} =
      Subgroup.normalClosure {crosscapRelator p} := by
  rw [crosscapRelator_full_traversal,nPrefix_last_eq_circle p hp,normalClosure_inverse]
  exact actual_meridian_normalClosure _ _

theorem orientable_original_kernel (p : ℕ) (hp : 0 < p) :
    (originalAttachment (OrientableRel p 0) (orientable_boundaryOnly p 0)).ker =
      Subgroup.normalClosure {handleRelator p} :=
  (originalAttachment_kernel _ _).trans (orientable_meridian_word p hp)

theorem nonorientable_original_kernel (p : ℕ) (hp : 0 < p) :
    (originalAttachment (NonOrientableRel p 0) (nonorientable_boundaryOnly p 0)).ker =
      Subgroup.normalClosure {crosscapRelator p} :=
  (originalAttachment_kernel _ _).trans (nonorientable_meridian_word p hp)

end RauzyN4.ClosedRimEdges
