import RauzyN4.ArcTransport
import RauzyN4.PeriodicGeometry

/-! Exact endpoint identifications for all twelve full atlas arcs. -/
noncomputable section
open Set
namespace RauzyN4
set_option maxHeartbeats 4000000

def periodNumerator (a : Fin 4 → Bool) : Z4 := fun i => 3*bitInt a i-maskSum a

theorem periodicPoint_as_thirdPoint (a : Fin 4 → Bool) : periodicPoint a=thirdPoint (periodNumerator a) := by
  have he : pointCoeff (bitVector a)=(1/3 : ℝ) • latticeVec (periodNumerator a) := by
    ext i
    have hi : (bitInt a i : ℝ)=bitVector a i := congrFun (latticeVec_bitInt a) i
    simp only [pointCoeff,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,ones,total_bitVector,
      latticeVec,periodNumerator,Int.cast_sub,Int.cast_mul,Int.cast_ofNat]
    rw [hi]
    ring
  rw [periodicPoint,he,P_smul]
  rfl

theorem code_ones_thirdPoint : originalCode (fun _ => true)=thirdPoint ![-1,-1,-1,-1] := by
  have he : period4 (fun _ => true)=(fun _ => true) := rfl
  have hr : periodNumerator (fun _ => true)=![-1,-1,-1,-1] := by decide
  have hc := code_period4 (fun _ => true)
  rw [he,periodicPoint_as_thirdPoint,hr] at hc
  exact hc

theorem contactReflection_thirdPoint (q r : Z4) : contactReflection q (thirdPoint r)=
    thirdPoint ((![-1,-1,-1,-1]+(q+q+q))-r) := by
  change originalCode (fun _ => true)+proj q-thirdPoint r=_
  rw [thirdPoint_sub,thirdPoint_add,thirdPoint_triple,code_ones_thirdPoint]

theorem branch_thirdPoint (l q : Z4) : branchAffine l (thirdPoint q)=
    thirdPoint ((l+l+l)+integerM q) := by
  rw [branch_eq_macro,macro_thirdPoint]
  rfl

def endParam : Fin 2 → ReversingZipper.Interval := ![ReversingZipper.leftEnd,ReversingZipper.rightEnd]

theorem principalArc_endpoints (k : Fin 2) :
    (principalArcHomeomorph (endParam k) : R4)=thirdPoint (atlasEndNum 2 k) := by
  fin_cases k
  · exact principalArc_left
  · exact principalArc_right

theorem arc13_endpoints (k : Fin 2) : (arc13 (endParam k) : R4)=thirdPoint (atlasEndNum 13 k) := by
  fin_cases k
  · change contactReflection principalReflectionShift
      (principalArcHomeomorph (ReversingZipper.flip ReversingZipper.leftEnd) : R4)=thirdPoint (atlasEndNum 13 0)
    rw [ReversingZipper.flip_left,principalArc_right,principalQ,contactReflection_thirdPoint]
    congr 1
    decide
  · change contactReflection principalReflectionShift
      (principalArcHomeomorph (ReversingZipper.flip ReversingZipper.rightEnd) : R4)=thirdPoint (atlasEndNum 13 1)
    rw [ReversingZipper.flip_right,principalArc_left,principalP,contactReflection_thirdPoint]
    congr 1
    decide

theorem arcTransfer_endpoints {s t : Fin 44} {l : Z4}
    (h : ReversingZipper.Interval ≃ₜ atlasSet t) (he : atlasSet s=branchAffine l '' atlasSet t)
    (hEnd : ∀ k : Fin 2,(h (endParam k) : R4)=thirdPoint (atlasEndNum t k))
    (hNum : ∀ k : Fin 2,(l+l+l)+integerM (atlasEndNum t k)=atlasEndNum s k) (k : Fin 2) :
    (arcTransfer h he (endParam k) : R4)=thirdPoint (atlasEndNum s k) := by
  rw [arcTransfer_apply,hEnd,branch_thirdPoint,hNum]

theorem arc9_endpoints (k : Fin 2) : (arc9 (endParam k) : R4)=thirdPoint (atlasEndNum 9 k) :=
  arcTransfer_endpoints principalArcHomeomorph atlas9_unary principalArc_endpoints (by decide) k

theorem arc26_endpoints (k : Fin 2) : (arc26 (endParam k) : R4)=thirdPoint (atlasEndNum 26 k) :=
  arcTransfer_endpoints arc9 atlas26_unary arc9_endpoints (by decide) k

theorem arc17_endpoints (k : Fin 2) : (arc17 (endParam k) : R4)=thirdPoint (atlasEndNum 17 k) :=
  arcTransfer_endpoints arc26 atlas17_unary arc26_endpoints (by decide) k

theorem arc20_endpoints (k : Fin 2) : (arc20 (endParam k) : R4)=thirdPoint (atlasEndNum 20 k) :=
  arcTransfer_endpoints arc17 atlas20_unary arc17_endpoints (by decide) k

theorem arc41_endpoints (k : Fin 2) : (arc41 (endParam k) : R4)=thirdPoint (atlasEndNum 41 k) :=
  arcTransfer_endpoints arc13 atlas41_unary arc13_endpoints (by decide) k

theorem arc35_endpoints (k : Fin 2) : (arc35 (endParam k) : R4)=thirdPoint (atlasEndNum 35 k) :=
  arcTransfer_endpoints arc41 atlas35_unary arc41_endpoints (by decide) k

theorem arc32_endpoints (k : Fin 2) : (arc32 (endParam k) : R4)=thirdPoint (atlasEndNum 32 k) :=
  arcTransfer_endpoints arc35 atlas32_unary arc35_endpoints (by decide) k

theorem arc8_endpoints (k : Fin 2) : (arc8 (endParam k) : R4)=thirdPoint (atlasEndNum 8 k) :=
  arcTransfer_endpoints arc32 atlas8_unary arc32_endpoints (by decide) k

theorem arc36_endpoints (k : Fin 2) : (arc36 (endParam k) : R4)=thirdPoint (atlasEndNum 36 k) :=
  arcTransfer_endpoints arc17 atlas36_unary arc17_endpoints (by decide) k

theorem arc38_endpoints (k : Fin 2) : (arc38 (endParam k) : R4)=thirdPoint (atlasEndNum 38 k) :=
  arcTransfer_endpoints arc32 atlas38_unary arc32_endpoints (by decide) k

theorem atlasArc_endpoints (s : Fin 12) (k : Fin 2) :
    (atlasArcHomeomorph s (endParam k) : R4)=thirdPoint (atlasEndNum (arcState s) k) := by
  fin_cases s
  · exact principalArc_endpoints k
  · exact arc8_endpoints k
  · exact arc9_endpoints k
  · exact arc13_endpoints k
  · exact arc17_endpoints k
  · exact arc20_endpoints k
  · exact arc26_endpoints k
  · exact arc32_endpoints k
  · exact arc35_endpoints k
  · exact arc36_endpoints k
  · exact arc38_endpoints k
  · exact arc41_endpoints k

end RauzyN4
