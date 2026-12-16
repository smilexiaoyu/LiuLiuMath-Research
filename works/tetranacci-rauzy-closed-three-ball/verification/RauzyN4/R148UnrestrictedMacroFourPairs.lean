import RauzyN4.R148CompleteMacroContexts
import RauzyN4.BingMacroFourFaceCarriers

/-! Completeness at macro-four for every unrestricted integral displacement
at a common real height, including all original height cut points. -/
noncomputable section
namespace RauzyN4.R148UnrestrictedMacroFourPairs
open Set Coloured R148SteppedSurfaceProjection R148LiteralMacroVertexOracle
open R148EqualDepthMacroTranslation R148UnrestrictedMacroThreePairs R148OriginalStripTable R148CompleteMacroContexts
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 45000
set_option maxHeartbeats 8000000

abbrev CornerId := Fin 133

def corners : CornerId → Fin 4 × Z4 := ![(0,![0,0,0,0]),(0,![0,0,0,1]),(0,![0,0,0,2]),(0,![0,0,1,-1]),(0,![0,0,1,0]),(0,![0,0,1,1]),(0,![0,0,1,2]),(0,![0,0,2,-1]),(0,![0,0,2,0]),(0,![0,0,2,1]),(0,![0,1,-1,0]),(0,![0,1,-1,1]),(0,![0,1,-1,2]),(0,![0,1,0,-1]),(0,![0,1,0,0]),(0,![0,1,0,1]),(0,![0,1,0,2]),(0,![0,1,1,-1]),(0,![0,1,1,0]),(0,![0,1,1,1]),(0,![0,1,1,2]),(0,![0,1,2,-1]),(0,![0,1,2,0]),(0,![0,1,2,1]),(0,![0,2,-1,0]),(0,![0,2,-1,1]),(0,![0,2,-1,2]),(0,![0,2,0,-1]),(0,![0,2,0,0]),(0,![0,2,0,1]),(0,![0,2,0,2]),(0,![0,2,1,-1]),(0,![0,2,1,0]),(0,![0,2,1,1]),(0,![1,0,0,0]),(0,![1,0,0,1]),(0,![1,0,0,2]),(0,![1,0,1,-1]),(0,![1,0,1,0]),(0,![1,0,1,1]),(0,![1,0,1,2]),(0,![1,0,2,-1]),(0,![1,0,2,0]),(0,![1,0,2,1]),(0,![1,1,-1,0]),(0,![1,1,-1,1]),(0,![1,1,-1,2]),(0,![1,1,0,-1]),(0,![1,1,0,0]),(0,![1,1,0,1]),(0,![1,1,0,2]),(0,![1,1,1,-1]),(0,![1,1,1,0]),(0,![1,1,2,-1]),(0,![1,2,-1,0]),(0,![1,2,-1,1]),(0,![1,2,-1,2]),(0,![1,2,0,-1]),(0,![1,2,0,0]),(0,![1,2,1,-1]),(1,![1,-1,0,0]),(1,![1,-1,0,1]),(1,![1,-1,0,2]),(1,![1,-1,1,-1]),(1,![1,-1,1,0]),(1,![1,-1,1,1]),(1,![1,-1,1,2]),(1,![1,-1,2,-1]),(1,![1,-1,2,0]),(1,![1,-1,2,1]),(1,![1,0,0,0]),(1,![1,0,0,1]),(1,![1,0,0,2]),(1,![1,0,1,-1]),(1,![1,0,1,0]),(1,![1,0,1,1]),(1,![1,0,1,2]),(1,![1,0,2,-1]),(1,![1,0,2,0]),(1,![1,0,2,1]),(1,![2,-1,0,0]),(1,![2,-1,0,1]),(1,![2,-1,0,2]),(1,![2,-1,1,-1]),(1,![2,-1,1,0]),(1,![2,-1,1,1]),(1,![2,-1,1,2]),(1,![2,-1,2,-1]),(1,![2,-1,2,0]),(1,![2,-1,2,1]),(1,![2,0,0,0]),(1,![2,0,0,1]),(1,![2,0,0,2]),(1,![2,0,1,-1]),(1,![2,0,1,0]),(1,![2,0,2,-1]),(2,![1,0,-1,0]),(2,![1,0,-1,1]),(2,![1,0,-1,2]),(2,![1,0,0,0]),(2,![1,0,0,1]),(2,![1,0,0,2]),(2,![1,1,-1,0]),(2,![1,1,-1,1]),(2,![1,1,-1,2]),(2,![1,1,0,0]),(2,![1,1,0,1]),(2,![1,1,0,2]),(2,![2,0,-1,0]),(2,![2,0,-1,1]),(2,![2,0,-1,2]),(2,![2,0,0,0]),(2,![2,0,0,1]),(2,![2,0,0,2]),(2,![2,1,-1,0]),(2,![2,1,-1,1]),(2,![2,1,-1,2]),(2,![2,1,0,0]),(3,![1,0,0,-1]),(3,![1,0,0,0]),(3,![1,0,1,-1]),(3,![1,0,1,0]),(3,![1,1,0,-1]),(3,![1,1,0,0]),(3,![1,1,1,-1]),(3,![1,1,1,0]),(3,![2,0,0,-1]),(3,![2,0,0,0]),(3,![2,0,1,-1]),(3,![2,0,1,0]),(3,![2,1,0,-1]),(3,![2,1,0,0]),(3,![2,1,1,-1])]
def ids (i : Fin 4) : List CornerId := (List.finRange 133).filter fun s => decide ((corners s).1=i)
def wallVertices (i : Fin 4) : Finset Z4 := (ids i).toFinset.image (fun s=>(corners s).2)

theorem corners_real (i : Fin 4) : macroVertices (0,i) 4=wallVertices i := by
  unfold macroVertices
  rw [BingMacroFourFaceCarriers.four_cube_list]
  fin_cases i <;> decide +kernel

def back4 (v : Z4) : Z4 :=
  ![8*v 0+7*v 1+6*v 2+4*v 3,4*v 0+4*v 1+3*v 2+2*v 3,2*v 0+2*v 1+2*v 2+v 3,v 0+v 1+v 2+v 3]

theorem previous_root (q : Z4) : back4 (linearIter q 4)=q := by
  funext k
  fin_cases k <;> simp [back4,linearIter,linearStep,carryNext,Matrix.cons_val_two,Matrix.cons_val_three] <;> ring

def CertifiedMove (i : Fin 4) (q : Z4) (j : Fin 4) : Prop :=
  highHeight (q + unitVec i) ≤ 0 ∨ highHeight (unitVec j-q) ≤ 0 ∨
    ∃k : Fin 37, Kernel.carryVector k=q ∧ Kernel.rank (i,k,j)=0
instance (i : Fin 4) (q : Z4) (j : Fin 4) : Decidable (CertifiedMove i q j) := by unfold CertifiedMove; infer_instance

def gridCheck (u v : CornerId) : Prop := CertifiedMove (corners u).1 (back4 ((corners u).2-(corners v).2)) (corners v).1
private instance (u v : CornerId) : Decidable (gridCheck u v) := by unfold gridCheck; infer_instance
private def gridBlock (a b : Fin 17) : Prop := ∀i j : Fin 8,
  ∀hi : 8*a.val+i.val<133, ∀hj : 8*b.val+j.val<133, gridCheck ⟨_,hi⟩ ⟨_,hj⟩
private instance (a b : Fin 17) : Decidable (gridBlock a b) := by unfold gridBlock; infer_instance
/-- A list-based Boolean reflection of the original guarded finite grid. -/
private def gridBoolean (a b : Fin 17) : Bool :=
  (List.finRange 8).all fun i =>
    (List.finRange 8).all fun j =>
      if hi : 8*a.val+i.val < 133 then
        if hj : 8*b.val+j.val < 133 then
          decide (gridCheck ⟨_,hi⟩ ⟨_,hj⟩)
        else true
      else true

private theorem gridBoolean_sound (a b : Fin 17)
    (h : gridBoolean a b = true) : gridBlock a b := by
  intro i j hi hj
  unfold gridBoolean at h
  have hrow := List.all_eq_true.mp h i (by simp)
  have hentry := List.all_eq_true.mp hrow j (by simp)
  simpa only [dif_pos hi, dif_pos hj, decide_eq_true_eq] using hentry

private theorem grid_0_0 : gridBlock 0 0 :=
  gridBoolean_sound 0 0 (by decide +kernel)
private theorem grid_0_1 : gridBlock 0 1 :=
  gridBoolean_sound 0 1 (by decide +kernel)
private theorem grid_0_2 : gridBlock 0 2 :=
  gridBoolean_sound 0 2 (by decide +kernel)
private theorem grid_0_3 : gridBlock 0 3 :=
  gridBoolean_sound 0 3 (by decide +kernel)
private theorem grid_0_4 : gridBlock 0 4 :=
  gridBoolean_sound 0 4 (by decide +kernel)
private theorem grid_0_5 : gridBlock 0 5 :=
  gridBoolean_sound 0 5 (by decide +kernel)
private theorem grid_0_6 : gridBlock 0 6 :=
  gridBoolean_sound 0 6 (by decide +kernel)
private theorem grid_0_7 : gridBlock 0 7 :=
  gridBoolean_sound 0 7 (by decide +kernel)
private theorem grid_0_8 : gridBlock 0 8 :=
  gridBoolean_sound 0 8 (by decide +kernel)
private theorem grid_0_9 : gridBlock 0 9 :=
  gridBoolean_sound 0 9 (by decide +kernel)
private theorem grid_0_10 : gridBlock 0 10 :=
  gridBoolean_sound 0 10 (by decide +kernel)
private theorem grid_0_11 : gridBlock 0 11 :=
  gridBoolean_sound 0 11 (by decide +kernel)
private theorem grid_0_12 : gridBlock 0 12 :=
  gridBoolean_sound 0 12 (by decide +kernel)
private theorem grid_0_13 : gridBlock 0 13 :=
  gridBoolean_sound 0 13 (by decide +kernel)
private theorem grid_0_14 : gridBlock 0 14 :=
  gridBoolean_sound 0 14 (by decide +kernel)
private theorem grid_0_15 : gridBlock 0 15 :=
  gridBoolean_sound 0 15 (by decide +kernel)
private theorem grid_0_16 : gridBlock 0 16 :=
  gridBoolean_sound 0 16 (by decide +kernel)
private theorem grid_1_0 : gridBlock 1 0 :=
  gridBoolean_sound 1 0 (by decide +kernel)
private theorem grid_1_1 : gridBlock 1 1 :=
  gridBoolean_sound 1 1 (by decide +kernel)
private theorem grid_1_2 : gridBlock 1 2 :=
  gridBoolean_sound 1 2 (by decide +kernel)
private theorem grid_1_3 : gridBlock 1 3 :=
  gridBoolean_sound 1 3 (by decide +kernel)
private theorem grid_1_4 : gridBlock 1 4 :=
  gridBoolean_sound 1 4 (by decide +kernel)
private theorem grid_1_5 : gridBlock 1 5 :=
  gridBoolean_sound 1 5 (by decide +kernel)
private theorem grid_1_6 : gridBlock 1 6 :=
  gridBoolean_sound 1 6 (by decide +kernel)
private theorem grid_1_7 : gridBlock 1 7 :=
  gridBoolean_sound 1 7 (by decide +kernel)
private theorem grid_1_8 : gridBlock 1 8 :=
  gridBoolean_sound 1 8 (by decide +kernel)
private theorem grid_1_9 : gridBlock 1 9 :=
  gridBoolean_sound 1 9 (by decide +kernel)
private theorem grid_1_10 : gridBlock 1 10 :=
  gridBoolean_sound 1 10 (by decide +kernel)
private theorem grid_1_11 : gridBlock 1 11 :=
  gridBoolean_sound 1 11 (by decide +kernel)
private theorem grid_1_12 : gridBlock 1 12 :=
  gridBoolean_sound 1 12 (by decide +kernel)
private theorem grid_1_13 : gridBlock 1 13 :=
  gridBoolean_sound 1 13 (by decide +kernel)
private theorem grid_1_14 : gridBlock 1 14 :=
  gridBoolean_sound 1 14 (by decide +kernel)
private theorem grid_1_15 : gridBlock 1 15 :=
  gridBoolean_sound 1 15 (by decide +kernel)
private theorem grid_1_16 : gridBlock 1 16 :=
  gridBoolean_sound 1 16 (by decide +kernel)
private theorem grid_2_0 : gridBlock 2 0 :=
  gridBoolean_sound 2 0 (by decide +kernel)
private theorem grid_2_1 : gridBlock 2 1 :=
  gridBoolean_sound 2 1 (by decide +kernel)
private theorem grid_2_2 : gridBlock 2 2 :=
  gridBoolean_sound 2 2 (by decide +kernel)
private theorem grid_2_3 : gridBlock 2 3 :=
  gridBoolean_sound 2 3 (by decide +kernel)
private theorem grid_2_4 : gridBlock 2 4 :=
  gridBoolean_sound 2 4 (by decide +kernel)
private theorem grid_2_5 : gridBlock 2 5 :=
  gridBoolean_sound 2 5 (by decide +kernel)
private theorem grid_2_6 : gridBlock 2 6 :=
  gridBoolean_sound 2 6 (by decide +kernel)
private theorem grid_2_7 : gridBlock 2 7 :=
  gridBoolean_sound 2 7 (by decide +kernel)
private theorem grid_2_8 : gridBlock 2 8 :=
  gridBoolean_sound 2 8 (by decide +kernel)
private theorem grid_2_9 : gridBlock 2 9 :=
  gridBoolean_sound 2 9 (by decide +kernel)
private theorem grid_2_10 : gridBlock 2 10 :=
  gridBoolean_sound 2 10 (by decide +kernel)
private theorem grid_2_11 : gridBlock 2 11 :=
  gridBoolean_sound 2 11 (by decide +kernel)
private theorem grid_2_12 : gridBlock 2 12 :=
  gridBoolean_sound 2 12 (by decide +kernel)
private theorem grid_2_13 : gridBlock 2 13 :=
  gridBoolean_sound 2 13 (by decide +kernel)
private theorem grid_2_14 : gridBlock 2 14 :=
  gridBoolean_sound 2 14 (by decide +kernel)
private theorem grid_2_15 : gridBlock 2 15 :=
  gridBoolean_sound 2 15 (by decide +kernel)
private theorem grid_2_16 : gridBlock 2 16 :=
  gridBoolean_sound 2 16 (by decide +kernel)
private theorem grid_3_0 : gridBlock 3 0 :=
  gridBoolean_sound 3 0 (by decide +kernel)
private theorem grid_3_1 : gridBlock 3 1 :=
  gridBoolean_sound 3 1 (by decide +kernel)
private theorem grid_3_2 : gridBlock 3 2 :=
  gridBoolean_sound 3 2 (by decide +kernel)
private theorem grid_3_3 : gridBlock 3 3 :=
  gridBoolean_sound 3 3 (by decide +kernel)
private theorem grid_3_4 : gridBlock 3 4 :=
  gridBoolean_sound 3 4 (by decide +kernel)
private theorem grid_3_5 : gridBlock 3 5 :=
  gridBoolean_sound 3 5 (by decide +kernel)
private theorem grid_3_6 : gridBlock 3 6 :=
  gridBoolean_sound 3 6 (by decide +kernel)
private theorem grid_3_7 : gridBlock 3 7 :=
  gridBoolean_sound 3 7 (by decide +kernel)
private theorem grid_3_8 : gridBlock 3 8 :=
  gridBoolean_sound 3 8 (by decide +kernel)
private theorem grid_3_9 : gridBlock 3 9 :=
  gridBoolean_sound 3 9 (by decide +kernel)
private theorem grid_3_10 : gridBlock 3 10 :=
  gridBoolean_sound 3 10 (by decide +kernel)
private theorem grid_3_11 : gridBlock 3 11 :=
  gridBoolean_sound 3 11 (by decide +kernel)
private theorem grid_3_12 : gridBlock 3 12 :=
  gridBoolean_sound 3 12 (by decide +kernel)
private theorem grid_3_13 : gridBlock 3 13 :=
  gridBoolean_sound 3 13 (by decide +kernel)
private theorem grid_3_14 : gridBlock 3 14 :=
  gridBoolean_sound 3 14 (by decide +kernel)
private theorem grid_3_15 : gridBlock 3 15 :=
  gridBoolean_sound 3 15 (by decide +kernel)
private theorem grid_3_16 : gridBlock 3 16 :=
  gridBoolean_sound 3 16 (by decide +kernel)
private theorem grid_4_0 : gridBlock 4 0 :=
  gridBoolean_sound 4 0 (by decide +kernel)
private theorem grid_4_1 : gridBlock 4 1 :=
  gridBoolean_sound 4 1 (by decide +kernel)
private theorem grid_4_2 : gridBlock 4 2 :=
  gridBoolean_sound 4 2 (by decide +kernel)
private theorem grid_4_3 : gridBlock 4 3 :=
  gridBoolean_sound 4 3 (by decide +kernel)
private theorem grid_4_4 : gridBlock 4 4 :=
  gridBoolean_sound 4 4 (by decide +kernel)
private theorem grid_4_5 : gridBlock 4 5 :=
  gridBoolean_sound 4 5 (by decide +kernel)
private theorem grid_4_6 : gridBlock 4 6 :=
  gridBoolean_sound 4 6 (by decide +kernel)
private theorem grid_4_7 : gridBlock 4 7 :=
  gridBoolean_sound 4 7 (by decide +kernel)
private theorem grid_4_8 : gridBlock 4 8 :=
  gridBoolean_sound 4 8 (by decide +kernel)
private theorem grid_4_9 : gridBlock 4 9 :=
  gridBoolean_sound 4 9 (by decide +kernel)
private theorem grid_4_10 : gridBlock 4 10 :=
  gridBoolean_sound 4 10 (by decide +kernel)
private theorem grid_4_11 : gridBlock 4 11 :=
  gridBoolean_sound 4 11 (by decide +kernel)
private theorem grid_4_12 : gridBlock 4 12 :=
  gridBoolean_sound 4 12 (by decide +kernel)
private theorem grid_4_13 : gridBlock 4 13 :=
  gridBoolean_sound 4 13 (by decide +kernel)
private theorem grid_4_14 : gridBlock 4 14 :=
  gridBoolean_sound 4 14 (by decide +kernel)
private theorem grid_4_15 : gridBlock 4 15 :=
  gridBoolean_sound 4 15 (by decide +kernel)
private theorem grid_4_16 : gridBlock 4 16 :=
  gridBoolean_sound 4 16 (by decide +kernel)
private theorem grid_5_0 : gridBlock 5 0 :=
  gridBoolean_sound 5 0 (by decide +kernel)
private theorem grid_5_1 : gridBlock 5 1 :=
  gridBoolean_sound 5 1 (by decide +kernel)
private theorem grid_5_2 : gridBlock 5 2 :=
  gridBoolean_sound 5 2 (by decide +kernel)
private theorem grid_5_3 : gridBlock 5 3 :=
  gridBoolean_sound 5 3 (by decide +kernel)
private theorem grid_5_4 : gridBlock 5 4 :=
  gridBoolean_sound 5 4 (by decide +kernel)
private theorem grid_5_5 : gridBlock 5 5 :=
  gridBoolean_sound 5 5 (by decide +kernel)
private theorem grid_5_6 : gridBlock 5 6 :=
  gridBoolean_sound 5 6 (by decide +kernel)
private theorem grid_5_7 : gridBlock 5 7 :=
  gridBoolean_sound 5 7 (by decide +kernel)
private theorem grid_5_8 : gridBlock 5 8 :=
  gridBoolean_sound 5 8 (by decide +kernel)
private theorem grid_5_9 : gridBlock 5 9 :=
  gridBoolean_sound 5 9 (by decide +kernel)
private theorem grid_5_10 : gridBlock 5 10 :=
  gridBoolean_sound 5 10 (by decide +kernel)
private theorem grid_5_11 : gridBlock 5 11 :=
  gridBoolean_sound 5 11 (by decide +kernel)
private theorem grid_5_12 : gridBlock 5 12 :=
  gridBoolean_sound 5 12 (by decide +kernel)
private theorem grid_5_13 : gridBlock 5 13 :=
  gridBoolean_sound 5 13 (by decide +kernel)
private theorem grid_5_14 : gridBlock 5 14 :=
  gridBoolean_sound 5 14 (by decide +kernel)
private theorem grid_5_15 : gridBlock 5 15 :=
  gridBoolean_sound 5 15 (by decide +kernel)
private theorem grid_5_16 : gridBlock 5 16 :=
  gridBoolean_sound 5 16 (by decide +kernel)
private theorem grid_6_0 : gridBlock 6 0 :=
  gridBoolean_sound 6 0 (by decide +kernel)
private theorem grid_6_1 : gridBlock 6 1 :=
  gridBoolean_sound 6 1 (by decide +kernel)
private theorem grid_6_2 : gridBlock 6 2 :=
  gridBoolean_sound 6 2 (by decide +kernel)
private theorem grid_6_3 : gridBlock 6 3 :=
  gridBoolean_sound 6 3 (by decide +kernel)
private theorem grid_6_4 : gridBlock 6 4 :=
  gridBoolean_sound 6 4 (by decide +kernel)
private theorem grid_6_5 : gridBlock 6 5 :=
  gridBoolean_sound 6 5 (by decide +kernel)
private theorem grid_6_6 : gridBlock 6 6 :=
  gridBoolean_sound 6 6 (by decide +kernel)
private theorem grid_6_7 : gridBlock 6 7 :=
  gridBoolean_sound 6 7 (by decide +kernel)
private theorem grid_6_8 : gridBlock 6 8 :=
  gridBoolean_sound 6 8 (by decide +kernel)
private theorem grid_6_9 : gridBlock 6 9 :=
  gridBoolean_sound 6 9 (by decide +kernel)
private theorem grid_6_10 : gridBlock 6 10 :=
  gridBoolean_sound 6 10 (by decide +kernel)
private theorem grid_6_11 : gridBlock 6 11 :=
  gridBoolean_sound 6 11 (by decide +kernel)
private theorem grid_6_12 : gridBlock 6 12 :=
  gridBoolean_sound 6 12 (by decide +kernel)
private theorem grid_6_13 : gridBlock 6 13 :=
  gridBoolean_sound 6 13 (by decide +kernel)
private theorem grid_6_14 : gridBlock 6 14 :=
  gridBoolean_sound 6 14 (by decide +kernel)
private theorem grid_6_15 : gridBlock 6 15 :=
  gridBoolean_sound 6 15 (by decide +kernel)
private theorem grid_6_16 : gridBlock 6 16 :=
  gridBoolean_sound 6 16 (by decide +kernel)
private theorem grid_7_0 : gridBlock 7 0 :=
  gridBoolean_sound 7 0 (by decide +kernel)
private theorem grid_7_1 : gridBlock 7 1 :=
  gridBoolean_sound 7 1 (by decide +kernel)
private theorem grid_7_2 : gridBlock 7 2 :=
  gridBoolean_sound 7 2 (by decide +kernel)
private theorem grid_7_3 : gridBlock 7 3 :=
  gridBoolean_sound 7 3 (by decide +kernel)
private theorem grid_7_4 : gridBlock 7 4 :=
  gridBoolean_sound 7 4 (by decide +kernel)
private theorem grid_7_5 : gridBlock 7 5 :=
  gridBoolean_sound 7 5 (by decide +kernel)
private theorem grid_7_6 : gridBlock 7 6 :=
  gridBoolean_sound 7 6 (by decide +kernel)
private theorem grid_7_7 : gridBlock 7 7 :=
  gridBoolean_sound 7 7 (by decide +kernel)
private theorem grid_7_8 : gridBlock 7 8 :=
  gridBoolean_sound 7 8 (by decide +kernel)
private theorem grid_7_9 : gridBlock 7 9 :=
  gridBoolean_sound 7 9 (by decide +kernel)
private theorem grid_7_10 : gridBlock 7 10 :=
  gridBoolean_sound 7 10 (by decide +kernel)
private theorem grid_7_11 : gridBlock 7 11 :=
  gridBoolean_sound 7 11 (by decide +kernel)
private theorem grid_7_12 : gridBlock 7 12 :=
  gridBoolean_sound 7 12 (by decide +kernel)
private theorem grid_7_13 : gridBlock 7 13 :=
  gridBoolean_sound 7 13 (by decide +kernel)
private theorem grid_7_14 : gridBlock 7 14 :=
  gridBoolean_sound 7 14 (by decide +kernel)
private theorem grid_7_15 : gridBlock 7 15 :=
  gridBoolean_sound 7 15 (by decide +kernel)
private theorem grid_7_16 : gridBlock 7 16 :=
  gridBoolean_sound 7 16 (by decide +kernel)
private theorem grid_8_0 : gridBlock 8 0 :=
  gridBoolean_sound 8 0 (by decide +kernel)
private theorem grid_8_1 : gridBlock 8 1 :=
  gridBoolean_sound 8 1 (by decide +kernel)
private theorem grid_8_2 : gridBlock 8 2 :=
  gridBoolean_sound 8 2 (by decide +kernel)
private theorem grid_8_3 : gridBlock 8 3 :=
  gridBoolean_sound 8 3 (by decide +kernel)
private theorem grid_8_4 : gridBlock 8 4 :=
  gridBoolean_sound 8 4 (by decide +kernel)
private theorem grid_8_5 : gridBlock 8 5 :=
  gridBoolean_sound 8 5 (by decide +kernel)
private theorem grid_8_6 : gridBlock 8 6 :=
  gridBoolean_sound 8 6 (by decide +kernel)
private theorem grid_8_7 : gridBlock 8 7 :=
  gridBoolean_sound 8 7 (by decide +kernel)
private theorem grid_8_8 : gridBlock 8 8 :=
  gridBoolean_sound 8 8 (by decide +kernel)
private theorem grid_8_9 : gridBlock 8 9 :=
  gridBoolean_sound 8 9 (by decide +kernel)
private theorem grid_8_10 : gridBlock 8 10 :=
  gridBoolean_sound 8 10 (by decide +kernel)
private theorem grid_8_11 : gridBlock 8 11 :=
  gridBoolean_sound 8 11 (by decide +kernel)
private theorem grid_8_12 : gridBlock 8 12 :=
  gridBoolean_sound 8 12 (by decide +kernel)
private theorem grid_8_13 : gridBlock 8 13 :=
  gridBoolean_sound 8 13 (by decide +kernel)
private theorem grid_8_14 : gridBlock 8 14 :=
  gridBoolean_sound 8 14 (by decide +kernel)
private theorem grid_8_15 : gridBlock 8 15 :=
  gridBoolean_sound 8 15 (by decide +kernel)
private theorem grid_8_16 : gridBlock 8 16 :=
  gridBoolean_sound 8 16 (by decide +kernel)
private theorem grid_9_0 : gridBlock 9 0 :=
  gridBoolean_sound 9 0 (by decide +kernel)
private theorem grid_9_1 : gridBlock 9 1 :=
  gridBoolean_sound 9 1 (by decide +kernel)
private theorem grid_9_2 : gridBlock 9 2 :=
  gridBoolean_sound 9 2 (by decide +kernel)
private theorem grid_9_3 : gridBlock 9 3 :=
  gridBoolean_sound 9 3 (by decide +kernel)
private theorem grid_9_4 : gridBlock 9 4 :=
  gridBoolean_sound 9 4 (by decide +kernel)
private theorem grid_9_5 : gridBlock 9 5 :=
  gridBoolean_sound 9 5 (by decide +kernel)
private theorem grid_9_6 : gridBlock 9 6 :=
  gridBoolean_sound 9 6 (by decide +kernel)
private theorem grid_9_7 : gridBlock 9 7 :=
  gridBoolean_sound 9 7 (by decide +kernel)
private theorem grid_9_8 : gridBlock 9 8 :=
  gridBoolean_sound 9 8 (by decide +kernel)
private theorem grid_9_9 : gridBlock 9 9 :=
  gridBoolean_sound 9 9 (by decide +kernel)
private theorem grid_9_10 : gridBlock 9 10 :=
  gridBoolean_sound 9 10 (by decide +kernel)
private theorem grid_9_11 : gridBlock 9 11 :=
  gridBoolean_sound 9 11 (by decide +kernel)
private theorem grid_9_12 : gridBlock 9 12 :=
  gridBoolean_sound 9 12 (by decide +kernel)
private theorem grid_9_13 : gridBlock 9 13 :=
  gridBoolean_sound 9 13 (by decide +kernel)
private theorem grid_9_14 : gridBlock 9 14 :=
  gridBoolean_sound 9 14 (by decide +kernel)
private theorem grid_9_15 : gridBlock 9 15 :=
  gridBoolean_sound 9 15 (by decide +kernel)
private theorem grid_9_16 : gridBlock 9 16 :=
  gridBoolean_sound 9 16 (by decide +kernel)
private theorem grid_10_0 : gridBlock 10 0 :=
  gridBoolean_sound 10 0 (by decide +kernel)
private theorem grid_10_1 : gridBlock 10 1 :=
  gridBoolean_sound 10 1 (by decide +kernel)
private theorem grid_10_2 : gridBlock 10 2 :=
  gridBoolean_sound 10 2 (by decide +kernel)
private theorem grid_10_3 : gridBlock 10 3 :=
  gridBoolean_sound 10 3 (by decide +kernel)
private theorem grid_10_4 : gridBlock 10 4 :=
  gridBoolean_sound 10 4 (by decide +kernel)
private theorem grid_10_5 : gridBlock 10 5 :=
  gridBoolean_sound 10 5 (by decide +kernel)
private theorem grid_10_6 : gridBlock 10 6 :=
  gridBoolean_sound 10 6 (by decide +kernel)
private theorem grid_10_7 : gridBlock 10 7 :=
  gridBoolean_sound 10 7 (by decide +kernel)
private theorem grid_10_8 : gridBlock 10 8 :=
  gridBoolean_sound 10 8 (by decide +kernel)
private theorem grid_10_9 : gridBlock 10 9 :=
  gridBoolean_sound 10 9 (by decide +kernel)
private theorem grid_10_10 : gridBlock 10 10 :=
  gridBoolean_sound 10 10 (by decide +kernel)
private theorem grid_10_11 : gridBlock 10 11 :=
  gridBoolean_sound 10 11 (by decide +kernel)
private theorem grid_10_12 : gridBlock 10 12 :=
  gridBoolean_sound 10 12 (by decide +kernel)
private theorem grid_10_13 : gridBlock 10 13 :=
  gridBoolean_sound 10 13 (by decide +kernel)
private theorem grid_10_14 : gridBlock 10 14 :=
  gridBoolean_sound 10 14 (by decide +kernel)
private theorem grid_10_15 : gridBlock 10 15 :=
  gridBoolean_sound 10 15 (by decide +kernel)
private theorem grid_10_16 : gridBlock 10 16 :=
  gridBoolean_sound 10 16 (by decide +kernel)
private theorem grid_11_0 : gridBlock 11 0 :=
  gridBoolean_sound 11 0 (by decide +kernel)
private theorem grid_11_1 : gridBlock 11 1 :=
  gridBoolean_sound 11 1 (by decide +kernel)
private theorem grid_11_2 : gridBlock 11 2 :=
  gridBoolean_sound 11 2 (by decide +kernel)
private theorem grid_11_3 : gridBlock 11 3 :=
  gridBoolean_sound 11 3 (by decide +kernel)
private theorem grid_11_4 : gridBlock 11 4 :=
  gridBoolean_sound 11 4 (by decide +kernel)
private theorem grid_11_5 : gridBlock 11 5 :=
  gridBoolean_sound 11 5 (by decide +kernel)
private theorem grid_11_6 : gridBlock 11 6 :=
  gridBoolean_sound 11 6 (by decide +kernel)
private theorem grid_11_7 : gridBlock 11 7 :=
  gridBoolean_sound 11 7 (by decide +kernel)
private theorem grid_11_8 : gridBlock 11 8 :=
  gridBoolean_sound 11 8 (by decide +kernel)
private theorem grid_11_9 : gridBlock 11 9 :=
  gridBoolean_sound 11 9 (by decide +kernel)
private theorem grid_11_10 : gridBlock 11 10 :=
  gridBoolean_sound 11 10 (by decide +kernel)
private theorem grid_11_11 : gridBlock 11 11 :=
  gridBoolean_sound 11 11 (by decide +kernel)
private theorem grid_11_12 : gridBlock 11 12 :=
  gridBoolean_sound 11 12 (by decide +kernel)
private theorem grid_11_13 : gridBlock 11 13 :=
  gridBoolean_sound 11 13 (by decide +kernel)
private theorem grid_11_14 : gridBlock 11 14 :=
  gridBoolean_sound 11 14 (by decide +kernel)
private theorem grid_11_15 : gridBlock 11 15 :=
  gridBoolean_sound 11 15 (by decide +kernel)
private theorem grid_11_16 : gridBlock 11 16 :=
  gridBoolean_sound 11 16 (by decide +kernel)
private theorem grid_12_0 : gridBlock 12 0 :=
  gridBoolean_sound 12 0 (by decide +kernel)
private theorem grid_12_1 : gridBlock 12 1 :=
  gridBoolean_sound 12 1 (by decide +kernel)
private theorem grid_12_2 : gridBlock 12 2 :=
  gridBoolean_sound 12 2 (by decide +kernel)
private theorem grid_12_3 : gridBlock 12 3 :=
  gridBoolean_sound 12 3 (by decide +kernel)
private theorem grid_12_4 : gridBlock 12 4 :=
  gridBoolean_sound 12 4 (by decide +kernel)
private theorem grid_12_5 : gridBlock 12 5 :=
  gridBoolean_sound 12 5 (by decide +kernel)
private theorem grid_12_6 : gridBlock 12 6 :=
  gridBoolean_sound 12 6 (by decide +kernel)
private theorem grid_12_7 : gridBlock 12 7 :=
  gridBoolean_sound 12 7 (by decide +kernel)
private theorem grid_12_8 : gridBlock 12 8 :=
  gridBoolean_sound 12 8 (by decide +kernel)
private theorem grid_12_9 : gridBlock 12 9 :=
  gridBoolean_sound 12 9 (by decide +kernel)
private theorem grid_12_10 : gridBlock 12 10 :=
  gridBoolean_sound 12 10 (by decide +kernel)
private theorem grid_12_11 : gridBlock 12 11 :=
  gridBoolean_sound 12 11 (by decide +kernel)
private theorem grid_12_12 : gridBlock 12 12 :=
  gridBoolean_sound 12 12 (by decide +kernel)
private theorem grid_12_13 : gridBlock 12 13 :=
  gridBoolean_sound 12 13 (by decide +kernel)
private theorem grid_12_14 : gridBlock 12 14 :=
  gridBoolean_sound 12 14 (by decide +kernel)
private theorem grid_12_15 : gridBlock 12 15 :=
  gridBoolean_sound 12 15 (by decide +kernel)
private theorem grid_12_16 : gridBlock 12 16 :=
  gridBoolean_sound 12 16 (by decide +kernel)
private theorem grid_13_0 : gridBlock 13 0 :=
  gridBoolean_sound 13 0 (by decide +kernel)
private theorem grid_13_1 : gridBlock 13 1 :=
  gridBoolean_sound 13 1 (by decide +kernel)
private theorem grid_13_2 : gridBlock 13 2 :=
  gridBoolean_sound 13 2 (by decide +kernel)
private theorem grid_13_3 : gridBlock 13 3 :=
  gridBoolean_sound 13 3 (by decide +kernel)
private theorem grid_13_4 : gridBlock 13 4 :=
  gridBoolean_sound 13 4 (by decide +kernel)
private theorem grid_13_5 : gridBlock 13 5 :=
  gridBoolean_sound 13 5 (by decide +kernel)
private theorem grid_13_6 : gridBlock 13 6 :=
  gridBoolean_sound 13 6 (by decide +kernel)
private theorem grid_13_7 : gridBlock 13 7 :=
  gridBoolean_sound 13 7 (by decide +kernel)
private theorem grid_13_8 : gridBlock 13 8 :=
  gridBoolean_sound 13 8 (by decide +kernel)
private theorem grid_13_9 : gridBlock 13 9 :=
  gridBoolean_sound 13 9 (by decide +kernel)
private theorem grid_13_10 : gridBlock 13 10 :=
  gridBoolean_sound 13 10 (by decide +kernel)
private theorem grid_13_11 : gridBlock 13 11 :=
  gridBoolean_sound 13 11 (by decide +kernel)
private theorem grid_13_12 : gridBlock 13 12 :=
  gridBoolean_sound 13 12 (by decide +kernel)
private theorem grid_13_13 : gridBlock 13 13 :=
  gridBoolean_sound 13 13 (by decide +kernel)
private theorem grid_13_14 : gridBlock 13 14 :=
  gridBoolean_sound 13 14 (by decide +kernel)
private theorem grid_13_15 : gridBlock 13 15 :=
  gridBoolean_sound 13 15 (by decide +kernel)
private theorem grid_13_16 : gridBlock 13 16 :=
  gridBoolean_sound 13 16 (by decide +kernel)
private theorem grid_14_0 : gridBlock 14 0 :=
  gridBoolean_sound 14 0 (by decide +kernel)
private theorem grid_14_1 : gridBlock 14 1 :=
  gridBoolean_sound 14 1 (by decide +kernel)
private theorem grid_14_2 : gridBlock 14 2 :=
  gridBoolean_sound 14 2 (by decide +kernel)
private theorem grid_14_3 : gridBlock 14 3 :=
  gridBoolean_sound 14 3 (by decide +kernel)
private theorem grid_14_4 : gridBlock 14 4 :=
  gridBoolean_sound 14 4 (by decide +kernel)
private theorem grid_14_5 : gridBlock 14 5 :=
  gridBoolean_sound 14 5 (by decide +kernel)
private theorem grid_14_6 : gridBlock 14 6 :=
  gridBoolean_sound 14 6 (by decide +kernel)
private theorem grid_14_7 : gridBlock 14 7 :=
  gridBoolean_sound 14 7 (by decide +kernel)
private theorem grid_14_8 : gridBlock 14 8 :=
  gridBoolean_sound 14 8 (by decide +kernel)
private theorem grid_14_9 : gridBlock 14 9 :=
  gridBoolean_sound 14 9 (by decide +kernel)
private theorem grid_14_10 : gridBlock 14 10 :=
  gridBoolean_sound 14 10 (by decide +kernel)
private theorem grid_14_11 : gridBlock 14 11 :=
  gridBoolean_sound 14 11 (by decide +kernel)
private theorem grid_14_12 : gridBlock 14 12 :=
  gridBoolean_sound 14 12 (by decide +kernel)
private theorem grid_14_13 : gridBlock 14 13 :=
  gridBoolean_sound 14 13 (by decide +kernel)
private theorem grid_14_14 : gridBlock 14 14 :=
  gridBoolean_sound 14 14 (by decide +kernel)
private theorem grid_14_15 : gridBlock 14 15 :=
  gridBoolean_sound 14 15 (by decide +kernel)
private theorem grid_14_16 : gridBlock 14 16 :=
  gridBoolean_sound 14 16 (by decide +kernel)
private theorem grid_15_0 : gridBlock 15 0 :=
  gridBoolean_sound 15 0 (by decide +kernel)
private theorem grid_15_1 : gridBlock 15 1 :=
  gridBoolean_sound 15 1 (by decide +kernel)
private theorem grid_15_2 : gridBlock 15 2 :=
  gridBoolean_sound 15 2 (by decide +kernel)
private theorem grid_15_3 : gridBlock 15 3 :=
  gridBoolean_sound 15 3 (by decide +kernel)
private theorem grid_15_4 : gridBlock 15 4 :=
  gridBoolean_sound 15 4 (by decide +kernel)
private theorem grid_15_5 : gridBlock 15 5 :=
  gridBoolean_sound 15 5 (by decide +kernel)
private theorem grid_15_6 : gridBlock 15 6 :=
  gridBoolean_sound 15 6 (by decide +kernel)
private theorem grid_15_7 : gridBlock 15 7 :=
  gridBoolean_sound 15 7 (by decide +kernel)
private theorem grid_15_8 : gridBlock 15 8 :=
  gridBoolean_sound 15 8 (by decide +kernel)
private theorem grid_15_9 : gridBlock 15 9 :=
  gridBoolean_sound 15 9 (by decide +kernel)
private theorem grid_15_10 : gridBlock 15 10 :=
  gridBoolean_sound 15 10 (by decide +kernel)
private theorem grid_15_11 : gridBlock 15 11 :=
  gridBoolean_sound 15 11 (by decide +kernel)
private theorem grid_15_12 : gridBlock 15 12 :=
  gridBoolean_sound 15 12 (by decide +kernel)
private theorem grid_15_13 : gridBlock 15 13 :=
  gridBoolean_sound 15 13 (by decide +kernel)
private theorem grid_15_14 : gridBlock 15 14 :=
  gridBoolean_sound 15 14 (by decide +kernel)
private theorem grid_15_15 : gridBlock 15 15 :=
  gridBoolean_sound 15 15 (by decide +kernel)
private theorem grid_15_16 : gridBlock 15 16 :=
  gridBoolean_sound 15 16 (by decide +kernel)
private theorem grid_16_0 : gridBlock 16 0 :=
  gridBoolean_sound 16 0 (by decide +kernel)
private theorem grid_16_1 : gridBlock 16 1 :=
  gridBoolean_sound 16 1 (by decide +kernel)
private theorem grid_16_2 : gridBlock 16 2 :=
  gridBoolean_sound 16 2 (by decide +kernel)
private theorem grid_16_3 : gridBlock 16 3 :=
  gridBoolean_sound 16 3 (by decide +kernel)
private theorem grid_16_4 : gridBlock 16 4 :=
  gridBoolean_sound 16 4 (by decide +kernel)
private theorem grid_16_5 : gridBlock 16 5 :=
  gridBoolean_sound 16 5 (by decide +kernel)
private theorem grid_16_6 : gridBlock 16 6 :=
  gridBoolean_sound 16 6 (by decide +kernel)
private theorem grid_16_7 : gridBlock 16 7 :=
  gridBoolean_sound 16 7 (by decide +kernel)
private theorem grid_16_8 : gridBlock 16 8 :=
  gridBoolean_sound 16 8 (by decide +kernel)
private theorem grid_16_9 : gridBlock 16 9 :=
  gridBoolean_sound 16 9 (by decide +kernel)
private theorem grid_16_10 : gridBlock 16 10 :=
  gridBoolean_sound 16 10 (by decide +kernel)
private theorem grid_16_11 : gridBlock 16 11 :=
  gridBoolean_sound 16 11 (by decide +kernel)
private theorem grid_16_12 : gridBlock 16 12 :=
  gridBoolean_sound 16 12 (by decide +kernel)
private theorem grid_16_13 : gridBlock 16 13 :=
  gridBoolean_sound 16 13 (by decide +kernel)
private theorem grid_16_14 : gridBlock 16 14 :=
  gridBoolean_sound 16 14 (by decide +kernel)
private theorem grid_16_15 : gridBlock 16 15 :=
  gridBoolean_sound 16 15 (by decide +kernel)
private theorem grid_16_16 : gridBlock 16 16 :=
  gridBoolean_sound 16 16 (by decide +kernel)
private theorem grid_0 (b : Fin 17) : gridBlock 0 b := by
  fin_cases b
  · exact grid_0_0
  · exact grid_0_1
  · exact grid_0_2
  · exact grid_0_3
  · exact grid_0_4
  · exact grid_0_5
  · exact grid_0_6
  · exact grid_0_7
  · exact grid_0_8
  · exact grid_0_9
  · exact grid_0_10
  · exact grid_0_11
  · exact grid_0_12
  · exact grid_0_13
  · exact grid_0_14
  · exact grid_0_15
  · exact grid_0_16
private theorem grid_1 (b : Fin 17) : gridBlock 1 b := by
  fin_cases b
  · exact grid_1_0
  · exact grid_1_1
  · exact grid_1_2
  · exact grid_1_3
  · exact grid_1_4
  · exact grid_1_5
  · exact grid_1_6
  · exact grid_1_7
  · exact grid_1_8
  · exact grid_1_9
  · exact grid_1_10
  · exact grid_1_11
  · exact grid_1_12
  · exact grid_1_13
  · exact grid_1_14
  · exact grid_1_15
  · exact grid_1_16
private theorem grid_2 (b : Fin 17) : gridBlock 2 b := by
  fin_cases b
  · exact grid_2_0
  · exact grid_2_1
  · exact grid_2_2
  · exact grid_2_3
  · exact grid_2_4
  · exact grid_2_5
  · exact grid_2_6
  · exact grid_2_7
  · exact grid_2_8
  · exact grid_2_9
  · exact grid_2_10
  · exact grid_2_11
  · exact grid_2_12
  · exact grid_2_13
  · exact grid_2_14
  · exact grid_2_15
  · exact grid_2_16
private theorem grid_3 (b : Fin 17) : gridBlock 3 b := by
  fin_cases b
  · exact grid_3_0
  · exact grid_3_1
  · exact grid_3_2
  · exact grid_3_3
  · exact grid_3_4
  · exact grid_3_5
  · exact grid_3_6
  · exact grid_3_7
  · exact grid_3_8
  · exact grid_3_9
  · exact grid_3_10
  · exact grid_3_11
  · exact grid_3_12
  · exact grid_3_13
  · exact grid_3_14
  · exact grid_3_15
  · exact grid_3_16
private theorem grid_4 (b : Fin 17) : gridBlock 4 b := by
  fin_cases b
  · exact grid_4_0
  · exact grid_4_1
  · exact grid_4_2
  · exact grid_4_3
  · exact grid_4_4
  · exact grid_4_5
  · exact grid_4_6
  · exact grid_4_7
  · exact grid_4_8
  · exact grid_4_9
  · exact grid_4_10
  · exact grid_4_11
  · exact grid_4_12
  · exact grid_4_13
  · exact grid_4_14
  · exact grid_4_15
  · exact grid_4_16
private theorem grid_5 (b : Fin 17) : gridBlock 5 b := by
  fin_cases b
  · exact grid_5_0
  · exact grid_5_1
  · exact grid_5_2
  · exact grid_5_3
  · exact grid_5_4
  · exact grid_5_5
  · exact grid_5_6
  · exact grid_5_7
  · exact grid_5_8
  · exact grid_5_9
  · exact grid_5_10
  · exact grid_5_11
  · exact grid_5_12
  · exact grid_5_13
  · exact grid_5_14
  · exact grid_5_15
  · exact grid_5_16
private theorem grid_6 (b : Fin 17) : gridBlock 6 b := by
  fin_cases b
  · exact grid_6_0
  · exact grid_6_1
  · exact grid_6_2
  · exact grid_6_3
  · exact grid_6_4
  · exact grid_6_5
  · exact grid_6_6
  · exact grid_6_7
  · exact grid_6_8
  · exact grid_6_9
  · exact grid_6_10
  · exact grid_6_11
  · exact grid_6_12
  · exact grid_6_13
  · exact grid_6_14
  · exact grid_6_15
  · exact grid_6_16
private theorem grid_7 (b : Fin 17) : gridBlock 7 b := by
  fin_cases b
  · exact grid_7_0
  · exact grid_7_1
  · exact grid_7_2
  · exact grid_7_3
  · exact grid_7_4
  · exact grid_7_5
  · exact grid_7_6
  · exact grid_7_7
  · exact grid_7_8
  · exact grid_7_9
  · exact grid_7_10
  · exact grid_7_11
  · exact grid_7_12
  · exact grid_7_13
  · exact grid_7_14
  · exact grid_7_15
  · exact grid_7_16
private theorem grid_8 (b : Fin 17) : gridBlock 8 b := by
  fin_cases b
  · exact grid_8_0
  · exact grid_8_1
  · exact grid_8_2
  · exact grid_8_3
  · exact grid_8_4
  · exact grid_8_5
  · exact grid_8_6
  · exact grid_8_7
  · exact grid_8_8
  · exact grid_8_9
  · exact grid_8_10
  · exact grid_8_11
  · exact grid_8_12
  · exact grid_8_13
  · exact grid_8_14
  · exact grid_8_15
  · exact grid_8_16
private theorem grid_9 (b : Fin 17) : gridBlock 9 b := by
  fin_cases b
  · exact grid_9_0
  · exact grid_9_1
  · exact grid_9_2
  · exact grid_9_3
  · exact grid_9_4
  · exact grid_9_5
  · exact grid_9_6
  · exact grid_9_7
  · exact grid_9_8
  · exact grid_9_9
  · exact grid_9_10
  · exact grid_9_11
  · exact grid_9_12
  · exact grid_9_13
  · exact grid_9_14
  · exact grid_9_15
  · exact grid_9_16
private theorem grid_10 (b : Fin 17) : gridBlock 10 b := by
  fin_cases b
  · exact grid_10_0
  · exact grid_10_1
  · exact grid_10_2
  · exact grid_10_3
  · exact grid_10_4
  · exact grid_10_5
  · exact grid_10_6
  · exact grid_10_7
  · exact grid_10_8
  · exact grid_10_9
  · exact grid_10_10
  · exact grid_10_11
  · exact grid_10_12
  · exact grid_10_13
  · exact grid_10_14
  · exact grid_10_15
  · exact grid_10_16
private theorem grid_11 (b : Fin 17) : gridBlock 11 b := by
  fin_cases b
  · exact grid_11_0
  · exact grid_11_1
  · exact grid_11_2
  · exact grid_11_3
  · exact grid_11_4
  · exact grid_11_5
  · exact grid_11_6
  · exact grid_11_7
  · exact grid_11_8
  · exact grid_11_9
  · exact grid_11_10
  · exact grid_11_11
  · exact grid_11_12
  · exact grid_11_13
  · exact grid_11_14
  · exact grid_11_15
  · exact grid_11_16
private theorem grid_12 (b : Fin 17) : gridBlock 12 b := by
  fin_cases b
  · exact grid_12_0
  · exact grid_12_1
  · exact grid_12_2
  · exact grid_12_3
  · exact grid_12_4
  · exact grid_12_5
  · exact grid_12_6
  · exact grid_12_7
  · exact grid_12_8
  · exact grid_12_9
  · exact grid_12_10
  · exact grid_12_11
  · exact grid_12_12
  · exact grid_12_13
  · exact grid_12_14
  · exact grid_12_15
  · exact grid_12_16
private theorem grid_13 (b : Fin 17) : gridBlock 13 b := by
  fin_cases b
  · exact grid_13_0
  · exact grid_13_1
  · exact grid_13_2
  · exact grid_13_3
  · exact grid_13_4
  · exact grid_13_5
  · exact grid_13_6
  · exact grid_13_7
  · exact grid_13_8
  · exact grid_13_9
  · exact grid_13_10
  · exact grid_13_11
  · exact grid_13_12
  · exact grid_13_13
  · exact grid_13_14
  · exact grid_13_15
  · exact grid_13_16
private theorem grid_14 (b : Fin 17) : gridBlock 14 b := by
  fin_cases b
  · exact grid_14_0
  · exact grid_14_1
  · exact grid_14_2
  · exact grid_14_3
  · exact grid_14_4
  · exact grid_14_5
  · exact grid_14_6
  · exact grid_14_7
  · exact grid_14_8
  · exact grid_14_9
  · exact grid_14_10
  · exact grid_14_11
  · exact grid_14_12
  · exact grid_14_13
  · exact grid_14_14
  · exact grid_14_15
  · exact grid_14_16
private theorem grid_15 (b : Fin 17) : gridBlock 15 b := by
  fin_cases b
  · exact grid_15_0
  · exact grid_15_1
  · exact grid_15_2
  · exact grid_15_3
  · exact grid_15_4
  · exact grid_15_5
  · exact grid_15_6
  · exact grid_15_7
  · exact grid_15_8
  · exact grid_15_9
  · exact grid_15_10
  · exact grid_15_11
  · exact grid_15_12
  · exact grid_15_13
  · exact grid_15_14
  · exact grid_15_15
  · exact grid_15_16
private theorem grid_16 (b : Fin 17) : gridBlock 16 b := by
  fin_cases b
  · exact grid_16_0
  · exact grid_16_1
  · exact grid_16_2
  · exact grid_16_3
  · exact grid_16_4
  · exact grid_16_5
  · exact grid_16_6
  · exact grid_16_7
  · exact grid_16_8
  · exact grid_16_9
  · exact grid_16_10
  · exact grid_16_11
  · exact grid_16_12
  · exact grid_16_13
  · exact grid_16_14
  · exact grid_16_15
  · exact grid_16_16
private theorem all_grid (a b : Fin 17) : gridBlock a b := by
  fin_cases a
  · exact grid_0 b
  · exact grid_1 b
  · exact grid_2 b
  · exact grid_3 b
  · exact grid_4 b
  · exact grid_5 b
  · exact grid_6 b
  · exact grid_7 b
  · exact grid_8 b
  · exact grid_9 b
  · exact grid_10 b
  · exact grid_11 b
  · exact grid_12 b
  · exact grid_13 b
  · exact grid_14 b
  · exact grid_15 b
  · exact grid_16 b

private theorem grid_ok (u v : CornerId) : gridCheck u v := by
  let a:Fin 17:=⟨u.val/8,by have z:=u.isLt; omega⟩
  let b:Fin 17:=⟨v.val/8,by have z:=v.isLt; omega⟩
  let i:Fin 8:=⟨u.val%8,Nat.mod_lt _ (by decide)⟩
  let j:Fin 8:=⟨v.val%8,Nat.mod_lt _ (by decide)⟩
  have ea : 8*a.val+i.val=u.val := by dsimp [a,i]; omega
  have eb : 8*b.val+j.val=v.val := by dsimp [b,j]; omega
  have hu : 8*a.val+i.val<133 := ea.trans_lt u.isLt
  have hv : 8*b.val+j.val<133 := eb.trans_lt v.isLt
  have eu : (⟨8*a.val+i.val,hu⟩:CornerId)=u := Fin.ext ea
  have ev : (⟨8*b.val+j.val,hv⟩:CornerId)=v := Fin.ext eb
  have z:=all_grid a b i j hu hv
  rwa [eu,ev] at z

private theorem floorIn {s : R148LiteralMacroVertexOracle.Address} {n : ℕ} {x : R4}
    (hx : x∈macroCarrier s n) : floorVertex x∈macroVertices s n := by
  obtain ⟨t,ht,z⟩:=hx
  exact Finset.mem_biUnion.mpr ⟨t,ht,floorVertex_mem z⟩

private theorem cornerPoint {s : R148LiteralMacroVertexOracle.Address} {n : ℕ} {w : Z4}
    (hw : w∈macroVertices s n) : latticeVec w∈macroCarrier s n := by
  obtain ⟨t,ht,z⟩:=Finset.mem_biUnion.mp hw
  exact ⟨t,ht,latticeVec_mem_facet z⟩

private theorem moved_corners (q : Z4) (j : Fin 4) (w : Z4) :
    w∈macroVertices (q,j) 4 ↔ w-linearIter q 4∈wallVertices j := by
  simpa only [translateRoot,add_zero,corners_real] using mem_macroVertices_translate q ((0:Z4),j) 4 w

theorem common_corner_forces_registration (c : Context) (h : ℝ) (hc : InInterval c h)
    (q : Z4) (j : Fin 4) (hj : 0≤h+height q ∧ h+height q < R148SteppedSurfaceProjection.weight j)
    (w : Z4) (hl : w∈macroVertices (0,sourceColour c) 4) (hr : w∈macroVertices (q,j) 4) :
    ∃k : Fin 37, Kernel.carryVector k=q ∧ mark c k j=true := by
  rw [corners_real] at hl
  obtain ⟨u,hu,huw⟩ := Finset.mem_image.mp hl
  obtain ⟨v,hv,hvw⟩ := Finset.mem_image.mp ((moved_corners _ _ _).mp hr)
  have hcu := of_decide_eq_true (List.mem_filter.mp (List.mem_toFinset.mp hu)).2
  have hcv := of_decide_eq_true (List.mem_filter.mp (List.mem_toFinset.mp hv)).2
  have diff : (corners u).2-(corners v).2=linearIter q 4 := by rw [huw,hvw]; abel
  have s : CertifiedMove (sourceColour c) q j := by
    have t:=grid_ok u v
    simpa only [gridCheck,hcu,hcv,diff,previous_root] using t
  have hi:=interval_in_source c h hc
  rcases s with none|none|⟨k,hk,rk⟩
  · have bounds := (height_bounds (q+unitVec (sourceColour c))).2
    rw [height_addition,height_unitVec] at bounds
    have ub : (highHeight (q+unitVec (sourceColour c)):ℝ)≤0 := by exact_mod_cast none
    linarith [hi.2,hj.1]
  · have bounds := (height_bounds (unitVec j-q)).2
    rw [height_subtraction,height_unitVec] at bounds
    have ub : (highHeight (unitVec j-q):ℝ)≤0 := by exact_mod_cast none
    linarith [hi.1,hj.2]
  · refine ⟨k,hk,(mark_iff c k j h hc).mpr ⟨rk,?_⟩⟩
    simpa only [hk] using hj

theorem any_displacement_marked (c : Context) (h : ℝ) (hc : InInterval c h)
    (q : Z4) (j : Fin 4) (hj : 0≤h+height q ∧ h+height q < R148SteppedSurfaceProjection.weight j)
    {x : R4} (hl : x∈macroCarrier (0,sourceColour c) 4) (hr : x∈macroCarrier (q,j) 4) :
    ∃k : Fin 37, Kernel.carryVector k=q ∧ mark c k j=true :=
  common_corner_forces_registration c h hc q j hj (floorVertex x) (floorIn hl) (floorIn hr)

def witness : Fin 4 → Fin 37 → Fin 4 → Z4 := ![![![![0,0,0,0],![0,0,0,0],![0,0,2,1],![0,0,0,0]],![![0,1,0,0],![0,0,0,0],![0,1,-1,0],![0,1,0,-1]],![![0,0,0,0],![0,0,0,2],![0,1,-1,2],![0,1,0,1]],![![0,1,2,-1],![0,0,2,-1],![0,1,1,-1],![0,0,0,0]],![![0,0,0,0],![0,0,2,-1],![0,1,1,-1],![0,1,2,-1]],![![0,0,0,0],![0,2,-1,0],![0,0,0,0],![0,0,0,0]],![![0,0,0,0],![0,2,-1,2],![0,0,0,0],![0,0,0,0]],![![0,0,0,0],![0,2,-1,0],![0,0,0,0],![0,0,0,0]],![![0,0,0,0],![0,2,-1,0],![0,0,0,0],![0,0,0,0]],![![0,0,0,0],![0,2,1,-1],![0,0,0,0],![0,0,0,0]],![![1,0,0,0],![0,0,0,0],![0,0,0,0],![0,0,0,0]],![![0,0,0,2],![0,0,0,0],![0,0,0,0],![0,0,0,0]],![![1,0,2,-1],![0,0,0,0],![0,0,0,0],![0,0,0,0]],![![0,0,2,-1],![0,0,0,0],![0,0,0,0],![0,0,0,0]],![![0,0,2,1],![0,0,0,0],![0,0,0,0],![0,0,0,0]],![![1,0,0,0],![0,0,0,0],![0,0,0,0],![0,0,0,0]],![![0,0,0,2],![1,0,0,2],![0,0,0,0],![1,1,-1,2]],![![1,0,0,0],![0,0,0,0],![0,0,0,0],![0,0,0,0]],![![0,0,0,0],![1,0,0,0],![1,0,0,0],![1,0,0,0]],![![0,0,0,2],![0,0,0,2],![0,0,0,2],![0,0,0,1]],![![0,0,2,-1],![1,0,2,-1],![1,0,1,-1],![0,0,0,0]],![![0,0,2,-1],![0,0,2,-1],![0,0,1,-1],![0,0,2,-1]],![![1,2,-1,0],![0,0,0,0],![0,0,0,0],![0,0,0,0]],![![0,2,-1,0],![1,1,-1,0],![0,0,0,0],![0,0,0,0]],![![0,2,-1,2],![0,1,-1,2],![0,0,0,0],![0,0,0,0]],![![0,2,-1,0],![1,1,-1,0],![1,2,-1,0],![0,0,0,0]],![![0,2,-1,0],![0,1,-1,0],![0,2,-1,0],![0,2,-1,0]],![![0,0,0,0],![0,0,0,0],![0,0,0,0],![0,0,0,0]],![![0,0,0,0],![0,0,0,0],![0,0,0,0],![0,0,0,0]],![![0,0,0,0],![0,0,0,0],![0,0,0,0],![0,0,0,0]],![![0,0,0,0],![0,0,0,0],![0,0,0,0],![0,0,0,0]],![![0,0,0,0],![0,0,0,0],![0,0,0,0],![0,0,0,0]],![![0,0,0,0],![0,0,0,0],![0,0,0,0],![0,0,0,0]],![![1,0,0,2],![0,0,0,0],![0,0,0,0],![0,0,0,0]],![![0,0,0,0],![0,0,0,0],![0,0,0,0],![0,0,0,0]],![![1,0,0,0],![0,0,0,0],![0,0,0,0],![0,0,0,0]],![![0,0,0,0],![0,0,0,0],![0,0,0,0],![0,0,0,0]]],![![![0,0,0,0],![0,0,0,0],![0,0,0,0],![0,0,0,0]],![![0,0,0,0],![1,0,0,0],![0,0,0,0],![0,0,0,0]],![![0,0,0,0],![0,0,0,0],![0,0,0,0],![0,0,0,0]],![![0,0,0,0],![1,0,2,-1],![0,0,0,0],![0,0,0,0]],![![0,0,0,0],![0,0,0,0],![0,0,0,0],![0,0,0,0]],![![0,0,0,0],![0,0,0,0],![0,0,0,0],![0,0,0,0]],![![0,0,0,0],![0,0,0,0],![0,0,0,0],![0,0,0,0]],![![0,0,0,0],![0,0,0,0],![0,0,0,0],![0,0,0,0]],![![0,0,0,0],![0,0,0,0],![0,0,0,0],![0,0,0,0]],![![0,0,0,0],![0,0,0,0],![0,0,0,0],![0,0,0,0]],![![1,-1,0,0],![0,0,0,0],![2,-1,0,0],![2,-1,1,-1]],![![1,-1,0,2],![0,0,0,0],![1,-1,0,2],![1,-1,1,1]],![![1,-1,2,-1],![0,0,0,0],![2,-1,2,-1],![0,0,0,0]],![![1,-1,2,-1],![0,0,0,0],![1,-1,2,-1],![0,0,0,0]],![![0,0,0,0],![0,0,0,0],![1,-1,2,1],![0,0,0,0]],![![1,0,0,0],![2,-1,0,0],![0,0,0,0],![0,0,0,0]],![![1,0,0,2],![1,-1,0,2],![0,0,0,0],![0,0,0,0]],![![1,0,0,0],![2,-1,0,0],![2,0,0,0],![0,0,0,0]],![![1,0,0,0],![1,-1,0,0],![1,0,0,0],![1,0,0,0]],![![0,0,0,0],![1,-1,0,2],![1,0,0,2],![1,0,0,1]],![![1,0,2,-1],![1,-1,2,-1],![1,0,1,-1],![0,0,0,0]],![![0,0,0,0],![1,-1,2,-1],![1,0,1,-1],![1,0,2,-1]],![![0,0,0,0],![0,0,0,0],![0,0,0,0],![0,0,0,0]],![![0,0,0,0],![0,0,0,0],![0,0,0,0],![0,0,0,0]],![![0,0,0,0],![0,0,0,0],![0,0,0,0],![0,0,0,0]],![![0,0,0,0],![0,0,0,0],![0,0,0,0],![0,0,0,0]],![![0,0,0,0],![0,0,0,0],![0,0,0,0],![0,0,0,0]],![![2,-1,0,2],![0,0,0,0],![0,0,0,0],![0,0,0,0]],![![2,-1,0,0],![0,0,0,0],![0,0,0,0],![0,0,0,0]],![![1,-1,0,2],![0,0,0,0],![0,0,0,0],![0,0,0,0]],![![2,-1,2,-1],![0,0,0,0],![0,0,0,0],![0,0,0,0]],![![1,-1,2,-1],![0,0,0,0],![0,0,0,0],![0,0,0,0]],![![2,-1,0,0],![0,0,0,0],![0,0,0,0],![0,0,0,0]],![![1,-1,0,2],![2,-1,0,2],![0,0,0,0],![0,0,0,0]],![![2,-1,0,0],![0,0,0,0],![0,0,0,0],![0,0,0,0]],![![1,-1,0,0],![2,-1,0,0],![2,-1,0,0],![2,-1,0,0]],![![0,0,0,0],![0,0,0,0],![0,0,0,0],![0,0,0,0]]],![![![0,0,0,0],![0,0,0,0],![0,0,0,0],![0,0,0,0]],![![0,0,0,0],![1,0,0,0],![1,1,-1,0],![1,1,0,0]],![![0,0,0,0],![0,0,0,0],![0,0,0,0],![0,0,0,0]],![![0,0,0,0],![0,0,0,0],![0,0,0,0],![0,0,0,0]],![![0,0,0,0],![0,0,0,0],![0,0,0,0],![0,0,0,0]],![![0,0,0,0],![0,0,0,0],![0,0,0,0],![0,0,0,0]],![![0,0,0,0],![0,0,0,0],![0,0,0,0],![0,0,0,0]],![![0,0,0,0],![0,0,0,0],![0,0,0,0],![0,0,0,0]],![![0,0,0,0],![0,0,0,0],![0,0,0,0],![0,0,0,0]],![![0,0,0,0],![0,0,0,0],![0,0,0,0],![0,0,0,0]],![![1,0,0,0],![0,0,0,0],![0,0,0,0],![0,0,0,0]],![![1,0,0,2],![0,0,0,0],![0,0,0,0],![0,0,0,0]],![![0,0,0,0],![0,0,0,0],![0,0,0,0],![0,0,0,0]],![![0,0,0,0],![0,0,0,0],![0,0,0,0],![0,0,0,0]],![![0,0,0,0],![0,0,0,0],![0,0,0,0],![0,0,0,0]],![![1,0,-1,0],![2,0,-1,0],![0,0,0,0],![2,0,-1,0]],![![1,0,-1,2],![1,0,-1,2],![0,0,0,0],![1,0,-1,2]],![![1,0,0,0],![2,0,0,0],![2,0,-1,0],![0,0,0,0]],![![1,0,0,0],![1,0,0,0],![1,0,-1,0],![1,0,0,0]],![![0,0,0,0],![1,0,0,2],![1,0,-1,2],![1,0,0,1]],![![0,0,0,0],![0,0,0,0],![0,0,0,0],![0,0,0,0]],![![0,0,0,0],![0,0,0,0],![0,0,0,0],![0,0,0,0]],![![0,0,0,0],![2,1,-1,0],![0,0,0,0],![0,0,0,0]],![![0,0,0,0],![1,1,-1,0],![0,0,0,0],![0,0,0,0]],![![0,0,0,0],![1,1,-1,2],![0,0,0,0],![0,0,0,0]],![![0,0,0,0],![1,1,-1,0],![0,0,0,0],![0,0,0,0]],![![0,0,0,0],![1,1,-1,0],![0,0,0,0],![0,0,0,0]],![![0,0,0,0],![0,0,0,0],![0,0,0,0],![0,0,0,0]],![![0,0,0,0],![0,0,0,0],![0,0,0,0],![0,0,0,0]],![![0,0,0,0],![0,0,0,0],![0,0,0,0],![0,0,0,0]],![![0,0,0,0],![0,0,0,0],![0,0,0,0],![0,0,0,0]],![![0,0,0,0],![0,0,0,0],![0,0,0,0],![0,0,0,0]],![![2,0,-1,0],![0,0,0,0],![0,0,0,0],![0,0,0,0]],![![1,0,-1,2],![0,0,0,0],![0,0,0,0],![2,0,-1,2]],![![2,0,-1,0],![0,0,0,0],![0,0,0,0],![0,0,0,0]],![![1,0,-1,0],![0,0,0,0],![2,0,-1,0],![2,0,0,0]],![![2,1,-1,0],![0,0,0,0],![0,0,0,0],![0,0,0,0]]],![![![0,0,0,0],![0,0,0,0],![0,0,0,0],![0,0,0,0]],![![0,0,0,0],![1,0,0,0],![1,1,0,0],![1,1,0,-1]],![![0,0,0,0],![0,0,0,0],![0,0,0,0],![0,0,0,0]],![![0,0,0,0],![0,0,0,0],![1,1,1,-1],![0,0,0,0]],![![0,0,0,0],![0,0,0,0],![0,0,0,0],![0,0,0,0]],![![0,0,0,0],![0,0,0,0],![0,0,0,0],![0,0,0,0]],![![0,0,0,0],![0,0,0,0],![0,0,0,0],![0,0,0,0]],![![0,0,0,0],![0,0,0,0],![0,0,0,0],![0,0,0,0]],![![0,0,0,0],![0,0,0,0],![0,0,0,0],![0,0,0,0]],![![0,0,0,0],![0,0,0,0],![0,0,0,0],![0,0,0,0]],![![1,0,0,0],![0,0,0,0],![0,0,0,0],![0,0,0,0]],![![0,0,0,0],![0,0,0,0],![0,0,0,0],![0,0,0,0]],![![0,0,0,0],![0,0,0,0],![0,0,0,0],![0,0,0,0]],![![0,0,0,0],![0,0,0,0],![0,0,0,0],![0,0,0,0]],![![0,0,0,0],![0,0,0,0],![0,0,0,0],![0,0,0,0]],![![1,0,0,0],![2,0,0,0],![0,0,0,0],![0,0,0,0]],![![0,0,0,0],![0,0,0,0],![0,0,0,0],![0,0,0,0]],![![1,0,0,-1],![2,0,0,-1],![2,0,0,-1],![0,0,0,0]],![![1,0,0,0],![1,0,0,0],![1,0,0,0],![1,0,0,-1]],![![0,0,0,0],![0,0,0,0],![0,0,0,0],![0,0,0,0]],![![1,1,1,-1],![0,0,0,0],![1,0,1,-1],![0,0,0,0]],![![0,0,0,0],![0,0,0,0],![1,0,1,-1],![0,0,0,0]],![![0,0,0,0],![0,0,0,0],![0,0,0,0],![0,0,0,0]],![![0,0,0,0],![0,0,0,0],![0,0,0,0],![0,0,0,0]],![![0,0,0,0],![0,0,0,0],![0,0,0,0],![0,0,0,0]],![![0,0,0,0],![1,1,0,-1],![0,0,0,0],![0,0,0,0]],![![0,0,0,0],![1,1,0,-1],![0,0,0,0],![0,0,0,0]],![![0,0,0,0],![0,0,0,0],![0,0,0,0],![0,0,0,0]],![![0,0,0,0],![0,0,0,0],![0,0,0,0],![0,0,0,0]],![![0,0,0,0],![0,0,0,0],![0,0,0,0],![0,0,0,0]],![![0,0,0,0],![0,0,0,0],![0,0,0,0],![0,0,0,0]],![![0,0,0,0],![0,0,0,0],![0,0,0,0],![0,0,0,0]],![![2,0,0,0],![0,0,0,0],![0,0,0,0],![0,0,0,0]],![![0,0,0,0],![0,0,0,0],![0,0,0,0],![0,0,0,0]],![![2,0,0,-1],![0,0,0,0],![0,0,0,0],![0,0,0,0]],![![1,0,0,-1],![0,0,0,0],![2,0,0,0],![2,0,0,-1]],![![0,0,0,0],![0,0,0,0],![0,0,0,0],![0,0,0,0]]]]
private def witnessOk (i : Fin 4) (k : Fin 37) (j : Fin 4) : Prop := Kernel.rank (i,k,j)=0 →
  witness i k j∈wallVertices i ∧ witness i k j-linearIter (Kernel.carryVector k) 4∈wallVertices j
private instance (i : Fin 4) (k : Fin 37) (j : Fin 4) : Decidable (witnessOk i k j) := by unfold witnessOk; infer_instance
private theorem wit_0_0 : ∀j : Fin 4, witnessOk 0 0 j := by decide +kernel
private theorem wit_0_1 : ∀j : Fin 4, witnessOk 0 1 j := by decide +kernel
private theorem wit_0_2 : ∀j : Fin 4, witnessOk 0 2 j := by decide +kernel
private theorem wit_0_3 : ∀j : Fin 4, witnessOk 0 3 j := by decide +kernel
private theorem wit_0_4 : ∀j : Fin 4, witnessOk 0 4 j := by decide +kernel
private theorem wit_0_5 : ∀j : Fin 4, witnessOk 0 5 j := by decide +kernel
private theorem wit_0_6 : ∀j : Fin 4, witnessOk 0 6 j := by decide +kernel
private theorem wit_0_7 : ∀j : Fin 4, witnessOk 0 7 j := by decide +kernel
private theorem wit_0_8 : ∀j : Fin 4, witnessOk 0 8 j := by decide +kernel
private theorem wit_0_9 : ∀j : Fin 4, witnessOk 0 9 j := by decide +kernel
private theorem wit_0_10 : ∀j : Fin 4, witnessOk 0 10 j := by decide +kernel
private theorem wit_0_11 : ∀j : Fin 4, witnessOk 0 11 j := by decide +kernel
private theorem wit_0_12 : ∀j : Fin 4, witnessOk 0 12 j := by decide +kernel
private theorem wit_0_13 : ∀j : Fin 4, witnessOk 0 13 j := by decide +kernel
private theorem wit_0_14 : ∀j : Fin 4, witnessOk 0 14 j := by decide +kernel
private theorem wit_0_15 : ∀j : Fin 4, witnessOk 0 15 j := by decide +kernel
private theorem wit_0_16 : ∀j : Fin 4, witnessOk 0 16 j := by decide +kernel
private theorem wit_0_17 : ∀j : Fin 4, witnessOk 0 17 j := by decide +kernel
private theorem wit_0_18 : ∀j : Fin 4, witnessOk 0 18 j := by decide +kernel
private theorem wit_0_19 : ∀j : Fin 4, witnessOk 0 19 j := by decide +kernel
private theorem wit_0_20 : ∀j : Fin 4, witnessOk 0 20 j := by decide +kernel
private theorem wit_0_21 : ∀j : Fin 4, witnessOk 0 21 j := by decide +kernel
private theorem wit_0_22 : ∀j : Fin 4, witnessOk 0 22 j := by decide +kernel
private theorem wit_0_23 : ∀j : Fin 4, witnessOk 0 23 j := by decide +kernel
private theorem wit_0_24 : ∀j : Fin 4, witnessOk 0 24 j := by decide +kernel
private theorem wit_0_25 : ∀j : Fin 4, witnessOk 0 25 j := by decide +kernel
private theorem wit_0_26 : ∀j : Fin 4, witnessOk 0 26 j := by decide +kernel
private theorem wit_0_27 : ∀j : Fin 4, witnessOk 0 27 j := by decide +kernel
private theorem wit_0_28 : ∀j : Fin 4, witnessOk 0 28 j := by decide +kernel
private theorem wit_0_29 : ∀j : Fin 4, witnessOk 0 29 j := by decide +kernel
private theorem wit_0_30 : ∀j : Fin 4, witnessOk 0 30 j := by decide +kernel
private theorem wit_0_31 : ∀j : Fin 4, witnessOk 0 31 j := by decide +kernel
private theorem wit_0_32 : ∀j : Fin 4, witnessOk 0 32 j := by decide +kernel
private theorem wit_0_33 : ∀j : Fin 4, witnessOk 0 33 j := by decide +kernel
private theorem wit_0_34 : ∀j : Fin 4, witnessOk 0 34 j := by decide +kernel
private theorem wit_0_35 : ∀j : Fin 4, witnessOk 0 35 j := by decide +kernel
private theorem wit_0_36 : ∀j : Fin 4, witnessOk 0 36 j := by decide +kernel
private theorem wit_0 (k : Fin 37) : ∀j : Fin 4, witnessOk 0 k j := by
  fin_cases k
  · exact wit_0_0
  · exact wit_0_1
  · exact wit_0_2
  · exact wit_0_3
  · exact wit_0_4
  · exact wit_0_5
  · exact wit_0_6
  · exact wit_0_7
  · exact wit_0_8
  · exact wit_0_9
  · exact wit_0_10
  · exact wit_0_11
  · exact wit_0_12
  · exact wit_0_13
  · exact wit_0_14
  · exact wit_0_15
  · exact wit_0_16
  · exact wit_0_17
  · exact wit_0_18
  · exact wit_0_19
  · exact wit_0_20
  · exact wit_0_21
  · exact wit_0_22
  · exact wit_0_23
  · exact wit_0_24
  · exact wit_0_25
  · exact wit_0_26
  · exact wit_0_27
  · exact wit_0_28
  · exact wit_0_29
  · exact wit_0_30
  · exact wit_0_31
  · exact wit_0_32
  · exact wit_0_33
  · exact wit_0_34
  · exact wit_0_35
  · exact wit_0_36
private theorem wit_1_0 : ∀j : Fin 4, witnessOk 1 0 j := by decide +kernel
private theorem wit_1_1 : ∀j : Fin 4, witnessOk 1 1 j := by decide +kernel
private theorem wit_1_2 : ∀j : Fin 4, witnessOk 1 2 j := by decide +kernel
private theorem wit_1_3 : ∀j : Fin 4, witnessOk 1 3 j := by decide +kernel
private theorem wit_1_4 : ∀j : Fin 4, witnessOk 1 4 j := by decide +kernel
private theorem wit_1_5 : ∀j : Fin 4, witnessOk 1 5 j := by decide +kernel
private theorem wit_1_6 : ∀j : Fin 4, witnessOk 1 6 j := by decide +kernel
private theorem wit_1_7 : ∀j : Fin 4, witnessOk 1 7 j := by decide +kernel
private theorem wit_1_8 : ∀j : Fin 4, witnessOk 1 8 j := by decide +kernel
private theorem wit_1_9 : ∀j : Fin 4, witnessOk 1 9 j := by decide +kernel
private theorem wit_1_10 : ∀j : Fin 4, witnessOk 1 10 j := by decide +kernel
private theorem wit_1_11 : ∀j : Fin 4, witnessOk 1 11 j := by decide +kernel
private theorem wit_1_12 : ∀j : Fin 4, witnessOk 1 12 j := by decide +kernel
private theorem wit_1_13 : ∀j : Fin 4, witnessOk 1 13 j := by decide +kernel
private theorem wit_1_14 : ∀j : Fin 4, witnessOk 1 14 j := by decide +kernel
private theorem wit_1_15 : ∀j : Fin 4, witnessOk 1 15 j := by decide +kernel
private theorem wit_1_16 : ∀j : Fin 4, witnessOk 1 16 j := by decide +kernel
private theorem wit_1_17 : ∀j : Fin 4, witnessOk 1 17 j := by decide +kernel
private theorem wit_1_18 : ∀j : Fin 4, witnessOk 1 18 j := by decide +kernel
private theorem wit_1_19 : ∀j : Fin 4, witnessOk 1 19 j := by decide +kernel
private theorem wit_1_20 : ∀j : Fin 4, witnessOk 1 20 j := by decide +kernel
private theorem wit_1_21 : ∀j : Fin 4, witnessOk 1 21 j := by decide +kernel
private theorem wit_1_22 : ∀j : Fin 4, witnessOk 1 22 j := by decide +kernel
private theorem wit_1_23 : ∀j : Fin 4, witnessOk 1 23 j := by decide +kernel
private theorem wit_1_24 : ∀j : Fin 4, witnessOk 1 24 j := by decide +kernel
private theorem wit_1_25 : ∀j : Fin 4, witnessOk 1 25 j := by decide +kernel
private theorem wit_1_26 : ∀j : Fin 4, witnessOk 1 26 j := by decide +kernel
private theorem wit_1_27 : ∀j : Fin 4, witnessOk 1 27 j := by decide +kernel
private theorem wit_1_28 : ∀j : Fin 4, witnessOk 1 28 j := by decide +kernel
private theorem wit_1_29 : ∀j : Fin 4, witnessOk 1 29 j := by decide +kernel
private theorem wit_1_30 : ∀j : Fin 4, witnessOk 1 30 j := by decide +kernel
private theorem wit_1_31 : ∀j : Fin 4, witnessOk 1 31 j := by decide +kernel
private theorem wit_1_32 : ∀j : Fin 4, witnessOk 1 32 j := by decide +kernel
private theorem wit_1_33 : ∀j : Fin 4, witnessOk 1 33 j := by decide +kernel
private theorem wit_1_34 : ∀j : Fin 4, witnessOk 1 34 j := by decide +kernel
private theorem wit_1_35 : ∀j : Fin 4, witnessOk 1 35 j := by decide +kernel
private theorem wit_1_36 : ∀j : Fin 4, witnessOk 1 36 j := by decide +kernel
private theorem wit_1 (k : Fin 37) : ∀j : Fin 4, witnessOk 1 k j := by
  fin_cases k
  · exact wit_1_0
  · exact wit_1_1
  · exact wit_1_2
  · exact wit_1_3
  · exact wit_1_4
  · exact wit_1_5
  · exact wit_1_6
  · exact wit_1_7
  · exact wit_1_8
  · exact wit_1_9
  · exact wit_1_10
  · exact wit_1_11
  · exact wit_1_12
  · exact wit_1_13
  · exact wit_1_14
  · exact wit_1_15
  · exact wit_1_16
  · exact wit_1_17
  · exact wit_1_18
  · exact wit_1_19
  · exact wit_1_20
  · exact wit_1_21
  · exact wit_1_22
  · exact wit_1_23
  · exact wit_1_24
  · exact wit_1_25
  · exact wit_1_26
  · exact wit_1_27
  · exact wit_1_28
  · exact wit_1_29
  · exact wit_1_30
  · exact wit_1_31
  · exact wit_1_32
  · exact wit_1_33
  · exact wit_1_34
  · exact wit_1_35
  · exact wit_1_36
private theorem wit_2_0 : ∀j : Fin 4, witnessOk 2 0 j := by decide +kernel
private theorem wit_2_1 : ∀j : Fin 4, witnessOk 2 1 j := by decide +kernel
private theorem wit_2_2 : ∀j : Fin 4, witnessOk 2 2 j := by decide +kernel
private theorem wit_2_3 : ∀j : Fin 4, witnessOk 2 3 j := by decide +kernel
private theorem wit_2_4 : ∀j : Fin 4, witnessOk 2 4 j := by decide +kernel
private theorem wit_2_5 : ∀j : Fin 4, witnessOk 2 5 j := by decide +kernel
private theorem wit_2_6 : ∀j : Fin 4, witnessOk 2 6 j := by decide +kernel
private theorem wit_2_7 : ∀j : Fin 4, witnessOk 2 7 j := by decide +kernel
private theorem wit_2_8 : ∀j : Fin 4, witnessOk 2 8 j := by decide +kernel
private theorem wit_2_9 : ∀j : Fin 4, witnessOk 2 9 j := by decide +kernel
private theorem wit_2_10 : ∀j : Fin 4, witnessOk 2 10 j := by decide +kernel
private theorem wit_2_11 : ∀j : Fin 4, witnessOk 2 11 j := by decide +kernel
private theorem wit_2_12 : ∀j : Fin 4, witnessOk 2 12 j := by decide +kernel
private theorem wit_2_13 : ∀j : Fin 4, witnessOk 2 13 j := by decide +kernel
private theorem wit_2_14 : ∀j : Fin 4, witnessOk 2 14 j := by decide +kernel
private theorem wit_2_15 : ∀j : Fin 4, witnessOk 2 15 j := by decide +kernel
private theorem wit_2_16 : ∀j : Fin 4, witnessOk 2 16 j := by decide +kernel
private theorem wit_2_17 : ∀j : Fin 4, witnessOk 2 17 j := by decide +kernel
private theorem wit_2_18 : ∀j : Fin 4, witnessOk 2 18 j := by decide +kernel
private theorem wit_2_19 : ∀j : Fin 4, witnessOk 2 19 j := by decide +kernel
private theorem wit_2_20 : ∀j : Fin 4, witnessOk 2 20 j := by decide +kernel
private theorem wit_2_21 : ∀j : Fin 4, witnessOk 2 21 j := by decide +kernel
private theorem wit_2_22 : ∀j : Fin 4, witnessOk 2 22 j := by decide +kernel
private theorem wit_2_23 : ∀j : Fin 4, witnessOk 2 23 j := by decide +kernel
private theorem wit_2_24 : ∀j : Fin 4, witnessOk 2 24 j := by decide +kernel
private theorem wit_2_25 : ∀j : Fin 4, witnessOk 2 25 j := by decide +kernel
private theorem wit_2_26 : ∀j : Fin 4, witnessOk 2 26 j := by decide +kernel
private theorem wit_2_27 : ∀j : Fin 4, witnessOk 2 27 j := by decide +kernel
private theorem wit_2_28 : ∀j : Fin 4, witnessOk 2 28 j := by decide +kernel
private theorem wit_2_29 : ∀j : Fin 4, witnessOk 2 29 j := by decide +kernel
private theorem wit_2_30 : ∀j : Fin 4, witnessOk 2 30 j := by decide +kernel
private theorem wit_2_31 : ∀j : Fin 4, witnessOk 2 31 j := by decide +kernel
private theorem wit_2_32 : ∀j : Fin 4, witnessOk 2 32 j := by decide +kernel
private theorem wit_2_33 : ∀j : Fin 4, witnessOk 2 33 j := by decide +kernel
private theorem wit_2_34 : ∀j : Fin 4, witnessOk 2 34 j := by decide +kernel
private theorem wit_2_35 : ∀j : Fin 4, witnessOk 2 35 j := by decide +kernel
private theorem wit_2_36 : ∀j : Fin 4, witnessOk 2 36 j := by decide +kernel
private theorem wit_2 (k : Fin 37) : ∀j : Fin 4, witnessOk 2 k j := by
  fin_cases k
  · exact wit_2_0
  · exact wit_2_1
  · exact wit_2_2
  · exact wit_2_3
  · exact wit_2_4
  · exact wit_2_5
  · exact wit_2_6
  · exact wit_2_7
  · exact wit_2_8
  · exact wit_2_9
  · exact wit_2_10
  · exact wit_2_11
  · exact wit_2_12
  · exact wit_2_13
  · exact wit_2_14
  · exact wit_2_15
  · exact wit_2_16
  · exact wit_2_17
  · exact wit_2_18
  · exact wit_2_19
  · exact wit_2_20
  · exact wit_2_21
  · exact wit_2_22
  · exact wit_2_23
  · exact wit_2_24
  · exact wit_2_25
  · exact wit_2_26
  · exact wit_2_27
  · exact wit_2_28
  · exact wit_2_29
  · exact wit_2_30
  · exact wit_2_31
  · exact wit_2_32
  · exact wit_2_33
  · exact wit_2_34
  · exact wit_2_35
  · exact wit_2_36
private theorem wit_3_0 : ∀j : Fin 4, witnessOk 3 0 j := by decide +kernel
private theorem wit_3_1 : ∀j : Fin 4, witnessOk 3 1 j := by decide +kernel
private theorem wit_3_2 : ∀j : Fin 4, witnessOk 3 2 j := by decide +kernel
private theorem wit_3_3 : ∀j : Fin 4, witnessOk 3 3 j := by decide +kernel
private theorem wit_3_4 : ∀j : Fin 4, witnessOk 3 4 j := by decide +kernel
private theorem wit_3_5 : ∀j : Fin 4, witnessOk 3 5 j := by decide +kernel
private theorem wit_3_6 : ∀j : Fin 4, witnessOk 3 6 j := by decide +kernel
private theorem wit_3_7 : ∀j : Fin 4, witnessOk 3 7 j := by decide +kernel
private theorem wit_3_8 : ∀j : Fin 4, witnessOk 3 8 j := by decide +kernel
private theorem wit_3_9 : ∀j : Fin 4, witnessOk 3 9 j := by decide +kernel
private theorem wit_3_10 : ∀j : Fin 4, witnessOk 3 10 j := by decide +kernel
private theorem wit_3_11 : ∀j : Fin 4, witnessOk 3 11 j := by decide +kernel
private theorem wit_3_12 : ∀j : Fin 4, witnessOk 3 12 j := by decide +kernel
private theorem wit_3_13 : ∀j : Fin 4, witnessOk 3 13 j := by decide +kernel
private theorem wit_3_14 : ∀j : Fin 4, witnessOk 3 14 j := by decide +kernel
private theorem wit_3_15 : ∀j : Fin 4, witnessOk 3 15 j := by decide +kernel
private theorem wit_3_16 : ∀j : Fin 4, witnessOk 3 16 j := by decide +kernel
private theorem wit_3_17 : ∀j : Fin 4, witnessOk 3 17 j := by decide +kernel
private theorem wit_3_18 : ∀j : Fin 4, witnessOk 3 18 j := by decide +kernel
private theorem wit_3_19 : ∀j : Fin 4, witnessOk 3 19 j := by decide +kernel
private theorem wit_3_20 : ∀j : Fin 4, witnessOk 3 20 j := by decide +kernel
private theorem wit_3_21 : ∀j : Fin 4, witnessOk 3 21 j := by decide +kernel
private theorem wit_3_22 : ∀j : Fin 4, witnessOk 3 22 j := by decide +kernel
private theorem wit_3_23 : ∀j : Fin 4, witnessOk 3 23 j := by decide +kernel
private theorem wit_3_24 : ∀j : Fin 4, witnessOk 3 24 j := by decide +kernel
private theorem wit_3_25 : ∀j : Fin 4, witnessOk 3 25 j := by decide +kernel
private theorem wit_3_26 : ∀j : Fin 4, witnessOk 3 26 j := by decide +kernel
private theorem wit_3_27 : ∀j : Fin 4, witnessOk 3 27 j := by decide +kernel
private theorem wit_3_28 : ∀j : Fin 4, witnessOk 3 28 j := by decide +kernel
private theorem wit_3_29 : ∀j : Fin 4, witnessOk 3 29 j := by decide +kernel
private theorem wit_3_30 : ∀j : Fin 4, witnessOk 3 30 j := by decide +kernel
private theorem wit_3_31 : ∀j : Fin 4, witnessOk 3 31 j := by decide +kernel
private theorem wit_3_32 : ∀j : Fin 4, witnessOk 3 32 j := by decide +kernel
private theorem wit_3_33 : ∀j : Fin 4, witnessOk 3 33 j := by decide +kernel
private theorem wit_3_34 : ∀j : Fin 4, witnessOk 3 34 j := by decide +kernel
private theorem wit_3_35 : ∀j : Fin 4, witnessOk 3 35 j := by decide +kernel
private theorem wit_3_36 : ∀j : Fin 4, witnessOk 3 36 j := by decide +kernel
private theorem wit_3 (k : Fin 37) : ∀j : Fin 4, witnessOk 3 k j := by
  fin_cases k
  · exact wit_3_0
  · exact wit_3_1
  · exact wit_3_2
  · exact wit_3_3
  · exact wit_3_4
  · exact wit_3_5
  · exact wit_3_6
  · exact wit_3_7
  · exact wit_3_8
  · exact wit_3_9
  · exact wit_3_10
  · exact wit_3_11
  · exact wit_3_12
  · exact wit_3_13
  · exact wit_3_14
  · exact wit_3_15
  · exact wit_3_16
  · exact wit_3_17
  · exact wit_3_18
  · exact wit_3_19
  · exact wit_3_20
  · exact wit_3_21
  · exact wit_3_22
  · exact wit_3_23
  · exact wit_3_24
  · exact wit_3_25
  · exact wit_3_26
  · exact wit_3_27
  · exact wit_3_28
  · exact wit_3_29
  · exact wit_3_30
  · exact wit_3_31
  · exact wit_3_32
  · exact wit_3_33
  · exact wit_3_34
  · exact wit_3_35
  · exact wit_3_36
private theorem all_witness (i : Fin 4) (k : Fin 37) (j : Fin 4) : witnessOk i k j := by
  fin_cases i
  · exact wit_0 k j
  · exact wit_1 k j
  · exact wit_2 k j
  · exact wit_3 k j

theorem all_marked_meet (c : Context) (h : ℝ) (hc : InInterval c h) (k : Fin 37) (j : Fin 4)
    (hm : mark c k j=true) : (macroCarrier (0,sourceColour c) 4 ∩ macroCarrier (Kernel.carryVector k,j) 4).Nonempty := by
  have hw:=all_witness (sourceColour c) k j ((mark_iff c k j h hc).mp hm).1
  exact ⟨_,cornerPoint (by rw [corners_real]; exact hw.1),cornerPoint ((moved_corners _ _ _).mpr hw.2)⟩

theorem entire_four_context (c : Context) (h : ℝ) (hc : InInterval c h) (q : Z4) (j : Fin 4) :
    ((0≤h+height q ∧ h+height q<R148SteppedSurfaceProjection.weight j) ∧
      (macroCarrier (0,sourceColour c) 4 ∩ macroCarrier (q,j) 4).Nonempty) ↔
    ∃k : Fin 37, Kernel.carryVector k=q ∧ mark c k j=true := by
  constructor
  · rintro ⟨hj,x,hl,hr⟩
    exact any_displacement_marked c h hc q j hj hl hr
  · rintro ⟨k,rfl,hm⟩
    exact ⟨((mark_iff c k j h hc).mp hm).2,all_marked_meet c h hc k j hm⟩

end RauzyN4.R148UnrestrictedMacroFourPairs
