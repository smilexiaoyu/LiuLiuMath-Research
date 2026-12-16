import RauzyN4.R148OriginalProjectedCornerRanks

/-! Exhaust arbitrary integral relative shifts by the difference of two literal
macro-three prototype corners. Only 6,561 ordered corner pairs are inspected. -/

noncomputable section

namespace RauzyN4.R148UnrestrictedMacroThreePairs

open Set Coloured R148SteppedSurfaceProjection R148LiteralMacroVertexOracle
open R148MacroThreeCornerTables R148EqualDepthMacroTranslation
open R148OriginalCornerRanks R148OriginalStripTable R148OriginalProjectedCornerRanks

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 96000
set_option maxHeartbeats 16000000

def back3 (v : Z4) : Z4 := ![4*v 0+4*v 1+3*v 2+2*v 3,
  2*v 0+2*v 1+2*v 2+v 3, v 0+v 1+v 2+v 3, v 0]

theorem back3_shift3 (q : Z4) : back3 (shift3 q) = q := by
  funext k
  fin_cases k <;> simp [back3,shift3,Matrix.cons_val_two,Matrix.cons_val_three] <;> ring

def ListedOrOutside (i : Fin 4) (q : Z4) (j : Fin 4) : Prop :=
  highHeight (q + unitVec i) ≤ 0 ∨ highHeight (unitVec j - q) ≤ 0 ∨
    ∃ k : Fin 37, Kernel.carryVector k = q

instance (i : Fin 4) (q : Z4) (j : Fin 4) : Decidable (ListedOrOutside i q j) := by
  unfold ListedOrOutside
  infer_instance

theorem all_corner_differences : ∀ i j : Fin 4,
    (gridList i).all (fun a => (gridList j).all (fun b =>
      decide (ListedOrOutside i (back3 (gridVec a - gridVec b)) j))) = true := by
  decide

theorem compatible_corner_shift_listed (i : Fin 4) (q : Z4) (j : Fin 4) (h : ℝ)
    (hi : 0 ≤ h ∧ h < R148SteppedSurfaceProjection.weight i) (hj : 0 ≤ h + height q ∧ h + height q < R148SteppedSurfaceProjection.weight j)
    (w : Z4) (hw : w ∈ macroVertices (0,i) 3) (hqw : w ∈ macroVertices (q,j) 3) :
    ∃ k : Fin 37, Kernel.carryVector k = q := by
  rw [macro_three_vertices] at hw
  obtain ⟨a,ha,hwa⟩ := Finset.mem_image.mp hw
  obtain ⟨b,hb,hwb⟩ := Finset.mem_image.mp ((mem_macro_three j q w).mp hqw)
  have hv : gridVec a - gridVec b = shift3 q := by rw [hwa,hwb]; abel
  have chk := List.all_eq_true.mp (List.all_eq_true.mp (all_corner_differences i j)
    a (List.mem_toFinset.mp ha)) b (List.mem_toFinset.mp hb)
  have ruled : ListedOrOutside i q j := by simpa only [hv,back3_shift3,decide_eq_true_eq] using chk
  rcases ruled with left | right | listed
  · have hl := (height_bounds (q + unitVec i)).2
    rw [height_addition,height_unitVec] at hl
    have bound : (highHeight (q + unitVec i) : ℝ) ≤ 0 := by exact_mod_cast left
    linarith [hi.2,hj.1]
  · have hr := (height_bounds (unitVec j - q)).2
    rw [height_subtraction,height_unitVec] at hr
    have bound : (highHeight (unitVec j - q) : ℝ) ≤ 0 := by exact_mod_cast right
    linarith [hi.1,hj.2]
  · exact listed

/-- Among all integral placements on a common stepped surface, a projected
macro-three pair meets iff the relative shift is one of the original carries
and its actual infinite-address pair is nonempty. -/
theorem projected_iff_original_unrestricted (i : Fin 4) (q : Z4) (j : Fin 4) (h : ℝ)
    (hi : 0 ≤ h ∧ h < R148SteppedSurfaceProjection.weight i) (hj : 0 ≤ h + height q ∧ h + height q < R148SteppedSurfaceProjection.weight j) :
    ((P '' macroCarrier (0,i) 3) ∩ (P '' macroCarrier (q,j) 3)).Nonempty ↔
      ∃ k : Fin 37, Kernel.carryVector k = q ∧ (Coloured.pairSet (Kernel.state (i,k,j))).Nonempty := by
  constructor
  · rintro ⟨y,hy0,hyq⟩
    let roots : Fin 2 → R148LiteralMacroVertexOracle.Address := ![((0 : Z4),i),(q,j)]
    have hh (u : Fin 2) : 0 ≤ h + height (roots u).1 ∧ h + height (roots u).1 < R148SteppedSurfaceProjection.weight (roots u).2 := by
      fin_cases u
      · simpa [roots,height_zero] using hi
      · simpa [roots] using hj
    have inter : (⋂ u : Fin 2, P '' macroCarrier (roots u) 3).Nonempty := by
      refine ⟨y,mem_iInter.mpr ?_⟩
      intro u
      fin_cases u
      · simpa [roots] using hy0
      · simpa [roots] using hyq
    obtain ⟨w,hw⟩ := (commonVertices_nonempty_iff roots 3).mp
      ((projected_macro_common_iff_at_height roots 3 h hh).mp inter)
    obtain ⟨k,hk⟩ := compatible_corner_shift_listed i q j h hi hj w
      (by simpa [roots] using hw 0) (by simpa [roots] using hw 1)
    subst q
    refine ⟨k,rfl,(original_compatible_pair_iff_projected (i,k,j) ⟨h,hi,hj⟩).mpr ?_⟩
    refine ⟨by simp [pairFamily],y,?_⟩
    intro p hp
    simp only [pairFamily,List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with rfl | rfl
    · exact hy0
    · exact hyq
  · rintro ⟨k,hk,hphys⟩
    subst q
    obtain ⟨_,y,hy⟩ := (original_compatible_pair_iff_projected (i,k,j) ⟨h,hi,hj⟩).mp hphys
    exact ⟨y,hy (i,0) (by simp [pairFamily]),hy (j,Kernel.carryVector k) (by simp [pairFamily])⟩

end RauzyN4.R148UnrestrictedMacroThreePairs
