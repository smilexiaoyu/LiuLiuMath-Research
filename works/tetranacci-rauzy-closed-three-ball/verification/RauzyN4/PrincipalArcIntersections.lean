import RauzyN4.PrincipalArcEquation

/-! Exact geometric intersections of the three complete principal children.
Two are singletons; the nonadjacent pair is empty by a full-tail rejection. -/
noncomputable section
open Set
attribute [local simp] Matrix.cons_val_two Matrix.cons_val_three
namespace RauzyN4
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000

theorem stable_add {x y : R4} (hx : x ∈ stablePlane) (hy : y ∈ stablePlane) : x+y ∈ stablePlane := by
  change total (x+y)=0
  rw [total_add,hx,hy,add_zero]

theorem family_merge_mem {Q R T : Positions} {q : Z4}
    (ht : ∀ k : Fin 6,(∃ i : Fin 6,T k=Q i) ∨ (∃ i : Fin 6,T k=q+R i))
    {x y : R4} (hx : x ∈ familySet Q) (hy : y ∈ familySet R) (he : x=proj q+y) : x ∈ familySet T := by
  intro k
  rcases ht k with ⟨i,hi⟩|⟨i,hi⟩
  · rw [hi]
    exact hx i
  · change x-proj (T k) ∈ originalTile
    rw [hi,proj_add,he]
    have hid : (proj q+y)-(proj q+proj (R i))=y-proj (R i) := by abel
    rw [hid]
    exact hy i

theorem principalChild0_eq : principalChild 0=H '' atlasSet 17 := by
  change branchAffine ![0,0,0,0] '' atlasSet 17=H '' atlasSet 17
  have hz : (![0,0,0,0] : Z4)=0 := by decide
  rw [hz]
  have he : branchAffine 0=H := by funext x; simp [branchAffine]
  rw [he]

theorem principalChild1_eq : principalChild 1=H '' atlasSet 20 := by
  change branchAffine ![0,0,0,0] '' atlasSet 20=H '' atlasSet 20
  have hz : (![0,0,0,0] : Z4)=0 := by decide
  rw [hz]
  have he : branchAffine 0=H := by funext x; simp [branchAffine]
  rw [he]

theorem principalChild2_eq : principalChild 2=(fun x : R4 => v+H x) '' atlasSet 17 := by
  change branchAffine intE0 '' atlasSet 17=_
  have he : branchAffine intE0=(fun x : R4 => v+H x) := by funext x; simp [branchAffine]
  rw [he]

def lastUnit : Z4 := ![0,0,0,1]

theorem H_proj_lastUnit : H (proj lastUnit)=v := by
  rw [← proj_integerM]
  have he : integerM lastUnit=intE0 := by decide
  rw [he,proj_intE0]

theorem shifted_H_collision {y z : R4} (hy : y ∈ stablePlane) (hz : z ∈ stablePlane)
    (he : H y=v+H z) : y=proj lastUnit+z := by
  apply H_injective_on_plane hy (stable_add (total_P _) hz)
  change H y=H (proj lastUnit+z)
  rw [H_add,H_proj_lastUnit]
  exact he

def principalP : R4 := thirdPoint ![-2,1,1,-2]
def principalQ : R4 := thirdPoint ![0,0,0,-3]
def principalJoinA : R4 := thirdPoint ![-3,0,0,-3]
def principalJoinB : R4 := thirdPoint ![1,1,1,-2]

theorem principalP_mem : principalP ∈ atlasSet 2 := atlasEnd_mem 2 0
theorem principalQ_mem : principalQ ∈ atlasSet 2 := atlasEnd_mem 2 1

theorem principalP_ne_Q : principalP ≠ principalQ := by
  intro h
  have hi := congrFun h 0
  norm_num [principalP,principalQ,thirdPoint,proj,latticeVec,P,total,perron,Matrix.vecHead,Matrix.vecTail] at hi
  linarith [b_pos]

theorem principal_inter01_subset : principalChild 0 ∩ principalChild 1 ⊆ {principalJoinA} := by
  rw [principalChild0_eq,principalChild1_eq]
  rintro x ⟨⟨y,hy,hyx⟩,⟨z,hz,hzx⟩⟩
  have he : y=z := H_injective_on_plane (atlasSet_subset_plane _ hy)
    (atlasSet_subset_plane _ hz) (hyx.trans hzx.symm)
  have hm : y ∈ atlasSet 18 := by
    apply family_merge_mem (q := 0) (Q := atlasQ 17) (R := atlasQ 20)
      (by decide) hy hz
    simpa using he
  have hp := finite_atlas_points_exact 13
  change atlasSet 18={thirdPoint ![0,0,-3,0]} at hp
  rw [hp] at hm
  have hpoint : y=thirdPoint ![0,0,-3,0] := hm
  change x=principalJoinA
  rw [← hyx,hpoint,← thirdPoint_integerM]
  rfl

theorem principal_inter12_subset : principalChild 1 ∩ principalChild 2 ⊆ {principalJoinB} := by
  rw [principalChild1_eq,principalChild2_eq]
  rintro x ⟨⟨y,hy,hyx⟩,⟨z,hz,hzx⟩⟩
  have he : y=proj lastUnit+z := shifted_H_collision (atlasSet_subset_plane _ hy)
    (atlasSet_subset_plane _ hz) (hyx.trans hzx.symm)
  have hm : y ∈ atlasSet 0 := family_merge_mem (q := lastUnit) (Q := atlasQ 20) (R := atlasQ 17)
    (by decide) hy hz he
  have hp := finite_atlas_points_exact 0
  change atlasSet 0={thirdPoint ![1,1,-2,1]} at hp
  rw [hp] at hm
  have hpoint : y=thirdPoint ![1,1,-2,1] := hm
  change x=principalJoinB
  rw [← hyx,hpoint,← thirdPoint_integerM]
  rfl

theorem forbidden_difference (d e : Digits) :
    originalCode e-originalCode d ≠ proj ![-1,0,1,1] := by
  intro h
  have hb : |expansion (latticeVec ![-1,0,1,1])| ≤ 2 := by
    norm_num [expansion,latticeVec,abs_le]
    constructor <;> linarith only [b_lower,b_upper,b_power2_lower,b_power2_upper]
  have hs := intCarry_survives_at ![-1,0,1,1] d e (intCarry_finite_bound hb h) 0
  exact binary_forbidden_0 hs

theorem principal_inter02_disjoint : Disjoint (principalChild 0) (principalChild 2) := by
  rw [principalChild0_eq,principalChild2_eq,Set.disjoint_left]
  rintro x ⟨y,hy,hyx⟩ ⟨z,hz,hzx⟩
  have he : y=proj lastUnit+z := shifted_H_collision (atlasSet_subset_plane _ hy)
    (atlasSet_subset_plane _ hz) (hyx.trans hzx.symm)
  have ha : y-proj ![1,0,-1,0] ∈ originalTile := hy 2
  have hb : z ∈ originalTile := familySet_subset_tile (atlasQ_zero 17) hz
  have hc := forbidden_difference (chosenCode z) (chosenCode (y-proj ![1,0,-1,0]))
  apply hc
  rw [chosenCode_value ha,chosenCode_value hb,he]
  have hr : lastUnit-![1,0,-1,0]=![-1,0,1,1] := by decide
  rw [← hr,proj_sub]
  abel

theorem macro_thirdPoint (n : ℕ) (l q : Z4) :
    macroAffine n l (thirdPoint q)=thirdPoint ((l+l+l)+(integerM^[n]) q) := by
  rw [thirdPoint_add,thirdPoint_triple]
  simp only [macroAffine,thirdPoint,iterate_smul,iterate_proj]

theorem principal_first : principalMap 0 principalP=principalP := by
  change macroAffine 4 ![3,2,1,0] (thirdPoint ![-2,1,1,-2])=thirdPoint ![-2,1,1,-2]
  rw [macro_thirdPoint]
  congr 1
  decide

theorem principal_last : principalMap 2 principalQ=principalQ := by
  change macroAffine 4 ![4,2,1,0] (thirdPoint ![0,0,0,-3])=thirdPoint ![0,0,0,-3]
  rw [macro_thirdPoint]
  congr 1
  decide

theorem principal_joinA_left : principalMap 0 principalQ=principalJoinA := by
  change macroAffine 4 ![3,2,1,0] (thirdPoint ![0,0,0,-3])=thirdPoint ![-3,0,0,-3]
  rw [macro_thirdPoint]
  congr 1
  decide

theorem principal_joinA_right : principalMap 1 principalQ=principalJoinA := by
  change macroAffine 5 ![7,4,2,0] (thirdPoint ![0,0,0,-3])=thirdPoint ![-3,0,0,-3]
  rw [macro_thirdPoint]
  congr 1
  decide

theorem principal_joinB_left : principalMap 1 principalP=principalJoinB := by
  change macroAffine 5 ![7,4,2,0] (thirdPoint ![-2,1,1,-2])=thirdPoint ![1,1,1,-2]
  rw [macro_thirdPoint]
  congr 1
  decide

theorem principal_joinB_right : principalMap 2 principalP=principalJoinB := by
  change macroAffine 4 ![4,2,1,0] (thirdPoint ![-2,1,1,-2])=thirdPoint ![1,1,1,-2]
  rw [macro_thirdPoint]
  congr 1
  decide

theorem principal_exact_intersections :
    (principalMap 0 '' atlasSet 2) ∩ (principalMap 1 '' atlasSet 2)={principalJoinA} ∧
    (principalMap 1 '' atlasSet 2) ∩ (principalMap 2 '' atlasSet 2)={principalJoinB} ∧
    Disjoint (principalMap 0 '' atlasSet 2) (principalMap 2 '' atlasSet 2) := by
  have hA : principalJoinA ∈ (principalMap 0 '' atlasSet 2) ∩ (principalMap 1 '' atlasSet 2) :=
    ⟨⟨principalQ,principalQ_mem,principal_joinA_left⟩,⟨principalQ,principalQ_mem,principal_joinA_right⟩⟩
  have hB : principalJoinB ∈ (principalMap 1 '' atlasSet 2) ∩ (principalMap 2 '' atlasSet 2) :=
    ⟨⟨principalP,principalP_mem,principal_joinB_left⟩,⟨principalP,principalP_mem,principal_joinB_right⟩⟩
  refine ⟨?_,?_,?_⟩
  · apply Set.Subset.antisymm
    · rw [← principal_child_macro,← principal_child_macro]
      exact principal_inter01_subset
    · rintro x rfl
      exact hA
  · apply Set.Subset.antisymm
    · rw [← principal_child_macro,← principal_child_macro]
      exact principal_inter12_subset
    · rintro x rfl
      exact hB
  · rw [← principal_child_macro,← principal_child_macro]
    exact principal_inter02_disjoint

end RauzyN4
