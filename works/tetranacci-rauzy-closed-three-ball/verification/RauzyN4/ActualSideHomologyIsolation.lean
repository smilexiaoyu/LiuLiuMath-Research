import RauzyN4.FrozenActualWindowDualityGoal
import RauzyN4.SaturatedIntegralHomology

noncomputable section
open Set Topology Classical
open scoped ContinuousMap
open DifferentialGeometry.Topology
namespace RauzyN4.ActualSideHomologyIsolation
open R148ActualEuclideanBoundarySphere SameKernelHomotopyGoal ActualComplementWindows
set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000

theorem side_open (inside : Bool) : IsOpen (openSide inside) := by
  cases inside
  · exact euclideanOutside_isOpen
  · exact euclideanInside_isOpen

theorem sides_cover (inside : Bool) : openSide inside ∪ openSide (!inside) = euclideanBoundaryᶜ := by
  cases inside
  · simpa only [openSide,Bool.false_eq_true,if_false,Bool.not_false,if_true,union_comm]
      using euclideanInside_union_outside
  · exact euclideanInside_union_outside

theorem sides_disjoint (inside : Bool) : Disjoint (openSide inside) (openSide (!inside)) := by
  cases inside
  · exact euclideanInside_disjoint_outside.symm
  · exact euclideanInside_disjoint_outside

theorem side_subset_complement (inside : Bool) : openSide inside ⊆ euclideanBoundaryᶜ := by
  rw [← sides_cover inside]
  exact subset_union_left

def selectedSide (inside : Bool) (p : Space3) (r : ℝ) : Set (window p r) :=
  {x | x.val ∈ openSide inside}

theorem selectedSide_compl (inside : Bool) (p : Space3) (r : ℝ) :
    (selectedSide inside p r)ᶜ = selectedSide (!inside) p r := by
  ext x
  have hall : x.val ∈ openSide inside ∪ openSide (!inside) := by
    rw [sides_cover]
    exact x.property.2
  constructor
  · intro hn
    rcases hall with hleft | hright
    · exact (hn hleft).elim
    · exact hright
  · intro hy hx
    exact Set.disjoint_left.mp (sides_disjoint inside) hx hy

theorem selectedSide_clopen (inside : Bool) (p : Space3) (r : ℝ) :
    IsClopen (selectedSide inside p r) := by
  have ho (b : Bool) : IsOpen (selectedSide b p r) :=
    (side_open b).preimage continuous_subtype_val
  refine ⟨isOpen_compl_iff.mp ?_,ho inside⟩
  rw [selectedSide_compl]
  exact ho (!inside)

def sideInclusion (inside : Bool) (p : Space3) (r : ℝ) :
    C(↥(openSide inside ∩ Metric.ball p r),window p r) :=
  ⟨fun x => ⟨x.val,x.property.2,side_subset_complement inside x.property.1⟩,
    continuous_subtype_val.subtype_mk _⟩

def sideEquiv (inside : Bool) (p : Space3) (r : ℝ) :
    ↥(openSide inside ∩ Metric.ball p r) ≃ₜ selectedSide inside p r where
  toFun x := ⟨sideInclusion inside p r x,x.property.1⟩
  invFun x := ⟨x.val.val,x.property,x.val.property.1⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := (sideInclusion inside p r).continuous.subtype_mk _
  continuous_invFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _

theorem side_factor (inside : Bool) (p : Space3) (r : ℝ) :
    (singularSubspaceInclusion (selectedSide inside p r)).comp
      (⟨sideEquiv inside p r,(sideEquiv inside p r).continuous⟩ : C(_,_)) =
        sideInclusion inside p r := rfl

/-- Entire actual sides inject, not just a preferred component. -/
theorem side_homology_injective (inside : Bool) (p : Space3) (r : ℝ) (n : ℕ) :
    Function.Injective (integralSingularHomologyMap (n+1) (sideInclusion inside p r)) := by
  rw [← side_factor,integralSingularHomologyMap_comp]
  exact (SaturatedIntegralHomology.clopen_inclusion_injective _
    (selectedSide_clopen inside p r) n).comp
    (SaturatedIntegralHomology.homeomorph_bijective (sideEquiv inside p r) (n+1)).injective

theorem side_window_square (inside : Bool) (p : Space3) {r s : ℝ} (hrs : r ≤ s) :
    (windowInclusion p hrs).comp (sideInclusion inside p r) =
      (sideInclusion inside p s).comp (LocalIntegerKernelGoal.ballInclusion (openSide inside) p hrs) := by
  ext x
  rfl

theorem zero_on_each_side : ActualWindowDualityGoal.OriginalSideRestrictionGoal := by
  intro p r s hrs hz inside
  apply LinearMap.ext
  intro z
  apply side_homology_injective inside p s 0
  simp only [LinearMap.zero_apply,map_zero]
  have h := congrArg (integralSingularHomologyMap 1) (side_window_square inside p hrs)
  rw [integralSingularHomologyMap_comp,integralSingularHomologyMap_comp] at h
  have he := LinearMap.congr_fun h z
  simpa only [LinearMap.comp_apply,hz,LinearMap.zero_apply] using he.symm

end RauzyN4.ActualSideHomologyIsolation
