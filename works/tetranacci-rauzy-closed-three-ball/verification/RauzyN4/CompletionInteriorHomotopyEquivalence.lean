import RauzyN4.CompletionInwardComposition
import DifferentialGeometry.Topology.FundamentalGroup.HomotopyEquiv

/-! The exact original inclusion is a homotopy equivalence. The inverse is
produced from the constructed C0 inward motion. No collar, inverse map or
homotopy-equivalence witness is assumed. -/
noncomputable section
open Set Topology
open scoped ContinuousMap unitInterval
open DifferentialGeometry.Topology
namespace RauzyN4.CompletionInteriorHomotopyEquivalence
open CompletionGluing CompletionBoundaryCharts CompletionInwardGoal
open CompletionInwardComposition
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 3000000

theorem original_frozen_goal : FrozenActualInclusionHomotopyEquivalenceGoal := by
  intro X _ c bc
  obtain ⟨H,hzero,hpos,hcore,hfix,hstay⟩ := CompletionInwardComposition.original_frozen_goal X c bc univ isOpen_univ (subset_univ _)
  let coordinate : X ≃ₜ ↥c.core := c.open_embedding.isEmbedding.toHomeomorph
  let F : C(c.Carrier,↥c.core) :=
    ⟨fun x => ⟨H (1,x),hpos 1 x zero_lt_one⟩,
      (H.continuous.comp (continuous_const.prodMk continuous_id)).subtype_mk _⟩
  let r : C(c.Carrier,X) := (coordinate.symm : C(↥c.core,X)).comp F
  have hback (z : ↥c.core) : c.inclusion (coordinate.symm z) = z.val := by
    exact congrArg Subtype.val (coordinate.apply_symm_apply z)
  let right : (ContinuousMap.id c.Carrier).Homotopy (c.inclusion.comp r) := {
    toFun := H
    continuous_toFun := H.continuous
    map_zero_left := hzero
    map_one_left := fun x => (hback (F x)).symm }
  let Hcore : C(unitInterval × X,↥c.core) :=
    ⟨fun p => ⟨H (p.1,c.inclusion p.2),hcore p.1 (c.inclusion p.2) ⟨p.2,rfl⟩⟩,
      (H.continuous.comp (continuous_fst.prodMk
        (c.inclusion.continuous.comp continuous_snd))).subtype_mk _⟩
  let left : (ContinuousMap.id X).Homotopy (r.comp c.inclusion) := {
    toFun := fun p => coordinate.symm (Hcore p)
    continuous_toFun := coordinate.symm.continuous.comp Hcore.continuous
    map_zero_left := fun x => by
      have he : Hcore (0,x) = coordinate x := Subtype.ext (hzero (c.inclusion x))
      rw [he,coordinate.symm_apply_apply]
      rfl
    map_one_left := fun x => rfl }
  exact ⟨⟨c.inclusion,r,⟨left.symm⟩,⟨right.symm⟩⟩,rfl⟩

/-- The actual original pi1 map is bijective at EVERY original basepoint. -/
theorem actual_inclusion_pi1_bijective {X : Type} [TopologicalSpace X]
    (c : Completion X) (bc : BoundaryCharts halfInterior c) (x : X) :
    Function.Bijective (FundamentalGroup.map c.inclusion x) := by
  obtain ⟨e,he⟩ := original_frozen_goal X c bc
  have hb := fundamentalGroup_mapOfEq_bijective_of_homotopyEquiv e x (e x) rfl
  have hm : FundamentalGroup.mapOfEq e.toFun (rfl : e x = e x) =
      FundamentalGroup.map e.toFun x := by
    ext g
    rw [FundamentalGroup.mapOfEq_apply,Path.Homotopic.Quotient.cast_rfl_rfl]
    rfl
  rw [hm] at hb
  change e.toFun = c.inclusion at he
  rw [← he]
  exact hb

end RauzyN4.CompletionInteriorHomotopyEquivalence
