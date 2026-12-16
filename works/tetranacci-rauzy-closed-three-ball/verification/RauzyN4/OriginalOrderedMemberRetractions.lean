import RauzyN4.OriginalRootOrderedSeamGerms
import RauzyN4.OriginalRootANRFinal
import Mathlib.Topology.Maps.Proper.Basic

/-! Exact absolute extension and marked contractions of the complete
members of the 58 ordered seam plans. These results concern full members;
they do not assert contractibility of a deleted member. -/
noncomputable section
open Set Topology CategoryTheory CategoryTheory.Limits
open scoped unitInterval
open DifferentialGeometry.Topology
namespace RauzyN4.PunctureGeometry.CompleteHitTower.SeamOrder
open Coloured.Common Coloured.Common.Cofaces Coloured.Common.Cofaces.Faces
open Coloured.Common.Cofaces.Faces.Finite Coloured.Common.OriginalLC1
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 12000000
set_option maxRecDepth 100000

def memberParents : Finset OccurrenceData.ParentId :=
  {6,10,13,19,22,25,27,30,31,32,34,36,37}

def singletonMemberRow (p : OccurrenceData.ParentId) : KnownRow :=
  if p = 6 then known_0025 else
  if p = 10 then known_0020 else
  if p = 13 then known_0011 else
  if p = 19 then known_0028 else
  if p = 22 then known_0010 else
  if p = 25 then known_0007 else
  if p = 27 then known_0000 else
  if p = 30 then known_0023 else
  if p = 31 then known_0014 else
  if p = 32 then known_0008 else
  if p = 34 then known_0001 else
  if p = 36 then known_0016 else known_0003

theorem singletonMemberRow_exact (p : OccurrenceData.ParentId) (hp : p ∈ memberParents) :
    sameCells (singletonMemberRow p).value.members [(p,0)] := by
  fin_cases p <;> first
  | exact False.elim (by simpa [memberParents] using hp)
  | decide +kernel

theorem ordered_member_parents : ∀ D ∈ plans, ∀ a : Index D,
    (D.cell a).1 ∈ memberParents := by decide +kernel

theorem singletonMemberRow_carrier (p : OccurrenceData.ParentId)
    (hp : p ∈ memberParents) :
    carrier (singletonMemberRow p).value.members = Parents.K p := by
  rw [carrier_same (singletonMemberRow_exact p hp)]
  ext y
  simp only [carrier, List.mem_singleton, iUnion_iUnion_eq_left]
  rw [placed_mem]
  simp [proj]

theorem ordered_parent_tietze (p : OccurrenceData.ParentId) (hp : p ∈ memberParents) :
    TietzeExtension.{0,0} (Parents.K p) := by
  have he : OriginalExtensor.family.K (singletonMemberRow p).id = Parents.K p := by
    change carrier (Table.row (singletonMemberRow p).id).members = _
    rw [(singletonMemberRow p).binding]
    exact singletonMemberRow_carrier p hp
  rw [← he]
  exact OriginalExtensor.all_original_carriers_tietze _

variable (D : Plan) (hD : D ∈ plans)

include hD in
theorem Plan.member_tietze (a : Index D) : TietzeExtension.{0,0} (placed (D.cell a)) := by
  letI := ordered_parent_tietze (D.cell a).1 (ordered_member_parents D hD a)
  exact ExtensorModels.homeomorph_transfer
    (((vectorTranslate (proj (D.cell a).2)).image (Parents.K (D.cell a).1)).symm)

theorem compact_absolute_retraction (S : Set R4) (hS : IsCompact S)
    [TietzeExtension.{0,0} S] :
    ∃ F : C(R4,S), ∀ y : S, F y.val = y := by
  obtain ⟨F,hF⟩ := (ContinuousMap.id S).exists_restrict_eq hS.isClosed
  refine ⟨F,fun y => ?_⟩
  exact congrArg (fun f : C(S,S) => f y) hF

def Plan.memberRetraction (a : Index D) : C(R4,placed (D.cell a)) := by
  letI := D.member_tietze hD a
  exact Classical.choose (compact_absolute_retraction (placed (D.cell a))
    (placed_compact (D.cell a)))

@[simp] theorem Plan.memberRetraction_fixed (a : Index D) (y : placed (D.cell a)) :
    D.memberRetraction hD a y.val = y := by
  letI := D.member_tietze hD a
  exact Classical.choose_spec (compact_absolute_retraction (placed (D.cell a))
    (placed_compact (D.cell a))) y

def Plan.memberPoint (a : Index D) : placed (D.cell a) :=
  ⟨D.marker,(D.marker_in_joint (all_plans_checked D hD)).2 _
    (D.cell_mem (all_plans_checked D hD) a)⟩

def Plan.memberStrongContraction (a : Index D) :
    (ContinuousMap.id (placed (D.cell a))).Homotopy
      (ContinuousMap.const _ (D.memberPoint hD a)) where
  toFun tx := D.memberRetraction hD a
    ((1 - (tx.1 : ℝ)) • tx.2.val + (tx.1 : ℝ) • D.marker)
  continuous_toFun := by fun_prop
  map_zero_left y := by simp
  map_one_left y := by
    change D.memberRetraction hD a ((1 - (1 : ℝ)) • y.val + (1 : ℝ) •
      (D.memberPoint hD a).val) = D.memberPoint hD a
    simp

@[simp] theorem Plan.memberStrongContraction_fixed (a : Index D) (t : I) :
    D.memberStrongContraction hD a (t,D.memberPoint hD a) = D.memberPoint hD a := by
  change D.memberRetraction hD a
    ((1 - (t : ℝ)) • (D.memberPoint hD a).val +
      (t : ℝ) • (D.memberPoint hD a).val) = D.memberPoint hD a
  rw [← add_smul,sub_add_cancel,one_smul,D.memberRetraction_fixed]

include hD in
theorem Plan.member_contractible (a : Index D) : ContractibleSpace (placed (D.cell a)) :=
  (contractible_iff_id_nullhomotopic _).mpr
    ⟨D.memberPoint hD a,⟨D.memberStrongContraction hD a⟩⟩

include hD in
theorem Plan.member_positive_homology_zero (a : Index D) (n : ℕ) (hn : n ≠ 0) :
    IsZero (integralSingularHomology n (placed (D.cell a))) := by
  letI := D.member_contractible hD a
  letI := integralSingularHomology_subsingleton_of_contractible n hn (placed (D.cell a))
  exact ModuleCat.isZero_of_subsingleton _

/-- The actual connecting map of the same deleted-member pair. No value of
the punctured-member group is assumed or inferred from full contractibility. -/
def Plan.memberLocalDimensionShift (a : Index D) (n : ℕ) (hn : n ≠ 0) :
    integralLocalHomology (n+1) (D.memberPoint hD a) ≃ₗ[ℤ]
      integralSingularHomology n ({D.memberPoint hD a}ᶜ : Set (placed (D.cell a))) := by
  letI := D.member_contractible hD a
  exact integralRelativeConnectingEquivOfContractible n hn _

end RauzyN4.PunctureGeometry.CompleteHitTower.SeamOrder
