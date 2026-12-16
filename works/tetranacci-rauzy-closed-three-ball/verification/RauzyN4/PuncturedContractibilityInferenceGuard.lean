import RauzyN4.OriginalOrderedPuncturedInterfaceDeformations
import DifferentialGeometry.Topology.ClosedBall.RadialShell
import DifferentialGeometry.External.CanonicalTopology.Topology.Homology.SphereTopHomology
import Mathlib.Analysis.Complex.Tietze

/-! A kernel-checked obstruction to inferring deleted-member H1 from the
absolute extension and contractibility of the full member. This disk is a
counterexample to that inference, not a model asserted for an n4 member. -/
noncomputable section
open Set Metric
open DifferentialGeometry.Topology
namespace RauzyN4.PuncturedContractibilityInferenceGuard
set_option autoImplicit false
set_option Elab.async false

abbrev Plane := EuclideanSpace ℝ (Fin 2)
def disk : Set Plane := closedBall 0 1
def center : disk := ⟨0,by simp [disk]⟩
def puncture : Set disk := {center}ᶜ

theorem disk_compact : IsCompact disk := isCompact_closedBall 0 1
theorem disk_tietze : TietzeExtension.{0,0} disk := by
  unfold disk
  infer_instance
theorem disk_contractible : ContractibleSpace disk :=
  (convex_closedBall (0:Plane) 1).contractibleSpace ⟨0,by simp⟩

def punctureShell : puncture ≃ₜ ClosedBall.UnitShell Plane 0 where
  toFun x := ⟨x.val,by
    apply norm_pos_iff.mpr
    intro hz
    exact x.property (Subtype.ext hz)⟩
  invFun x := ⟨x.val,by
    intro hz
    have he := congrArg Subtype.val hz
    change (x.val:Plane) = 0 at he
    simpa [he] using x.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

def punctureH1Equiv : integralSingularHomology 1 puncture ≃ₗ[ℤ] ℤ :=
  (integralSingularHomologyHomotopyEquiv 1 punctureShell.toHomotopyEquiv).trans
    ((integralSingularHomologyHomotopyEquiv 1
      (ClosedBall.unitShellRadialHomotopyEquiv (E := Plane)
        (show (0:ℝ) ≤ 0 by rfl) (by norm_num))).trans
      (integralSphereTopHomologyEquiv 0 Plane (by simp [Plane])))

theorem punctureH1_not_subsingleton : ¬ Subsingleton (integralSingularHomology 1 puncture) := by
  intro h
  letI := h
  have he : punctureH1Equiv.symm 0 = punctureH1Equiv.symm 1 := Subsingleton.elim _ _
  have h01 : (0:ℤ) = 1 := punctureH1Equiv.symm.injective he
  exact zero_ne_one h01

/-- The full member can simultaneously be compact, an absolute extensor and
contractible, while its deleted H1 is Z. -/
theorem full_member_properties_do_not_compute_deleted_H1 :
    IsCompact disk ∧ TietzeExtension.{0,0} disk ∧ ContractibleSpace disk ∧
      ¬ Subsingleton (integralSingularHomology 1 puncture) :=
  ⟨disk_compact,disk_tietze,disk_contractible,punctureH1_not_subsingleton⟩

end RauzyN4.PuncturedContractibilityInferenceGuard
