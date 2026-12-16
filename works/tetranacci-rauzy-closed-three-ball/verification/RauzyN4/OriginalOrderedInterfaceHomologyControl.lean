import RauzyN4.OriginalOrderedInterfaceNeighborhoods

/-! The actual inclusion from the constructed OPEN interface neighborhood
to the punctured full member induces zero in every positive integral homology
degree. Its whole homotopy factors at the endpoint through the actual
punctured original arc. This does NOT compute homology of the whole deleted
member or establish a Mayer-Vietoris cover of the entire union. -/
noncomputable section
open Set CategoryTheory CategoryTheory.Limits
open DifferentialGeometry.Topology
namespace RauzyN4.PunctureGeometry.CompleteHitTower.SeamOrder
open Coloured.Common Coloured.Common.Cofaces
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 12000000

variable (D : Plan) (hD : D ∈ plans)
variable (a b : Index D) (hab : a ≠ b) (ha : D.adjacent a b)

def Plan.puncturedInterfaceInclusion :
    C(↥(D.interface a b \ {D.marker}),
      ({D.memberPoint hD a}ᶜ : Set (placed (D.cell a)))) where
  toFun y := ⟨⟨y.val,y.property.1.1⟩,by
    intro h
    exact y.property.2 (congrArg Subtype.val h)⟩
  continuous_toFun := by fun_prop

theorem Plan.avoidingNeighborhoodEndpoint_factor :
    D.avoidingNeighborhoodEndpoint hD a b hab ha =
      (D.puncturedInterfaceInclusion hD a b).comp
        (D.avoidingNeighborhoodInterfaceMap hD a b hab ha) := by
  apply ContinuousMap.ext
  intro y
  apply Subtype.ext
  apply Subtype.ext
  rfl

include hD hab ha in
theorem Plan.interface_puncture_contractible :
    ContractibleSpace ↥(D.interface a b \ {D.marker}) := by
  obtain ⟨e⟩ := D.adjacent_punctured_arc (all_plans_checked D hD) a b hab ha
  letI : ContractibleSpace ↥(Ioc (0:ℝ) 1) :=
    (convex_Ioc (𝕜 := ℝ) 0 1).contractibleSpace ⟨1,by norm_num⟩
  exact e.symm.contractibleSpace

/-- Positive homology is annihilated by an actual puncture-avoiding
homotopy on a genuine open neighborhood, not by the closed seam graph. -/
theorem Plan.avoidingNeighborhoodHomologyMap_zero (n : ℕ) (hn : n ≠ 0) :
    integralSingularHomologyMap n
      (D.avoidingNeighborhoodInclusion hD a b hab ha) = 0 := by
  have hh := integralSingularHomologyMap_homotopic n
    ⟨D.avoidingNeighborhoodHomotopy hD a b hab ha⟩
  rw [hh,D.avoidingNeighborhoodEndpoint_factor,integralSingularHomologyMap_comp]
  letI := D.interface_puncture_contractible hD a b hab ha
  letI := integralSingularHomology_subsingleton_of_contractible n hn
    ↥(D.interface a b \ {D.marker})
  apply LinearMap.ext
  intro z
  have hz : integralSingularHomologyMap n
      (D.avoidingNeighborhoodInterfaceMap hD a b hab ha) z = 0 :=
    Subsingleton.elim _ _
  simp only [LinearMap.comp_apply,hz,map_zero,LinearMap.zero_apply]

end RauzyN4.PunctureGeometry.CompleteHitTower.SeamOrder
