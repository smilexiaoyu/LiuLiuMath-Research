import RauzyN4.ProjectiveOriginalRepresentations
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.Data.ZMod.Basic

/-! Exact two-element group and parity test at the original disk-center
basepoint. The tested generator is the original geometric edge attachment. -/
noncomputable section
open Set Topology
namespace RauzyN4.ProjectiveOriginalParity
open ProjectiveActualPi1 ProjectiveOriginalRepresentations
open ProjectiveRimBasis CanonicalRim CanonicalRimStandard ClosedRimEdges
set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

theorem original_generator_generates (x : OriginalPi1) :
    x ∈ Subgroup.zpowers actualGenerator := by
  obtain ⟨y,hy⟩ := originalAttachment_surjective (LeanEval.Topology.ClassificationOfSurfaces.NonOrientableRel 1 0)
    (nonorientable_boundaryOnly 1 0) x
  obtain ⟨w,hw⟩ := original_evaluation_bijective.2 y
  let k := FreeGroup.equivIntOfUnique (α:=Fin 1) w
  have hk : (FreeGroup.of (0:Fin 1))^k = w := by
    exact (FreeGroup.equivIntOfUnique (α:=Fin 1)).left_inv w
  apply Subgroup.mem_zpowers_iff.mpr
  refine ⟨k,?_⟩
  have h := congrArg
    (fun v : FreeGroup (Fin 1) => originalAttachment
      (LeanEval.Topology.ClassificationOfSurfaces.NonOrientableRel 1 0)
      (nonorientable_boundaryOnly 1 0) (ClosedRimEvaluation.nonorientable 1 v)) hk
  simp only [map_zpow,ClosedRimEvaluation.nonorientable_c,hw,hy] at h
  exact h

theorem actualGenerator_ne_one : actualGenerator ≠ 1 := by
  let a : Multiplicative (ZMod 2) := Multiplicative.ofAdd 1
  have ha : a^2=1 := by
    change Multiplicative.ofAdd ((2:ℕ) • (1:ZMod 2)) = Multiplicative.ofAdd 0
    change (2:ZMod 2) = 0
    exact ZMod.natCast_self 2
  let f := originalRepresentation a ha
  intro h
  have he := originalRepresentation_generator a ha
  rw [h,map_one] at he
  have hh := congrArg Multiplicative.toAdd he
  change (0:ZMod 2) = 1 at hh
  exact zero_ne_one hh

theorem actualGenerator_order : orderOf actualGenerator = 2 := by
  have hd : orderOf actualGenerator ∣ 2 := orderOf_dvd_iff_pow_eq_one.mpr actualGenerator_square
  have hn : orderOf actualGenerator ≠ 1 := fun h => actualGenerator_ne_one (orderOf_eq_one_iff.mp h)
  rcases (Nat.dvd_prime Nat.prime_two).mp hd with h | h
  · exact False.elim (hn h)
  · exact h

theorem original_group_card : Nat.card OriginalPi1 = 2 := by
  calc
    Nat.card OriginalPi1 = Nat.card (Subgroup.zpowers actualGenerator) :=
      (Nat.card_congr (Equiv.subtypeUnivEquiv original_generator_generates)).symm
    _ = orderOf actualGenerator := Nat.card_zpowers actualGenerator
    _ = 2 := actualGenerator_order

def parityEquiv : OriginalPi1 ≃* Multiplicative (ZMod 2) :=
  (zmodMulEquivOfGenerator original_generator_generates original_group_card).symm

theorem parity_original_generator : parityEquiv actualGenerator = Multiplicative.ofAdd (1:ZMod 2) :=
  zmodMulEquivOfGenerator_symm_apply_generator _ _

theorem parity_original_zpow (k : ℤ) : parityEquiv (actualGenerator^k) =
    Multiplicative.ofAdd (k:ZMod 2) :=
  zmodMulEquivOfGenerator_symm_apply_zpow _ _ k

/-- Every original loop class is determined by parity, with no assumed free basis. -/
theorem original_edge_power_trivial_iff (k : ℤ) :
    actualGenerator^k = 1 ↔ (2:ℤ) ∣ k := by
  rw [← parityEquiv.injective.eq_iff,parity_original_zpow,map_one]
  change (Multiplicative.ofAdd (k:ZMod 2) = Multiplicative.ofAdd 0) ↔ _
  change ((k:ZMod 2) = 0) ↔ _
  exact ZMod.intCast_zmod_eq_zero_iff_dvd k 2

theorem original_edge_powers_equal_iff (a b : ℤ) :
    actualGenerator^a = actualGenerator^b ↔ a % 2 = b % 2 := by
  rw [← parityEquiv.injective.eq_iff,parity_original_zpow,parity_original_zpow]
  change ((a:ZMod 2) = (b:ZMod 2)) ↔ _
  exact ZMod.intCast_eq_intCast_iff' a b 2

end RauzyN4.ProjectiveOriginalParity
