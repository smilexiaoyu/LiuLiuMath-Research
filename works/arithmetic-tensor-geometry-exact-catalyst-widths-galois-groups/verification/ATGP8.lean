-- SPDX-License-Identifier: Apache-2.0
-- R2 source only. No checker has run.
import ATGP8.AdditionalDisplays
import ATGP8.CircuitCenter
import ATGP8.Complement
import ATGP8.CyclicProduct
import ATGP8.Equality
import ATGP8.ExactWidth
import ATGP8.ExplicitFactorBridge
import ATGP8.ExplicitNineRanks
import ATGP8.ExplicitNineWitness
import ATGP8.ExplicitRatio
import ATGP8.FieldComplement
import ATGP8.HeavyDisplays
import ATGP8.IntegralDisplays
import ATGP8.IntegralUpper
import ATGP8.LatticeCenter
import ATGP8.Lower
import ATGP8.NineArithmetic
import ATGP8.NineBudget
import ATGP8.NineCertificate
import ATGP8.NineCoefficientAlgebra
import ATGP8.NineExactWidth
import ATGP8.NineField
import ATGP8.NineFixedWitness
import ATGP8.NinePrimeDecomposition
import ATGP8.NineRelativeNorm
import ATGP8.NineTrace
import ATGP8.OrbitCoordinates
import ATGP8.PaperEndpoints
import ATGP8.PatternCenter
import ATGP8.PrescribedCenter
import ATGP8.PrimeNormConcentration
import ATGP8.PrimeWitness
import ATGP8.ProductBridge
import ATGP8.ProductFrame
import ATGP8.ProductPermutation
import ATGP8.ProductPotential
import ATGP8.ProductRankOne
import ATGP8.ProductRows
import ATGP8.RoundedPotential
import ATGP8.RoundedProduct
import ATGP8.RoundedSynthesis
import ATGP8.ScopeExamples
import ATGP8.SectionProduct
import ATGP8.SynthesisCenter

namespace ATG.P8.NineExactWidth

open NineField ATGV3.Center ATGV3.Center.Compression ATGV3.Realization
open ATGV3.Realization.OrbitEvaluation ATGV3.Upper.PairFrame
open scoped Classical

/-- Interchanging the two generators realizes the other cubic field as the
last center factor of a minimizing witness for the same multiplication tables. -/
theorem minimum_with_first_cubic_center :
    heavyMinimum order orderBasis alpha heavy (307 ^ 27) (63 * 307 ^ 8) = (21 : WithTop ℕ) ∧
    ∃ (S : Type) (hs : Fintype S),
      letI := hs
      Fintype.card S = 21 ∧
      ∃ Z : Tensor ℤ S S S, Z ≠ 0 ∧ rowRank Z = 21 ∧
        rowRank (fun v u w => Z u v w) = 21 ∧ rowRank (fun w u v => Z u v w) = 21 ∧
        Rectangular.MatrixWitness (orderTable orderBasis (heavySource heavy (NineBudget.m : ℤ)))
          (orderTable orderBasis (fun _ : Index => alpha)) (NineBudget.D : ℤ) Z ∧
        Nonempty (centroid (castTensor ℚ Z) ≃+*
          (Fin 2 → E) × ↥(IntermediateField.adjoin ℚ ({theta1} : Set E))) := by
  classical
  obtain ⟨σ, b, _, _, _, hσ, hb, _, disjoint, _, fixed⟩ :=
    NineCoefficientAlgebra.displayed_field_generators
  have hy : Nat.card SecondGroup = 3 ^ (1 : ℕ) := by
    simpa only [pow_one] using secondGroup_card
  obtain ⟨comm, size, _⟩ := cyclic_product_data galoisProduct
    (by decide : 1 ≤ (1 : ℕ)) firstGroup_card hy
  have cardJ : Fintype.card (Subgroup.zpowers b) = 3 := by
    rw [Fintype.card_zpowers, hb]
  obtain ⟨hH, hD, _, cop, _, _⟩ := NineBudget.denominator_data
  have witness := prescribed_subgroup_upper (p := 3) (a := 1) order order_spans
    orderBasis embeddings comm (Subgroup.zpowers b) σ (by decide) size cardJ
    (by simpa only [pow_one] using hσ) disjoint (0, 0) rfl heavy NineBudget.H hH
    (NineArithmetic.inverse_63 embeddings) alpha alpha_ne_zero NineBudget.m NineBudget.D
    alpha_mass cop hD denominator_divides
  obtain ⟨S, hs, dim, Z, nz, r₁, r₂, r₃, station, center⟩ := witness
  let := hs
  have width : primeWidth 3 1 = 21 := by decide
  have fieldEq : subgroupField (Subgroup.zpowers b) =
      IntermediateField.adjoin ℚ ({theta1} : Set E) :=
    (subgroupField_eq_fixedField (E := E) _).trans fixed
  refine ⟨minimum_63_307_pow8, S, hs, dim.trans width, Z, nz,
    r₁.trans width, r₂.trans width, r₃.trans width, station, ?_⟩
  exact Eq.mp (congrArg (fun F : IntermediateField ℚ E =>
    Nonempty (centroid (castTensor ℚ Z) ≃+* (Fin 2 → E) × ↥F)) fieldEq) center

end ATG.P8.NineExactWidth
