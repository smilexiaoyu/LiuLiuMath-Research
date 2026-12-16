import RauzyN4.IntegralSingularContraction
import Mathlib.AlgebraicTopology.SingularHomology.HomologyZero
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Category.ModuleCat.Colimits
import Mathlib.Algebra.Homology.HomologicalComplexAbelian
import Mathlib.Algebra.Homology.HomologySequence
import Mathlib.Topology.Homotopy.Contractible
import Mathlib.Topology.Category.TopCat.Limits.Basic

/-! Integral singular chains and actual relative pairs. These are not nerve
chains. Relative homology is the homology of the cokernel of the inclusion
of ALL singular chains in the subspace. -/
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicTopology
namespace RauzyN4.IntegerHomology
set_option maxHeartbeats 4000000

abbrev coefficients : ModuleCat.{0} ℤ := IntegralSingular.coefficients
abbrev chains : TopCat.{0} ⥤ ChainComplex (ModuleCat.{0} ℤ) ℕ :=
  IntegralSingular.chains
abbrev homology (X : TopCat.{0}) (n : ℕ) : ModuleCat.{0} ℤ :=
  (chains.obj X).homology n

theorem positive_isZero (X : TopCat.{0}) [ContractibleSpace X]
    (n : ℕ) (hn : n ≠ 0) : IsZero (homology X n) :=
  IntegralSingular.contractible_positive_isZero X n hn

/-- Canonical augmentation, not just an equality of abstract ranks. -/
def zeroIso (X : TopCat.{0}) [PathConnectedSpace X] : homology X 0 ≅ coefficients :=
  @asIso _ _ _ _ (X.singularHomology₀ε coefficients)
    (TopCat.instIsIsoSingularHomology₀εOfPathConnectedSpaceCarrier X coefficients)

def inclusion (X : TopCat.{0}) (A : Set X) : TopCat.of A ⟶ X :=
  TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩

instance inclusion_mono (X : TopCat.{0}) (A : Set X) : Mono (inclusion X A) :=
  ConcreteCategory.mono_of_injective _ Subtype.val_injective

/-- The actual quotient singular chain complex C_*(X;Z)/C_*(A;Z). -/
abbrev relativeChains (X : TopCat.{0}) (A : Set X) : ChainComplex (ModuleCat.{0} ℤ) ℕ :=
  cokernel (chains.map (inclusion X A))

abbrev relativeHomology (X : TopCat.{0}) (A : Set X) (n : ℕ) : ModuleCat.{0} ℤ :=
  (relativeChains X A).homology n

def pairSequence (X : TopCat.{0}) (A : Set X) :
    ShortComplex (ChainComplex (ModuleCat.{0} ℤ) ℕ) :=
  ShortComplex.cokernelSequence (chains.map (inclusion X A))

theorem pairSequence_shortExact (X : TopCat.{0}) (A : Set X) :
    (pairSequence X A).ShortExact where
  exact := ShortComplex.cokernelSequence_exact _
  mono_f := by
    change Mono (((singularChainComplexFunctor (ModuleCat.{0} ℤ)).obj coefficients).map (inclusion X A))
    infer_instance
  epi_g := by change Epi (cokernel.π (chains.map (inclusion X A))); infer_instance

/-- An actual connecting morphism in the original pair's singular sequence. -/
def connecting (X : TopCat.{0}) (A : Set X) (n : ℕ) :
    relativeHomology X A (n+1) ⟶ homology (TopCat.of A) n :=
  (pairSequence_shortExact X A).δ (n+1) n (by simp)

/-- All positive punctured degrees, with no assumption about A. The two
vanishing ambient groups are PROVED from contractibility. -/
def relativeSuccIso (X : TopCat.{0}) [ContractibleSpace X]
    (A : Set X) (n : ℕ) (hn : n ≠ 0) :
    relativeHomology X A (n+1) ≅ homology (TopCat.of A) n :=
  (pairSequence_shortExact X A).δIso (n+1) n (by simp)
    (positive_isZero X (n+1) (by omega)) (positive_isZero X n hn)

end RauzyN4.IntegerHomology
