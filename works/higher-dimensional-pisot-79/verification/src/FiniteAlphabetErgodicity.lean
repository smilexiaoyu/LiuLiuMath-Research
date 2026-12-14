/-
Copyright (c) 2026 Chunqing Liu, Chuyu Liu. All rights reserved.
Released under Apache 2.0 license.

Finite alphabets eliminate the analytic quasi-compactness hypothesis in the
primitive recognizable substitution unique-ergodicity theorem. This file does
not assert recognizability of the concrete example.
-/
import PaperLib.Dynamics.SymbolicDynamics.CompactSubstitutionErgodic
import FiniteAlphabetOperators

noncomputable section
set_option autoImplicit false

namespace LiuLiuMath.Pisot79.Ergodicity

open MeasureTheory SymbolicDynamics.FullShift
open TauCeti TauCeti.Complexification

variable {A : Type*} [TopologicalSpace A] [Finite A] [DiscreteTopology A]

variable [Nontrivial A]

/-- The actual bilateral legal subshift has a unique invariant probability.
The only combinatorial assumptions are non-erasing, primitivity, and genuine
recognizability in the full legal subshift. -/
theorem finiteAlphabet_uniqueErgodic
    (ρ : A → List A)
    [MeasurableSpace (substSubshift ρ continuous_of_discreteTopology)]
    [BorelSpace (substSubshift ρ continuous_of_discreteTopology)]
    (hne : ∀ a, ρ a ≠ [])
    (hprim : IsPrimitiveSubstitution ρ)
    (hrec : IsRecognizableSubstitution ρ (continuous_of_discreteTopology) hne) :
    IsUniquelyErgodic ((substSubshift ρ continuous_of_discreteTopology).restrictShift (1 : ℤ)) := by
  exact isUniquelyErgodic_substSubshift_of_secondCountable
    continuous_of_discreteTopology hne hprim hrec
    (finiteAlphabet_quasiCompact ρ continuous_of_discreteTopology)

/-- Unique ergodicity holds for every continuous positive physical roof. -/
theorem finiteAlphabet_roofUniqueErgodic
    (ρ : A → List A)
    [MeasurableSpace (substSubshift ρ continuous_of_discreteTopology)]
    [BorelSpace (substSubshift ρ continuous_of_discreteTopology)]
    (hne : ∀ a, ρ a ≠ [])
    (hprim : IsPrimitiveSubstitution ρ)
    (hrec : IsRecognizableSubstitution ρ (continuous_of_discreteTopology) hne)
    {f : substSubshift ρ continuous_of_discreteTopology → ℝ}
    (hf : Continuous f) (hpos : ∀ x, 0 < f x) :
    (Dynamics.roofSuspensionFlow
      (substShiftHomeomorph ρ continuous_of_discreteTopology) f hf).IsUniquelyErgodic := by
  exact isUniquelyErgodic_substSuspension_of_secondCountable
    continuous_of_discreteTopology hne hprim hrec
    (finiteAlphabet_quasiCompact ρ continuous_of_discreteTopology) hf hpos

#print axioms finiteAlphabet_quasiCompact
#print axioms finiteAlphabet_uniqueErgodic
#print axioms finiteAlphabet_roofUniqueErgodic

end LiuLiuMath.Pisot79.Ergodicity
