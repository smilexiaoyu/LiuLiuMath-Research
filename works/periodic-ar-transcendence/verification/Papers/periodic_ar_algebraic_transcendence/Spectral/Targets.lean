/-
Copyright (c) 2026 Chunqing Liu, Chuyu Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chunqing Liu, Chuyu Liu
-/
module

public import Papers.periodic_ar_algebraic_transcendence.Spectral.StrictPisot
public import Papers.periodic_ar_algebraic_transcendence.BalancedPairs.Specified

/-!
# Exact AR spectral interfaces and their proofs

The three interface propositions are all proved below by specializing the
general arbitrary-alphabet results. The last requires termination for the
specified first-letter prefix. No spectral hypothesis is added to coverage.
-/

namespace Papers.periodic_ar_algebraic_transcendence

public section

/-- The general Avila--Delecroix spectral conclusion for every covering finite directive.
`Matrix.IsPisotMatrix` includes simplicity of the expanding root and contraction
of every other complex root below one. -/
@[expose] def PeriodicARStrictPisotStatement : Prop :=
  ∀ n : ℕ, 2 ≤ n → ∀ p : List (Fin n), (∀ i, i ∈ p) →
    (Papers.periodic_ar_algebraic_transcendence.incidence p).IsPisotMatrix

/-- The exact input to the existing Liu--Liu real-suspension theorem.
This additionally requires rational characteristic-polynomial irreducibility. -/
@[expose] def PeriodicARIrreduciblePisotStatement : Prop :=
  ∀ n : ℕ, 2 ≤ n → ∀ p : List (Fin n), (∀ i, i ∈ p) →
    SymbolicDynamics.Substitution.IsIrreduciblePisot (arSubstitution p)

/-- The finite-return-pair assertion for the specified prefix `[a]` of the actual
prefix limit, without an added spectral hypothesis. -/
@[expose] def PeriodicARSpecifiedBPAStatement : Prop :=
  ∀ n : ℕ, 2 ≤ n → ∀ (a : Fin n) (tail : List (Fin n)) (u : ℕ → Fin n),
    (∀ i, i ∈ a :: tail) → Papers.periodic_ar_algebraic_transcendence.IsLimitWord (a :: tail) a u →
      SymbolicDynamics.Substitution.TerminatesWithCoincidence
        (arSubstitution (a :: tail)) u [a]

/-- The strict Pisot interface follows from the general finite-alphabet proof. -/
theorem periodicARStrictPisot : PeriodicARStrictPisotStatement := by
  intro n hn p hp
  exact incidence_isPisotMatrix (by simpa using hn) hp

/-- The rational characteristic polynomial is irreducible as required. -/
theorem periodicARIrreduciblePisot : PeriodicARIrreduciblePisotStatement := by
  intro n hn p hp
  exact arSubstitution_isIrreduciblePisot (by simpa using hn) hp

/-- The algorithm terminates for the specified one-letter prefix itself. -/
theorem periodicARSpecifiedBPA : PeriodicARSpecifiedBPAStatement := by
  intro n hn a tail u hcov hu
  exact arLimit_terminatesWithCoincidence (by simpa using hn) hcov hu

end

end Papers.periodic_ar_algebraic_transcendence
