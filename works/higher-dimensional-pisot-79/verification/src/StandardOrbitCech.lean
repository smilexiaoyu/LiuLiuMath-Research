import DiagonalOrbitCech
import Mathlib.Topology.Algebra.ConstMulAction

/-! # The standard topological finite orbit quotient

Authors: Chunqing Liu, Chuyu Liu.
-/

set_option autoImplicit false
noncomputable section

open LiuLiuMath.CRC.Suspension Topology

namespace Pisot79.CechBridge

variable (G X : Type*) [Group G] [Fintype G] [TopologicalSpace X]
  [MulAction G X] [ContinuousConstSMul G X]

/-- The geometric quotient hypotheses are proved for the ordinary orbit
quotient with its ordinary quotient topology. -/
def standardOrbitQuotient :
    OrbitQuotient G (X := X) (Y := Quotient (MulAction.orbitRel G X)) where
  map := ⟨Quotient.mk'', continuous_quotient_mk'⟩
  isQuotientMap := isQuotientMap_quotient_mk'
  continuous_smul := continuous_const_smul
  orbit_iff x y := by
    constructor
    · intro h
      obtain ⟨g, hg⟩ := Quotient.exact h.symm
      exact ⟨g, hg.symm⟩
    · rintro ⟨g, hg⟩
      apply Eq.symm
      apply Quotient.sound
      exact ⟨g, hg.symm⟩

variable {G X} {Y : Type*} [TopologicalSpace Y]

/-- A fully proved computation for the standard diagonal orbit quotient. -/
def standardDiagonalCechEquiv [CompactSpace X] [T2Space X] [PreconnectedSpace X]
    [CompactSpace Y] [T2Space Y]
    (q : OrbitQuotient G (X := X) (Y := Y)) (x₀ : X) :
    Cech.H (Quotient (MulAction.orbitRel G (X × X))) ≃ₗ[ℚ]
      Cech.H Y × Cech.H Y :=
  diagonalOrbitCechEquiv q (standardOrbitQuotient G (X × X)) x₀

end Pisot79.CechBridge

#print axioms Pisot79.CechBridge.standardDiagonalCechEquiv
