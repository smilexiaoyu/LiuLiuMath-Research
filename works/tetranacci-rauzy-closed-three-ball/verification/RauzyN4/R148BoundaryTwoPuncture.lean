import RauzyN4.R148BoundaryProtectedMinimizer
import RauzyN4.R148ActualPunctureH1

/-! Integer homology of the actual boundary with two distinct points deleted.
The map is the actual oriented puncture connecting map and the accepted
coefficient/subspace equivalences, not an assumed model of an annulus. -/
noncomputable section
open Set Topology CategoryTheory CategoryTheory.Limits
open DifferentialGeometry.Topology
namespace RauzyN4.R148BoundaryTwoPuncture
open R148BoundaryOpenPunctureH0 R148BoundaryOpenPunctureWinding
open R148BoundaryProtectedMinimizer R148ActualPunctureH1 R148BoundaryAbsoluteHomology
set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

abbrev twoPuncture (a b : BoundarySpace) : Set BoundarySpace := {a,b}ᶜ

/-- A coordinate-preserving equivalence of the actual iterated deletion. -/
def deletionHomeomorph (a b : BoundarySpace) (hab : a ≠ b) :
    ({(⟨b,Ne.symm hab⟩ : ({a}ᶜ : Set BoundarySpace))}ᶜ : Set ({a}ᶜ : Set BoundarySpace)) ≃ₜ
      twoPuncture a b :=
  (punctureHomeomorph ({a}ᶜ : Set BoundarySpace) ⟨b,Ne.symm hab⟩).trans
    (Homeomorph.setCongr (by ext x; simp only [twoPuncture,mem_sdiff,
      mem_compl_iff,mem_insert_iff,mem_singleton_iff]; tauto))

/-- Filling the second point lands in the already proved acyclic first
puncture, so its complete H1 is the actual local winding subgroup. -/
theorem windingMap_bijective (a b : BoundarySpace) (hab : a ≠ b) :
    Function.Bijective (windingMap ({a}ᶜ : Set BoundarySpace) isOpen_compl_singleton
      (⟨b,Ne.symm hab⟩ : ({a}ᶜ : Set BoundarySpace))) := by
  let U : Set BoundarySpace := {a}ᶜ
  let p : U := ⟨b,Ne.symm hab⟩
  have hpr : U ≠ univ := by
    intro he
    have h : a ∈ U := he.symm ▸ mem_univ a
    exact h (mem_singleton a)
  refine ⟨windingMap_injective U isOpen_compl_singleton hpr p,?_⟩
  intro z
  have hz : punctureInclusion U p 1 z = 0 :=
    (ModuleCat.subsingleton_of_isZero (actualPunctureH1_isZero a)).elim _ _
  exact (windingMap_exact U isOpen_compl_singleton p z).mp hz

/-- The genuine two-point complement has integral H1 exactly Z. -/
def twoPunctureH1Equiv (a b : BoundarySpace) (hab : a ≠ b) :
    ℤ ≃ₗ[ℤ] integralSingularHomology 1 (twoPuncture a b) :=
  (LinearEquiv.ofBijective
    (windingMap ({a}ᶜ : Set BoundarySpace) isOpen_compl_singleton
      (⟨b,Ne.symm hab⟩ : ({a}ᶜ : Set BoundarySpace)))
    (windingMap_bijective a b hab)).trans
      ((integerCoefficientIso 1
        ({(⟨b,Ne.symm hab⟩ : ({a}ᶜ : Set BoundarySpace))}ᶜ : Set ({a}ᶜ : Set BoundarySpace))).symm.toLinearEquiv.trans
        (integralSingularHomologyHomotopyEquiv 1 (deletionHomeomorph a b hab).toHomotopyEquiv))

end RauzyN4.R148BoundaryTwoPuncture
