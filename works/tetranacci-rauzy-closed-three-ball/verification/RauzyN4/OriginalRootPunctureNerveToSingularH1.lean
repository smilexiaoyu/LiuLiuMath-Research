import RauzyN4.OriginalRootPunctureHitSingularChains
import DifferentialGeometry.Topology.Homology.UniversalCoefficientsOneLinearEquiv

/-! Descend the actual original-valued edge realization of the finite
realized-hit relation to integral singular first homology of the unchanged
punctured root. The degree-one boundary square and actual triangle fillings
are used directly. This constructs a genuine H1 map; it does not yet prove
surjectivity, injectivity, refinement compatibility, or any point-type value. -/
noncomputable section
open Set Filter Topology Metric CategoryTheory CategoryTheory.Limits AlgebraicTopology ContinuousMap
open DifferentialGeometry.Topology
namespace RauzyN4.PunctureGeometry
open RauzyN4.Coloured.Common.OriginalLC1
open RauzyN4.DowkerOne
set_option maxHeartbeats 7000000

abbrev HitRelationCycles (r : Fin 12) (x : rootContact r) (n : ℕ) :=
  LinearMap.ker (DowkerOne.d1 (HitRelation r x n))

/-- Repackage an additive homomorphism as an integer-linear map while
respecting the explicitly selected integer-module structures. -/
def intLinearMapOfAddMonoidHom {M N : Type*} [AddCommGroup M] [AddCommGroup N]
    [mM : Module ℤ M] [mN : Module ℤ N] (f : M →+ N) : M →ₗ[ℤ] N where
  toFun := f
  map_add' := f.map_add
  map_smul' k z := by
    change f (mM.smul k z) = mN.smul k (f z)
    rw [int_smul_eq_zsmul mM k z, int_smul_eq_zsmul mN k (f z)]
    exact f.map_zsmul k z

/-- An actual finite relation cycle realized by the chosen original paths is
an actual integral singular cycle in the same punctured root. -/
def hitCycleAddMap (r : Fin 12) (x : rootContact r) (n : ℕ) :
    HitRelationCycles r x n →+
      integralSingularCycles 0 (Puncture r x) where
  toFun z := ⟨hitEdgeChainMap r x n z.val, by
    have h := LinearMap.congr_fun (hitEdgeChain_boundary r x n) z.val
    change (integralSingularChains (Puncture r x)).d 1 0
      (hitEdgeChainMap r x n z.val) =
      hitVertexChainMap r x n (DowkerOne.d1 (HitRelation r x n) z.val) at h
    rw [z.property, map_zero] at h
    exact h⟩
  map_zero' := Subtype.ext (map_zero (hitEdgeChainMap r x n))
  map_add' a b := Subtype.ext (map_add (hitEdgeChainMap r x n) a.val b.val)

def hitCycleMap (r : Fin 12) (x : rootContact r) (n : ℕ) :
    HitRelationCycles r x n →ₗ[ℤ]
      integralSingularCycles 0 (Puncture r x) :=
  intLinearMapOfAddMonoidHom (hitCycleAddMap r x n)

@[simp] theorem hitCycleMap_coe
    (r : Fin 12) (x : rootContact r) (n : ℕ)
    (z : HitRelationCycles r x n) :
    (hitCycleMap r x n z).val = hitEdgeChainMap r x n z.val :=
  rfl

/-- Send an actual realized relation cycle to its actual singular homology
class in the unchanged punctured root. -/
def hitCycleClassMap (r : Fin 12) (x : rootContact r) (n : ℕ) :
    HitRelationCycles r x n →ₗ[ℤ]
      integralSingularHomology 1 (Puncture r x) :=
  (integralSingularCycleClassLinearMap 0 (Puncture r x)).comp
    (hitCycleMap r x n)

/-- Every finite relation triangle boundary maps to an actual singular
boundary in the same punctured root, so the cycle-class map kills the literal
simplicial boundary submodule. -/
theorem hitCycleClassMap_vanishes_on_boundaries
    (r : Fin 12) (x : rootContact r) (n : ℕ) :
    DowkerOne.cycleBoundaries (HitRelation r x n) ≤
      LinearMap.ker (hitCycleClassMap r x n) := by
  intro z hz
  rw [LinearMap.mem_ker]
  change integralSingularCycleClassLinearMap 0 (Puncture r x)
      (hitCycleMap r x n z) = 0
  change z.val ∈ LinearMap.range (DowkerOne.d2 (HitRelation r x n)) at hz
  obtain ⟨c,hc⟩ := hz
  rw [← integralSingularCycleClassLinearMap_boundary 0 (Puncture r x)
    (hitTriangleFillMap r x n c)]
  congr 1
  apply Subtype.ext
  rw [hitCycleMap_coe, integralSingularBoundaryToCycles_coe]
  have h := LinearMap.congr_fun (hitTriangleFillMap_boundary r x n) c
  change (integralSingularChains (Puncture r x)).d 2 1
      (hitTriangleFillMap r x n c) =
    hitEdgeChainMap r x n (DowkerOne.d2 (HitRelation r x n) c) at h
  rw [hc] at h
  exact h.symm

/-- The actual relation-chain realization descends to a genuine integral
homology map from the finite realized-hit simplicial H1. -/
def hitSimplicialH1ToPuncture
    (r : Fin 12) (x : rootContact r) (n : ℕ) :
    hitSimplicialH1 r x n →ₗ[ℤ]
      integralSingularHomology 1 (Puncture r x) :=
  (DowkerOne.cycleBoundaries (HitRelation r x n)).liftQ
    (hitCycleClassMap r x n)
    (hitCycleClassMap_vanishes_on_boundaries r x n)

@[simp] theorem hitSimplicialH1ToPuncture_mk
    (r : Fin 12) (x : rootContact r) (n : ℕ)
    (z : HitRelationCycles r x n) :
    hitSimplicialH1ToPuncture r x n (Submodule.Quotient.mk z) =
      integralSingularCycleClassLinearMap 0 (Puncture r x)
        (hitCycleMap r x n z) := by
  rfl

/-- Compose the verified Dowker H1 equivalence with the actual original-valued
singular-chain realization. This is a map from the avoiding relation H1 into
the unchanged punctured-root singular H1; no isomorphism claim is made. -/
def avoidingSimplicialH1ToPuncture
    (r : Fin 12) (x : rootContact r) (n : ℕ) :
    avoidingSimplicialH1 r x n →ₗ[ℤ]
      integralSingularHomology 1 (Puncture r x) :=
  (hitSimplicialH1ToPuncture r x n).comp
    (originalAvoidingHitH1Equiv r x n).toLinearMap

end RauzyN4.PunctureGeometry

namespace RauzyN4.PunctureGeometry

/-- Canonical public name retained for the actual realized-hit nerve H1 map. -/
abbrev hitNerveToSingularH1 := hitSimplicialH1ToPuncture

/-- The avoiding-coface H1 map obtained through the verified finite Dowker
chain equivalence and the same actual punctured-root singular realization. -/
abbrev avoidingNerveToSingularH1 := avoidingSimplicialH1ToPuncture

end RauzyN4.PunctureGeometry
