import RauzyN4.OriginalRootPointedGermNormalization
import RauzyN4.OriginalRootLocalNeighborhoodExcision

/-! Point-preserving local homology normalization through actual open germ
homeomorphisms and proved excision, in every degree. Each finite row STILL
carries a real marked point. No root H2 values or finite pointed-germ
classification, manifold, disk or ball recognition are asserted. -/
noncomputable section
open Set Topology CategoryTheory CategoryTheory.Limits
open DifferentialGeometry.Topology
namespace RauzyN4.PunctureGeometry.CompleteHitTower
open Coloured.Common.OriginalLC1
set_option autoImplicit false
set_option maxHeartbeats 12000000

variable {r : Fin 12} {n : ℕ} {x : rootContact r}

def Position.openGermLocalHomologyIso (P : Position r n x) (d : ℕ) :
    integralLocalHomology d (⟨P.normalizedPoint,P.normalizedPoint_in_modelOpen⟩ : P.modelOpen) ≅
      integralLocalHomology d (⟨x,rootGermOpen_self r n x⟩ : rootGermOpen r n x) := by
  have h := integralLocalHomologyHomeomorphIso d P.germChart
    (⟨P.normalizedPoint,P.normalizedPoint_in_modelOpen⟩ : P.modelOpen)
  rw [P.germChart_point] at h
  exact h

/-- Exact local homology of the marked row carrier equals the ORIGINAL root
local homology. Excision is applied on both sides of the open chart. -/
def Position.canonicalLocalHomologyIso (P : Position r n x) (d : ℕ) :
    integralLocalHomology d P.normalizedPoint ≅ integralLocalHomology d x :=
  (integralLocalHomologyNeighborhoodIso d P.normalizedPoint P.modelOpen
    P.modelOpen_isOpen P.normalizedPoint_in_modelOpen).symm ≪≫
  P.openGermLocalHomologyIso d ≪≫
  integralLocalHomologyNeighborhoodIso d x (rootGermOpen r n x)
    (rootGermOpen_isOpen r n x) (rootGermOpen_self r n x)

/-- Project coefficient convention on the unchanged punctured root pair. -/
def Position.originalLocalHomologyIso (P : Position r n x) (d : ℕ) :
    OriginalIntegralHomology.rootLocalHomology r x d ≅
      integralLocalHomology d P.normalizedPoint :=
  (CanonicalLocalBridge.originalCanonicalLocalHomologyIso r x d).symm ≪≫
    (P.canonicalLocalHomologyIso d).symm

theorem Position.model_local_H0_zero (P : Position r n x) :
    IsZero (integralLocalHomology 0 P.normalizedPoint) :=
  (CanonicalLocalBridge.originalCanonicalLocalH0_isZero r x).of_iso
    (P.canonicalLocalHomologyIso 0)

theorem Position.model_local_H1_zero (P : Position r n x) :
    IsZero (integralLocalHomology 1 P.normalizedPoint) :=
  (CanonicalLocalBridge.originalCanonicalLocalH1_isZero r x).of_iso
    (P.canonicalLocalHomologyIso 1)

/-- Adjacent actual normalized points have isomorphic local groups even
before hit multiplicity stabilizes. These maps retain the original root. -/
def Position.localHomologyStep (P : Position r n x) (d : ℕ) :
    integralLocalHomology d P.normalizedPoint ≅
      integralLocalHomology d (advance P).normalizedPoint :=
  P.canonicalLocalHomologyIso d ≪≫ ((advance P).canonicalLocalHomologyIso d).symm

theorem Position.localHomologyStep_root_square (P : Position r n x) (d : ℕ) :
    (P.localHomologyStep d).hom ≫ ((advance P).canonicalLocalHomologyIso d).hom =
      (P.canonicalLocalHomologyIso d).hom := by
  simp [Position.localHomologyStep,Category.assoc]

def traceLocalHomologyTransport (r : Fin 12) (x : rootContact r) (a b d : ℕ) :
    integralLocalHomology d (trace r x a).normalizedPoint ≅
      integralLocalHomology d (trace r x b).normalizedPoint :=
  (trace r x a).canonicalLocalHomologyIso d ≪≫
    ((trace r x b).canonicalLocalHomologyIso d).symm

theorem traceLocalHomologyTransport_comp (r : Fin 12) (x : rootContact r)
    (a b c d : ℕ) :
    traceLocalHomologyTransport r x a b d ≪≫ traceLocalHomologyTransport r x b c d =
      traceLocalHomologyTransport r x a c d := by
  apply Iso.ext
  simp [traceLocalHomologyTransport,Category.assoc]

/-- No unproved normalization or point-type parameter in this public term. -/
def originalRootLocalHomologyAtTraceIso (r : Fin 12) (x : rootContact r) (n d : ℕ) :
    OriginalIntegralHomology.rootLocalHomology r x d ≅
      integralLocalHomology d (trace r x n).normalizedPoint :=
  (trace r x n).originalLocalHomologyIso d

end RauzyN4.PunctureGeometry.CompleteHitTower
