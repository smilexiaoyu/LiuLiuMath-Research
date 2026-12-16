import RauzyN4.OriginalEndLayerGenerators
import RauzyN4.OriginalEndLayerKernel
import Mathlib.GroupTheory.QuotientGroup.Basic

/-! A fixed finite ORIGINAL PL interlayer presents the actual closed end
group as a quotient by exactly the relations visible in later original
layers. This is not a finite-presentation claim: the relation kernel may
still need infinitely many normal generators. -/
noncomputable section
open Set Topology Classical
open DifferentialGeometry.Topology
namespace RauzyN4.OriginalEndFixedSourceQuotient
open SphericalCoreDomains OriginalPLSurfaceCore OriginalComplementComponents
open OriginalLayerExhaustion OriginalIncompressibleEndSurfaces OriginalLayerMaps
open OriginalEndPi1Goal OriginalEndLayerGenerators OriginalEndLayerKernel
set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

variable (O:Set SphereThree)(hO:ControlledDomain O)(p:SphereThree)(hp:p∉O)

def originalQuotientEquiv (m n:ℕ)(i:Index O)
    (h:LayerCapture (core O hO p hp m) (core O hO p hp n) i)
    (b:layer O hO p hp m n i) :
    (FundamentalGroup (layer O hO p hp m n i) b ⧸ (branchMap O hO p hp m n i b).ker) ≃*
      FundamentalGroup (closedEndBranch (core O hO p hp m) i)
        (layerToBranch (core O hO p hp m) (core O hO p hp n) i b) :=
  QuotientGroup.quotientKerEquivOfSurjective (branchMap O hO p hp m n i b) (h b)

theorem quotient_value_is_original_inclusion (m n:ℕ)(i:Index O)
    (h:LayerCapture (core O hO p hp m) (core O hO p hp n) i)
    (b:layer O hO p hp m n i)(g:FundamentalGroup (layer O hO p hp m n i) b) :
    originalQuotientEquiv O hO p hp m n i h b (QuotientGroup.mk g)=
      branchMap O hO p hp m n i b g := rfl

theorem exists_original_fixed_source_quotient (m:ℕ) :
    ∃n:ℕ,m<n ∧ ∀i:Index O,∀b:layer O hO p hp m n i,
      ∃e:(FundamentalGroup (layer O hO p hp m n i) b ⧸ (branchMap O hO p hp m n i b).ker) ≃*
        FundamentalGroup (closedEndBranch (core O hO p hp m) i)
          (layerToBranch (core O hO p hp m) (core O hO p hp n) i b),
        (∀g,e (QuotientGroup.mk g)=branchMap O hO p hp m n i b g) ∧
        (branchMap O hO p hp m n i b).ker=
          ⨆k:{k:ℕ // n≤k},(transitionMap O hO p hp m n i b k.val k.property).ker := by
  obtain ⟨n,hmn,hn⟩:=all_ends_uniform_capture O hO p hp m
  refine ⟨n,hmn,?_⟩
  intro i b
  exact ⟨originalQuotientEquiv O hO p hp m n i (hn n le_rfl i) b,
    quotient_value_is_original_inclusion O hO p hp m n i (hn n le_rfl i) b,
    exact_fixed_source_kernel O hO p hp m n i b⟩

end RauzyN4.OriginalEndFixedSourceQuotient
