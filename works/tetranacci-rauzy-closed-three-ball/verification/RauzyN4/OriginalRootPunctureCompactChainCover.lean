import RauzyN4.OriginalRootPunctureCompactAvoidingCofaceCover
import DifferentialGeometry.Topology.Homology.ChainSupportCompact
import DifferentialGeometry.External.CanonicalTopology.Topology.Homology.SubdivisionSmallness
import DifferentialGeometry.Topology.Homology.UniversalCoefficientsOne

/-! Every actual finite singular chain in an unchanged punctured root admits
one compact carrier and one finite complete avoiding-coface scale. Exact
restriction and barycentric subdivision then give a chain small for that SAME
finite cover. For a zero H1 class this packages a genuine singular 2-chain
witness; it is not yet a finite-nerve triangle filling or direct-limit result. -/
noncomputable section
open Set Filter Topology Metric CategoryTheory CategoryTheory.Limits AlgebraicTopology ContinuousMap
open DifferentialGeometry.Topology
namespace RauzyN4.PunctureGeometry
set_option maxHeartbeats 8000000

structure ChainAvoidingCofaceCarrier {r : Fin 12} {x : rootContact r}
    (n : ℕ) (c : (integralSingularChains (Puncture r x)).X n) where
  carrier : Set (Puncture r x)
  compact : IsCompact carrier
  carried : c ∈ integralSingularChainsIn n carrier
  coverData : CompactAvoidingCofaceCover carrier

namespace ChainAvoidingCofaceCarrier
variable {r : Fin 12} {x : rootContact r} {n : ℕ}
variable {c : (integralSingularChains (Puncture r x)).X n}

abbrev Vertex (D : ChainAvoidingCofaceCarrier n c) := D.coverData.Vertex

def subspaceOpenSet (D : ChainAvoidingCofaceCarrier n c) (B : D.Vertex) :
    Set D.carrier := Subtype.val ⁻¹' D.coverData.openSet B

theorem subspaceOpenSet_isOpen (D : ChainAvoidingCofaceCarrier n c)
    (B : D.Vertex) : IsOpen (D.subspaceOpenSet B) :=
  (D.coverData.openSet_isOpen B).preimage continuous_subtype_val

theorem subspaceOpenSet_covers (D : ChainAvoidingCofaceCarrier n c)
    (y : D.carrier) : ∃ B : D.Vertex, y ∈ D.subspaceOpenSet B := by
  obtain ⟨B,hB⟩ := D.coverData.covers y.property
  exact ⟨B,hB⟩

def restrictedChain (D : ChainAvoidingCofaceCarrier n c) :
    (integralSingularChains D.carrier).X n :=
  integralSingularChainRestriction n D.carrier ⟨c,D.carried⟩

theorem restrictedChain_inclusion (D : ChainAvoidingCofaceCarrier n c) :
    (integralSingularChainMap (singularSubspaceInclusion D.carrier)).f n
      D.restrictedChain = c :=
  integralSingularChainRestriction_inclusion n D.carrier ⟨c,D.carried⟩

theorem exists_restricted_subdivision_small
    (D : ChainAvoidingCofaceCarrier n c) :
    ∃ N : ℕ, ∀ k ≥ N,
      integralSingularSubdivisionIterate n k D.restrictedChain ∈
        integralSingularSmallChains n D.subspaceOpenSet :=
  exists_integralSingularSubdivisionIterate_small n D.subspaceOpenSet
    D.subspaceOpenSet_isOpen D.subspaceOpenSet_covers D.restrictedChain

theorem restrictedSubdivision_inclusion
    (D : ChainAvoidingCofaceCarrier n c) (k : ℕ) :
    (integralSingularChainMap (singularSubspaceInclusion D.carrier)).f n
      (integralSingularSubdivisionIterate n k D.restrictedChain) =
        integralSingularSubdivisionIterate n k c := by
  rw [← integralSingularSubdivisionIterate_map,
    D.restrictedChain_inclusion]

theorem boundary_carried
    {c : (integralSingularChains (Puncture r x)).X (n+1)}
    (D : ChainAvoidingCofaceCarrier (n+1) c) :
    (integralSingularChains (Puncture r x)).d (n+1) n c ∈
      integralSingularChainsIn n D.carrier :=
  integralSingularChainsIn_boundary n D.carrier D.carried

end ChainAvoidingCofaceCarrier

theorem chainAvoidingCofaceCarrier_nonempty
    {r : Fin 12} {x : rootContact r} (n : ℕ)
    (c : (integralSingularChains (Puncture r x)).X n) :
    Nonempty (ChainAvoidingCofaceCarrier n c) := by
  obtain ⟨K,hK,hc⟩ := exists_isCompact_integralSingularChainsIn n c
  exact ⟨⟨K,hK,hc,compactAvoidingCofaceCover K hK⟩⟩

noncomputable def chainAvoidingCofaceCarrier
    {r : Fin 12} {x : rootContact r} (n : ℕ)
    (c : (integralSingularChains (Puncture r x)).X n) :
    ChainAvoidingCofaceCarrier n c :=
  Classical.choice (chainAvoidingCofaceCarrier_nonempty n c)

structure NullH1CompactAvoidingFill {r : Fin 12} {x : rootContact r}
    (z : integralSingularCycles 0 (Puncture r x)) where
  fill : (integralSingularChains (Puncture r x)).X 2
  boundary : integralSingularBoundaryToCycles 0 (Puncture r x) fill = z
  carrierData : ChainAvoidingCofaceCarrier 2 fill

namespace NullH1CompactAvoidingFill
variable {r : Fin 12} {x : rootContact r}
variable {z : integralSingularCycles 0 (Puncture r x)}

theorem fill_boundary_chain (D : NullH1CompactAvoidingFill z) :
    (integralSingularChains (Puncture r x)).d 2 1 D.fill = z.val := by
  have h := congrArg Subtype.val D.boundary
  simpa [integralSingularBoundaryToCycles_coe] using h

theorem subdivided_fill_boundary (D : NullH1CompactAvoidingFill z)
    (k : ℕ) :
    (integralSingularChains (Puncture r x)).d 2 1
        (integralSingularSubdivisionIterate 2 k D.fill) =
      integralSingularSubdivisionIterate 1 k z.val := by
  rw [integralSingularSubdivisionIterate_boundary,
    D.fill_boundary_chain]

theorem exists_small_restricted_fill
    (D : NullH1CompactAvoidingFill z) :
    ∃ N : ℕ, ∀ k ≥ N,
      integralSingularSubdivisionIterate 2 k
          D.carrierData.restrictedChain ∈
        integralSingularSmallChains 2 D.carrierData.subspaceOpenSet :=
  D.carrierData.exists_restricted_subdivision_small

end NullH1CompactAvoidingFill

theorem nullH1CompactAvoidingFill_nonempty
    {r : Fin 12} {x : rootContact r}
    (z : integralSingularCycles 0 (Puncture r x))
    (hz : integralSingularCycleClass 0 (Puncture r x) z = 0) :
    Nonempty (NullH1CompactAvoidingFill z) := by
  obtain ⟨b,hb⟩ :=
    (integralSingularCycleClass_eq_zero_iff 0 (Puncture r x) z).1 hz
  exact ⟨⟨b,hb,chainAvoidingCofaceCarrier 2 b⟩⟩

noncomputable def nullH1CompactAvoidingFill
    {r : Fin 12} {x : rootContact r}
    (z : integralSingularCycles 0 (Puncture r x))
    (hz : integralSingularCycleClass 0 (Puncture r x) z = 0) :
    NullH1CompactAvoidingFill z :=
  Classical.choice (nullH1CompactAvoidingFill_nonempty z hz)

end RauzyN4.PunctureGeometry
