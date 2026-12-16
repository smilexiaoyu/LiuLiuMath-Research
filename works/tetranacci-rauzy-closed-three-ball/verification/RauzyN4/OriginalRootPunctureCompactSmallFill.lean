import RauzyN4.OriginalRootPunctureCompactChainCover
import DifferentialGeometry.External.CanonicalTopology.Topology.Homology.CarrierMaps

/-! Push the compact-carrier small subdivisions back into the unchanged
punctured root. The actual subdivided singular 2-chain is small for one finite
family of complete avoiding coface opens and has exactly the subdivided
original cycle as boundary. This still does not convert that small fill into
finite nerve triangles or prove eventual kernel killing. -/
noncomputable section
open Set Filter Topology Metric CategoryTheory CategoryTheory.Limits AlgebraicTopology ContinuousMap
open DifferentialGeometry.Topology
namespace RauzyN4.PunctureGeometry
open RauzyN4.Coloured.Common.OriginalLC1
set_option maxHeartbeats 8000000

universe u v w
variable {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
variable {ι : Type v} {κ : Type w}

theorem integralSingularSmallChains_map
    (n : ℕ) (f : C(X,Y)) (U : ι → Set X) (V : κ → Set Y)
    (hUV : ∀ i, ∃ j, MapsTo f (U i) (V j))
    {c : (integralSingularChains X).X n}
    (hc : c ∈ integralSingularSmallChains n U) :
    (integralSingularChainMap f).f n c ∈ integralSingularSmallChains n V := by
  have hle : integralSingularSmallChains n U ≤
      Submodule.comap ((integralSingularChainMap f).f n).hom
        (integralSingularSmallChains n V) := by
    unfold integralSingularSmallChains
    apply iSup_le
    intro i d hd
    obtain ⟨j,hij⟩ := hUV i
    exact Submodule.mem_iSup_of_mem j
      (integralSingularChainsIn_map n f hij hd)
  exact hle hc

namespace ChainAvoidingCofaceCarrier
variable {r : Fin 12} {x : rootContact r} {n : ℕ}
variable {c : (integralSingularChains (Puncture r x)).X n}

abbrev ambientOpenSet (D : ChainAvoidingCofaceCarrier n c) (B : D.Vertex) :
    Set (Puncture r x) := D.coverData.openSet B

theorem restrictedSubdivision_ambient_small
    (D : ChainAvoidingCofaceCarrier n c) (k : ℕ)
    (hk : integralSingularSubdivisionIterate n k D.restrictedChain ∈
      integralSingularSmallChains n D.subspaceOpenSet) :
    integralSingularSubdivisionIterate n k c ∈
      integralSingularSmallChains n D.ambientOpenSet := by
  rw [← D.restrictedSubdivision_inclusion k]
  exact integralSingularSmallChains_map n
    (singularSubspaceInclusion D.carrier)
    D.subspaceOpenSet D.ambientOpenSet
    (fun B => ⟨B,fun y hy => hy⟩) hk

theorem exists_ambient_subdivision_small
    (D : ChainAvoidingCofaceCarrier n c) :
    ∃ N : ℕ, ∀ k ≥ N,
      integralSingularSubdivisionIterate n k c ∈
        integralSingularSmallChains n D.ambientOpenSet := by
  obtain ⟨N,hN⟩ := D.exists_restricted_subdivision_small
  exact ⟨N,fun k hk => D.restrictedSubdivision_ambient_small k (hN k hk)⟩

theorem ambientOpenSet_isOpen (D : ChainAvoidingCofaceCarrier n c)
    (B : D.Vertex) : IsOpen (D.ambientOpenSet B) :=
  D.coverData.openSet_isOpen B

theorem ambientOpenSet_envelope_avoids_deleted
    (D : ChainAvoidingCofaceCarrier n c) (B : D.Vertex) :
    x ∉ RootCovers.envelope r (16 * D.coverData.depth) B.val :=
  D.coverData.envelope_avoids_deleted B

end ChainAvoidingCofaceCarrier

namespace NullH1CompactAvoidingFill
variable {r : Fin 12} {x : rootContact r}
variable {z : integralSingularCycles 0 (Puncture r x)}

theorem exists_actual_small_fill
    (D : NullH1CompactAvoidingFill z) :
    ∃ N : ℕ, ∀ k ≥ N,
      integralSingularSubdivisionIterate 2 k D.fill ∈
        integralSingularSmallChains 2 D.carrierData.ambientOpenSet ∧
      (integralSingularChains (Puncture r x)).d 2 1
          (integralSingularSubdivisionIterate 2 k D.fill) =
        integralSingularSubdivisionIterate 1 k z.val := by
  obtain ⟨N,hN⟩ := D.carrierData.exists_ambient_subdivision_small
  exact ⟨N,fun k hk => ⟨hN k hk,D.subdivided_fill_boundary k⟩⟩

theorem selected_open_sets_have_avoiding_complete_envelopes
    (D : NullH1CompactAvoidingFill z)
    (B : D.carrierData.Vertex) :
    D.carrierData.ambientOpenSet B ⊆
      punctureEnvelope r x (16 * D.carrierData.coverData.depth) B.val ∧
    x ∉ RootCovers.envelope r (16 * D.carrierData.coverData.depth) B.val :=
  ⟨D.carrierData.coverData.openSet_subset_envelope B,
    D.carrierData.ambientOpenSet_envelope_avoids_deleted B⟩

end NullH1CompactAvoidingFill
end RauzyN4.PunctureGeometry
