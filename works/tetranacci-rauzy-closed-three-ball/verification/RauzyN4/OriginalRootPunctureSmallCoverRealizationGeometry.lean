import RauzyN4.OriginalRootPunctureWholeKernelStage
import DifferentialGeometry.External.CanonicalTopology.Topology.Homology.PathCones

/-! Actual point-to-anchor connectors, with no dependence on the witness
cover member, and fillings of cycles carried by a complete avoiding envelope.
The original puncture, singular chains, and finite hit relation are unchanged. -/
noncomputable section
open Set CategoryTheory AlgebraicTopology ContinuousMap Module
open DifferentialGeometry.Topology
namespace RauzyN4.PunctureGeometry
open RauzyN4.Coloured.Common.OriginalLC1
namespace SmallCoverRealization
set_option autoImplicit false
set_option maxHeartbeats 10000000

universe u
variable {X : Type u} [TopologicalSpace X]

theorem pathChain_carried {a b : X} (p : Path a b) (A : Set X)
    (hp : ∀ t, p t ∈ A) : integralPathChain p ∈ integralSingularChainsIn 1 A := by
  apply Submodule.subset_span
  refine ⟨integralPathSimplex p, ?_, rfl⟩
  rintro y ⟨t, rfl⟩
  exact hp (stdSimplexHomeomorphUnitInterval t)

theorem carried_cycle_bounds (A : Set X) [SimplyConnectedSpace A]
    (c : (integralSingularChains X).X 1)
    (hc : c ∈ integralSingularChainsIn 1 A)
    (hz : (integralSingularChains X).d 1 0 c = 0) :
    ∃ b : (integralSingularChains X).X 2,
      (integralSingularChains X).d 2 1 b = c := by
  rw [integralSingularChainsIn_eq_range] at hc
  obtain ⟨cA, hcA⟩ := hc
  let f := singularSubspaceInclusion A
  have hzA : (integralSingularChains A).d 1 0 cA = 0 := by
    apply integralSingularChainInclusion_injective 0 A
    rw [map_zero, integralSingularChainMap_boundary, hcA, hz]
  let a : A := Classical.choice (inferInstance : Nonempty A)
  refine ⟨(integralSingularChainMap f).f 2 (integralSingularConeOne a cA), ?_⟩
  rw [← integralSingularChainMap_boundary, integralSingularConeOne_bounds a cA hzA]
  exact hcA

variable {r : Fin 12} {x : rootContact r}

def avoidingEnvelopeHomeomorph (n : ℕ) (B : RootCovers.Label r n)
    (havoid : x ∉ RootCovers.envelope r n B) :
    punctureEnvelope r x n B ≃ₜ RootCovers.envelope r n B := by
  let f : punctureEnvelope r x n B → RootCovers.envelope r n B :=
    fun y => ⟨y.val.val, y.property⟩
  let g : RootCovers.envelope r n B → punctureEnvelope r x n B :=
    fun y => ⟨⟨y.val, ne_of_mem_of_not_mem y.property havoid⟩, y.property⟩
  refine {
    toFun := f
    invFun := g
    left_inv := ?_
    right_inv := ?_
    continuous_toFun := ?_
    continuous_invFun := ?_ }
  · intro y; rfl
  · intro y; rfl
  · exact (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
  · exact (continuous_subtype_val.subtype_mk _).subtype_mk _

theorem avoidingEnvelope_simplyConnected (n : ℕ) (B : RootCovers.Label r n)
    (havoid : x ∉ RootCovers.envelope r n B) :
    SimplyConnectedSpace (punctureEnvelope r x n B) := by
  letI : SimplyConnectedSpace (RootCovers.envelope r n B) :=
    RootNeighborhoods.envelope_simplyConnected r n B
  exact (avoidingEnvelopeHomeomorph n B havoid).toHomotopyEquiv.simplyConnectedSpace

variable {K : Set (Puncture r x)} (D : CompactAvoidingCofaceCover K)

def Covered (y : Puncture r x) : Prop := ∃ B : D.Vertex, y ∈ D.openSet B

def canonicalVertex (y : Puncture r x) (hy : Covered D y) : HitVertex r x D.HitDepth :=
  D.pointVertex y (Classical.choose hy) (Classical.choose_spec hy)

theorem canonicalVertex_eq (y : Puncture r x) (hy : Covered D y)
    (B : D.Vertex) (hB : y ∈ D.openSet B) :
    canonicalVertex D y hy = D.pointVertex y B hB :=
  D.pointVertex_eq_of_same_point y _ _ _ _

def pointEnvelope (y : Puncture r x) : Set (Puncture r x) :=
  punctureEnvelope r x D.HitDepth (exactHitLabel r D.HitDepth y.val)

theorem pointEnvelope_subset (y : Puncture r x)
    (B : D.Vertex) (hB : y ∈ D.openSet B) :
    pointEnvelope D y ⊆ D.envelope B := by
  intro z hz
  exact envelope_mono (exactAvoidingLabel_val_subset (D.selectedUpper B) y hB) hz

theorem pointEnvelope_simplyConnected (y : Puncture r x) (hy : Covered D y) :
    SimplyConnectedSpace (pointEnvelope D y) := by
  obtain ⟨B, hB⟩ := hy
  apply avoidingEnvelope_simplyConnected
  intro hx
  exact D.envelope_avoids_deleted B
    (envelope_mono (exactAvoidingLabel_val_subset (D.selectedUpper B) y hB) hx)

theorem point_mem_pointEnvelope (y : Puncture r x) : y ∈ pointEnvelope D y :=
  RootCovers.open_in_envelope r D.HitDepth _ (exactHitLabel_open r D.HitDepth y.val)

theorem anchor_mem_pointEnvelope (y : Puncture r x) (hy : Covered D y) :
    hitVertexAnchor (canonicalVertex D y hy) ∈ pointEnvelope D y :=
  hitVertexAnchor_envelope (canonicalVertex D y hy)

def connectorJoined (y : Puncture r x) (hy : Covered D y) :
    JoinedIn (pointEnvelope D y) y (hitVertexAnchor (canonicalVertex D y hy)) := by
  letI := pointEnvelope_simplyConnected D y hy
  have hp : IsPathConnected (pointEnvelope D y) :=
    isPathConnected_iff_pathConnectedSpace.mpr inferInstance
  exact hp.joinedIn y (point_mem_pointEnvelope D y) _ (anchor_mem_pointEnvelope D y hy)

def connector (y : Puncture r x) (hy : Covered D y) :
    Path y (hitVertexAnchor (canonicalVertex D y hy)) :=
  (connectorJoined D y hy).somePath

theorem connector_mem (y : Puncture r x) (hy : Covered D y) (t : unitInterval) :
    connector D y hy t ∈ pointEnvelope D y :=
  (connectorJoined D y hy).somePath_mem t

def connectorValue (y : Puncture r x) : (integralSingularChains (Puncture r x)).X 1 := by
  classical
  exact if hy : Covered D y then integralPathChain (connector D y hy) else 0

theorem connectorValue_eq (y : Puncture r x) (hy : Covered D y) :
    connectorValue D y = integralPathChain (connector D y hy) := by
  classical
  simp only [connectorValue, dif_pos hy]

theorem connectorValue_boundary (y : Puncture r x) (hy : Covered D y) :
    (integralSingularChains (Puncture r x)).d 1 0 (connectorValue D y) =
      integralVertexChain (hitVertexAnchor (canonicalVertex D y hy)) - integralVertexChain y := by
  rw [connectorValue_eq D y hy, integralPathChain_boundary]

theorem connectorValue_carried (y : Puncture r x)
    (B : D.Vertex) (hB : y ∈ D.openSet B) :
    connectorValue D y ∈ integralSingularChainsIn 1 (D.envelope B) := by
  rw [connectorValue_eq D y ⟨B,hB⟩]
  exact pathChain_carried _ _ (fun t => pointEnvelope_subset D y B hB (connector_mem D y _ t))

end SmallCoverRealization
end RauzyN4.PunctureGeometry
