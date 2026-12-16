import RauzyN4.OriginalLayerManifold
import RauzyN4.OriginalLayerMaps

/-! The accepted original sequence is now a coherent chain of compact
interlayers. All inclusion maps, intermediate contacts and compact captures
are in the same original selected closed branch. -/
noncomputable section
open Set Topology Classical
open scoped ContinuousMap
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear
namespace RauzyN4.OriginalLayerExhaustion
open SphericalCoreDomains OriginalPLSurfaceCore OriginalComplementComponents
open OriginalSurfaceCoreExhaustion OriginalIncompressibleEndSurfaces
open OriginalRegionLayerGeometry OriginalCompactLayer OriginalLayerMaps OriginalLayerManifold
set_option autoImplicit false
set_option Elab.async false
local instance : DecidableEq R3Coordinates := Classical.decEq _
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

local instance : LocallyPathConnectedSpace SphereThree :=
  ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 3)) SphereThree

variable (O:Set SphereThree) (hO:ControlledDomain O) (p:SphereThree) (hp:p∉O)

abbrev core (n:ℕ):=sequence O hO p hp n
abbrev layer (m n:ℕ) (i:Index O):=carrier (core O hO p hp m) (core O hO p hp n) i

theorem strict_nested {m n:ℕ} (hmn:m<n) :
    (core O hO p hp m).carrier⊆interior (core O hO p hp n).carrier :=
  (sequence_nested O hO p hp m).trans
    (interior_mono (sequence_mono O hO p hp (Nat.succ_le_of_lt hmn)))

theorem layer_mono_later (m:ℕ) {n k:ℕ} (hnk:n≤k) (i:Index O) :
    layer O hO p hp m n i⊆layer O hO p hp m k i := by
  intro x hx
  exact ⟨hx.1,fun hk=>hx.2 (OriginalEndResolution.region_antitone O
    (sequence_mono O hO p hp hnk) i hk)⟩

theorem layer_union (m n k:ℕ) (hmn:m<n) (hnk:n<k) (i:Index O) :
    layer O hO p hp m k i=layer O hO p hp m n i∪layer O hO p hp n k i :=
  three_core_layer_union _ _ _ (strict_nested O hO p hp hmn) (strict_nested O hO p hp hnk) i

theorem layer_overlap (m n k:ℕ) (hmn:m<n) (hnk:n<k) (i:Index O) :
    layer O hO p hp m n i∩layer O hO p hp n k i=surface (core O hO p hp n) i :=
  three_core_layer_intersection _ _ _ (strict_nested O hO p hp hmn) (strict_nested O hO p hp hnk) i

/-- Every compact subset of the ACTUAL selected branch lies in one of
these actual layers; no abstract limit or product parameter is assumed. -/
theorem compact_capture (m:ℕ) (i:Index O) (K:Set SphereThree)
    (hK:IsCompact K) (hKB:K⊆closedEndBranch (core O hO p hp m) i) :
    ∃n:ℕ,m<n ∧ K⊆layer O hO p hp m n i := by
  have hKO:K⊆O:=hKB.trans ((branchSubsetExterior _ i).trans sdiff_subset)
  obtain ⟨r,hr⟩:=sequence_compact_cofinal O hO p hp K hK hKO
  let n:=max r (m+1)
  have hrn:r≤n:=le_max_left _ _
  have hmn:m<n:=lt_of_lt_of_le (Nat.lt_succ_self m) (le_max_right _ _)
  refine ⟨n,hmn,?_⟩
  intro x hx
  have hb:x∈closure (regionOf (core O hO p hp m) i):=by
    have h:=hKB hx
    rw [closedEndBranch_eq_original_relative_closure] at h
    exact h.1
  refine ⟨hb,?_⟩
  intro hreg
  exact connectedComponentIn_subset _ _ hreg
    (interior_subset (interior_mono (sequence_mono O hO p hp hrn) (hr hx)))

theorem union_all_layers (m:ℕ) (i:Index O) :
    (⋃n:ℕ,⋃(_ : m<n),layer O hO p hp m n i)=closedEndBranch (core O hO p hp m) i := by
  apply Subset.antisymm
  · rintro x hx
    obtain ⟨n,hn,hx⟩:=mem_iUnion₂.mp hx
    exact carrier_in_earlier_branch _ _ i hx
  · intro x hx
    obtain ⟨n,hn,hcap⟩:=compact_capture O hO p hp m i {x} isCompact_singleton (singleton_subset_iff.mpr hx)
    exact mem_iUnion₂.mpr ⟨n,hn,hcap (mem_singleton x)⟩

def laterLayerInclusion (m:ℕ) {n k:ℕ} (hnk:n≤k) (i:Index O) :
    C(layer O hO p hp m n i,layer O hO p hp m k i):=
  ContinuousMap.inclusion (layer_mono_later O hO p hp m hnk i)

theorem original_layer_transition_triangle (m n k:ℕ) (hmn:m<n) (hnk:n≤k)
    (i:Index O) (x:surface (core O hO p hp m) i) :
    (FundamentalGroup.map (laterLayerInclusion O hO p hp m hnk i)
      (earlierInclusion _ _ (strict_nested O hO p hp hmn) i x)).comp
      (FundamentalGroup.map (earlierInclusion _ _ (strict_nested O hO p hp hmn) i) x)=
    FundamentalGroup.map (earlierInclusion _ _ (strict_nested O hO p hp (lt_of_lt_of_le hmn hnk)) i) x := by
  ext g
  induction g using Path.Homotopic.Quotient.ind with
  | mk q=>rfl

theorem all_original_compact_PL_layers (m n:ℕ) (hmn:m<n) (i:Index O) :
    ∃R:Geometry.SimplicialComplex ℝ R3Coordinates,R.faces.Finite ∧
      IsCombinatorialManifoldWithBoundary 3 R ∧ IsConnected R.space ∧
      coordinateChart p '' R.space=layer O hO p hp m n i ∧
      coordinateChart p '' (boundaryComplex 3 R).space=
        surface (core O hO p hp m) i∪surface (core O hO p hp n) i := by
  obtain ⟨R,hRf,hR,hRc,_,hspace,hbd⟩:=exists_original_PL_layer (core O hO p hp m)
    (core O hO p hp n) hp (strict_nested O hO p hp hmn) i
  exact ⟨R,hRf,hR,hRc,hspace,hbd⟩

end RauzyN4.OriginalLayerExhaustion
