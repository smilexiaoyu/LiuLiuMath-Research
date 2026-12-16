import RauzyN4.OriginalCleanCoreSaturation

/-! A cofinal strictly nested exhaustion by the actual clean filled cores.
Boundary components now correspond bijectively to original ends. The
original end regions, retained surfaces and compact interlayers are unchanged. -/
noncomputable section
open Set Topology Classical
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear
namespace RauzyN4.OriginalCleanEndExhaustion
open SphericalCoreDomains OriginalFiniteEnds OriginalPLSurfaceCore
open OriginalComplementComponents OriginalFiniteTails OriginalSurfaceCoreExhaustion
open OriginalCleanCoreGeometry OriginalCleanCorePL OriginalCleanCoreSaturation
open OriginalSelectedEndNesting OriginalIncompressibleEndSurfaces
set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
local instance : DecidableEq R3Coordinates := Classical.decEq _
local instance : LocallyPathConnectedSpace SphereThree :=
  ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 3)) SphereThree
variable {O:Set SphereThree} {hO:ControlledDomain O} {p:SphereThree}

def clean (C:EndSurfaceCore O hO p) (hp:p∉O) : EndSurfaceCore O hO p :=
  asEndCore (Classical.choice (exists_filled_PL C hp)) hp

theorem clean_carrier (C:EndSurfaceCore O hO p) (hp:p∉O) :
    (clean C hp).carrier=filled C := asEndCore_carrier _ hp

theorem clean_surface (C:EndSurfaceCore O hO p) (hp:p∉O) (i:Index O) :
    surface (clean C hp) i=surface C i := asEndCore_surface _ hp i

theorem clean_boundary_bijective (C:EndSurfaceCore O hO p) (hp:p∉O) :
    Function.Bijective (surfaceIndex (clean C hp)) := asEndCore_surfaceIndex_bijective _ hp

theorem clean_region (C:EndSurfaceCore O hO p) (hp:p∉O) (i:Index O) :
    OriginalFiniteTails.region O (clean C hp).carrier i=OriginalFiniteTails.region O C.carrier i := by
  rw [clean_carrier,retained_region_exact]

theorem clean_tail (C:EndSurfaceCore O hO p) (hp:p∉O) (i:Index O) :
    tail O (clean C hp).carrier i=tail O C.carrier i := by
  rw [clean_carrier,retained_tail_exact]

theorem clean_closed_branch (C:EndSurfaceCore O hO p) (hp:p∉O) (i:Index O) :
    closedEndBranch (clean C hp) i=closedEndBranch C i := by
  unfold closedEndBranch
  rw [clean_surface,clean_tail]

theorem clean_filling_fixed (C:EndSurfaceCore O hO p) (hp:p∉O) :
    filledCore O (clean C hp).carrier=(clean C hp).carrier := by
  rw [clean_carrier,filled_idempotent]

theorem strict_nesting_preserved (C D:EndSurfaceCore O hO p)
    (hCD:C.carrier⊆interior D.carrier) : filled C⊆interior (filled D) := by
  letI:=actualComplementFinite O hO
  have hmono:filled C⊆filled D:=OriginalEndResolution.filled_monotone O (hCD.trans interior_subset)
  intro x hx
  by_contra hn
  have hf:x∈frontier (filled D):=⟨subset_closure (hmono hx),hn⟩
  obtain ⟨i,hi⟩:=mem_iUnion.mp ((filled_frontier D).subset hf)
  have ht:=later_surface_in_same_original_tail C D hCD i hi
  exact hx (mem_iUnion.mpr ⟨i,ht.1⟩)

variable (O:Set SphereThree)(hO:ControlledDomain O)(p:SphereThree)(hp:p∉O)
def cleanSequence (n:ℕ) : EndSurfaceCore O hO p:=clean (sequence O hO p hp n) hp

theorem cleanSequence_carrier (n:ℕ) :
    (cleanSequence O hO p hp n).carrier=filledCore O (sequence O hO p hp n).carrier :=
  clean_carrier _ hp

theorem cleanSequence_nested (n:ℕ) :
    (cleanSequence O hO p hp n).carrier⊆interior (cleanSequence O hO p hp (n+1)).carrier := by
  rw [cleanSequence_carrier,cleanSequence_carrier]
  exact strict_nesting_preserved _ _ (sequence_nested O hO p hp n)

theorem cleanSequence_cofinal (K:Set SphereThree) (hK:IsCompact K) (hKO:K⊆O) :
    ∃n,K⊆interior (cleanSequence O hO p hp n).carrier := by
  obtain ⟨n,hn⟩:=sequence_compact_cofinal O hO p hp K hK hKO
  refine ⟨n,?_⟩
  rw [cleanSequence_carrier]
  exact hn.trans (interior_mono (core_in_filled _))

theorem cleanSequence_covers : ⋃n,(cleanSequence O hO p hp n).carrier=O := by
  apply Subset.antisymm (iUnion_subset (fun n=>(cleanSequence O hO p hp n).inside))
  intro x hx
  obtain ⟨n,hn⟩:=cleanSequence_cofinal O hO p hp {x} isCompact_singleton (singleton_subset_iff.mpr hx)
  exact mem_iUnion.mpr ⟨n,interior_subset (hn (mem_singleton x))⟩

theorem all_original_interlayers_unchanged (m n:ℕ) (i:Index O) :
    OriginalCompactLayer.carrier (cleanSequence O hO p hp m) (cleanSequence O hO p hp n) i=
      OriginalCompactLayer.carrier (sequence O hO p hp m) (sequence O hO p hp n) i := by
  change closure (OriginalFiniteTails.region O (clean (sequence O hO p hp m) hp).carrier i)∩
    (OriginalFiniteTails.region O (clean (sequence O hO p hp n) hp).carrier i)ᶜ=
    closure (OriginalFiniteTails.region O (sequence O hO p hp m).carrier i)∩
    (OriginalFiniteTails.region O (sequence O hO p hp n).carrier i)ᶜ
  rw [clean_region,clean_region]

end RauzyN4.OriginalCleanEndExhaustion
