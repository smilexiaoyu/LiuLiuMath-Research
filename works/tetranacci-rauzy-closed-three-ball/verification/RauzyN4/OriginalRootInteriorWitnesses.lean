import RauzyN4.OriginalRootRelativeFundamentalClass
import RauzyN4.ExclusiveDensity

noncomputable section
open Set
namespace RauzyN4

theorem rootExclusive_subset_intrinsicInterior (r : Fin 12) :
    rootExclusive r ⊆ Subtype.val '' rootIntrinsicInterior r := by
  intro x hx
  refine ⟨⟨x,hx.1⟩,?_,rfl⟩
  apply (root_intrinsic_interior_iff_no_third_tile r ⟨x,hx.1⟩).2
  intro q hq hq0 hqr
  exact root_noThird_avoids_lattice hx hq hq0 hqr

theorem rootExclusivePoint_intrinsicInterior (r : Fin 12) :
    (⟨rootExclusivePoint r, rootExclusivePoint_mem r⟩ : rootContact r) ∈ rootIntrinsicInterior r := by
  apply (root_intrinsic_interior_iff_no_third_tile r _).2
  intro q hq hq0 hqr
  exact rootExclusivePoint_no_other r hq hq0 hqr

theorem intrinsicInterior_ambient_dense (r : Fin 12) :
    closure (Subtype.val '' rootIntrinsicInterior r) = rootContact r := by
  apply Set.Subset.antisymm
  · exact (rootContact_isCompact r).isClosed.closure_subset_iff.mpr (by
      rintro x ⟨y,_,rfl⟩
      exact y.property)
  · have h := closure_mono (rootExclusive_subset_intrinsicInterior r)
    rw [rootExclusive_dense] at h
    exact h

def rootExclusiveInteriorPoint (r : Fin 12) : rootContact r :=
  ⟨rootExclusivePoint r, rootExclusivePoint_mem r⟩

theorem rootExclusiveInteriorPoint_mem (r : Fin 12) :
    rootExclusiveInteriorPoint r ∈ rootIntrinsicInterior r :=
  rootExclusivePoint_intrinsicInterior r

def rootExclusiveInteriorLocalClass (r : Fin 12) :
    DifferentialGeometry.Topology.integralLocalHomology 2 (rootExclusiveInteriorPoint r) :=
  rootInteriorLocalFundamentalClass r (rootExclusiveInteriorPoint r)
    (rootExclusiveInteriorPoint_mem r)

end RauzyN4
