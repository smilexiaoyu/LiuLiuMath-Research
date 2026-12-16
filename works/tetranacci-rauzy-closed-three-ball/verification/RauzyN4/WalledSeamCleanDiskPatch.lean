import RauzyN4.SeamCleanDiskPatch
import RauzyN4.WalledArcPartialDouble

/-!
An actual clean seam patch in the original partial double.  The disk
being simplified may be any current proper embedded disk, not only
the initial disk stored in the partial-double record.  Seam injection
and the current disk's simple connectivity produce the filling disk
internally before the finite innermost and small-neighborhood
constructions run.
-/

noncomputable section
open Set Topology Classical
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear

namespace RauzyN4.WalledSeamCleanDiskPatch

open WalledSurfaceCobordism WalledArcPartialDouble

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000

local instance : DecidableEq E3 := Classical.decEq _
local instance : DecidableEq DoubleSpace := Classical.decEq _

variable {D : WalledSurfaceCobordism.Data} {A : Set E3} {γ : ℝ → E3}
  {B : WalledArcBoundary.Data D A γ}

/-- No seam disk, planar neighborhood or null-homotopy is supplied.
The actual seam of the same partial double is used throughout. -/
theorem exists_actual_patch (R : WalledArcPartialDouble.Data D B)
    {Q H : Set DoubleSpace} {C : Set (Set DoubleSpace)}
    (hQ : IsPLBall 2 Q) (hQsub : Q ⊆ R.double.complex.space)
    (hC : C.Finite) (hCne : C.Nonempty)
    (hcircle : ∀ J ∈ C, IsPLSphere 1 J)
    (hdis : C.PairwiseDisjoint id)
    (hcircleBd : ∀ J ∈ C, Disjoint J (boundaryComplex 2 R.double.seam).space)
    (hH : IsPreconnected H) (hHclosed : IsClosed H)
    (hHC : ∀ J ∈ C, Disjoint H J)
    (hanchor : (H ∩ (boundaryComplex 2 R.double.seam).space).Nonempty)
    (hintersection : Q ∩ R.double.seam.space = H ∪ ⋃₀ C) :
    Nonempty (SeamCleanDiskPatch.Data R.double.seam Q C) := by
  letI : Finite D.early.faces := D.finite_early.to_subtype
  letI : Finite R.early.faces := R.finite_early.to_subtype
  letI : Finite R.double.seam.faces := R.double.seam_finite.to_subtype
  obtain ⟨J, hJC⟩ := hCne
  have hJQ : J ⊆ Q := fun x hx =>
    (hintersection.symm.subset (Or.inr (mem_sUnion.mpr ⟨J, hJC, hx⟩))).1
  have hJS : J ⊆ R.double.seam.space := fun x hx =>
    (hintersection.symm.subset (Or.inr (mem_sUnion.mpr ⟨J, hJC, hx⟩))).2
  have hor : IsOrientable 2 R.early :=
    D.early_orientable.subdivision D.early_manifold R.early_subdivision
  have hconn : IsPreconnected R.early.space :=
    R.early_subdivision.space_eq.symm ▸ D.early_connected.isPreconnected
  obtain ⟨F, f, hf, hFS, hfrim, hFBd⟩ :=
    R.double.exists_disk_in_seam_of_circle_in_disk
      (D.early_manifold.of_isSubdivision R.early_subdivision) hor hconn
      R.early_injective hQ hQsub (hcircle J hJC) hJQ hJS (hcircleBd J hJC)
  exact SeamCleanDiskPatch.exists_actual_patch R.double.seam R.double.seam_manifold
    hC hcircle hdis hH hHclosed hHC hanchor hintersection
      ⟨J, hJC, F, f, hf, hFS, hfrim, hFBd⟩

end RauzyN4.WalledSeamCleanDiskPatch
