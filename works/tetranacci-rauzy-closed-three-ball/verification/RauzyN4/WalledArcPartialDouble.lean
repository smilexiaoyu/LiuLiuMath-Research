import RauzyN4.WalledArcBoundary
import RauzyN4.PartialDoubleFromCarriers
import RauzyN4.PartialDoubleSeamCircleDisk
import RauzyN4.LiteralSpacePi1Transport

/-!
The actual walled boundary arc produces a proper disk in an actual
partial double.  All subdivisions, the continuous early representative,
the orientation and the seam injection are constructed from the same
original data.  The prescribed arc parameter is retained verbatim.
-/

noncomputable section
open Set Topology Classical
open scoped ContinuousMap unitInterval
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear
open RauzyN4.WalledSurfaceCobordism RauzyN4.TwoArcNullBoundaryDisk

namespace RauzyN4.WalledArcPartialDouble

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000

local instance : DecidableEq E3 := Classical.decEq _

abbrev DoubleSpace := E3 × E3 × ℝ

local instance : DecidableEq DoubleSpace := Classical.decEq _

structure Data (D : WalledSurfaceCobordism.Data) {A : Set E3} {γ : ℝ → E3}
    (B : WalledArcBoundary.Data D A γ) where
  carrier : Geometry.SimplicialComplex ℝ E3
  early : Geometry.SimplicialComplex ℝ E3
  finite_carrier : carrier.faces.Finite
  finite_early : early.faces.Finite
  carrier_subdivision : IsSubdivision carrier D.carrier
  early_subdivision : IsSubdivision early D.early
  boundary_subcomplex : early.faces ⊆ (boundaryComplex 3 carrier).faces
  double : ActualPartialDouble.Data carrier early
  disk : Set DoubleSpace
  parameter : (Fin 3 → ℝ) → DoubleSpace
  embedding : IsPLHomeomorphOn parameter (stdSimplex ℝ (Fin 3)) disk
  subset : disk ⊆ double.complex.space
  proper : disk ∩ (boundaryComplex 3 double.complex).space =
    double.first '' (B.parameter '' Icc (0 : ℝ) 1) ∪
      double.second '' (B.parameter '' Icc (0 : ℝ) 1)
  rim : parameter '' stdSimplexBoundary 2 =
    double.first '' (B.parameter '' Icc (0 : ℝ) 1) ∪
      double.second '' (B.parameter '' Icc (0 : ℝ) 1)

theorem exists_actual_double_disk
    (D : WalledSurfaceCobordism.Data) {A : Set E3} {γ : ℝ → E3}
    (B : WalledArcBoundary.Data D A γ) : Nonempty (Data D B) := by
  letI : Finite D.carrier.faces := D.finite_carrier.to_subtype
  letI : Finite D.early.faces := D.finite_early.to_subtype
  obtain ⟨S, A', hSfin, hAfin, hS, hA, hABd⟩ :=
    ActualPartialDouble.exists_compatible_boundary_subsurface
      D.carrier D.early D.manifold D.early_boundary
  letI : Finite S.faces := hSfin.to_subtype
  letI : Finite A'.faces := hAfin.to_subtype
  have hSm := D.manifold.of_isSubdivision hS
  have hAm := D.early_manifold.of_isSubdivision hA
  have hSbd : (boundaryComplex 3 S).space = (boundaryComplex 3 D.carrier).space :=
    boundaryComplex_space_of_isSubdivision D.carrier S D.manifold hS
  have hAbd : (boundaryComplex 2 A').space = (boundaryComplex 2 D.early).space :=
    boundaryComplex_space_of_isSubdivision D.early A' D.early_manifold hA
  let a' : A'.space := ⟨B.a, hA.space_eq.symm.subset
    (boundaryComplex_space_subset 2 D.early B.a_boundary)⟩
  let b' : A'.space := ⟨B.b, hA.space_eq.symm.subset
    (boundaryComplex_space_subset 2 D.early B.b_boundary)⟩
  let u : C(D.carrier.space, S.space) := ContinuousMap.inclusion hS.space_eq.symm.subset
  let v : C(D.early.space, A'.space) := ContinuousMap.inclusion hA.space_eq.symm.subset
  let i : C(D.early.space, D.carrier.space) := ContinuousMap.inclusion D.early_subset
  let i' : C(A'.space, S.space) := ContinuousMap.inclusion
    (space_mono_of_faces_subset (hABd.trans (boundaryComplex_faces_subset 3 S)))
  let p' : Path (i' a') (i' b') := B.carrier_path.map u.continuous
  let q' : Path a' b' := B.early_path.map v.continuous
  have hpaths : p'.Homotopic (q'.map i'.continuous) := by
    have h := B.relative_homotopy.map u
    have heq : (B.early_path.map i.continuous).map u.continuous =
        q'.map i'.continuous := by
      apply Path.ext
      funext t
      rfl
    rw [heq] at h
    exact h
  have he : EqOn (pathValue p') B.parameter (Icc (0 : ℝ) 1) := by
    intro t ht
    change (B.carrier_path.extend t).val = B.parameter t
    exact (congrArg Subtype.val (B.carrier_path.extend_extends' ⟨t, ht⟩)).trans
      (B.path_parameter ⟨t, ht⟩)
  have harc : pathArc p' = B.parameter '' Icc (0 : ℝ) 1 := he.image_eq
  have hp : IsPLHomeomorphOn (pathValue p') (Icc (0 : ℝ) 1) (pathArc p') := by
    rw [harc]
    exact B.embedding.congr he
  obtain ⟨T, _, hTcard, hKT⟩ := exists_affineIndependent_openSimplex_superset 3
    (by simp [E3]) (isPolyhedron_space D.carrier).isCompact.isBounded
  have hor : IsOrientable 3 D.carrier :=
    isOrientable_of_space_subset_convexHull D.carrier D.manifold T hTcard
      (hKT.trans (openSimplex_subset_convexHull T))
  have hSor : IsOrientable 3 S := hor.subdivision D.manifold hS
  have hAconn : IsPreconnected A'.space := hA.space_eq.symm ▸ D.early_connected.isPreconnected
  obtain ⟨J, Q, r, hr, hQJ, hQB, hrB⟩ :=
    ActualPartialDouble.exists_disk_in_actual_partial_double S A' hSm hAm hABd
      hSor hAconn a' b' p' q' hpaths hp
      (by rw [harc, hSbd]; exact B.boundary)
      (by
        change pathArc p' ∩ A'.space = {B.a, B.b}
        rw [harc, hA.space_eq]
        exact B.early_trace)
      (hAbd.symm.subset B.a_boundary) (hAbd.symm.subset B.b_boundary)
  refine ⟨{
    carrier := S
    early := A'
    finite_carrier := hSfin
    finite_early := hAfin
    carrier_subdivision := hS
    early_subdivision := hA
    boundary_subcomplex := hABd
    double := J
    disk := Q
    parameter := r
    embedding := hr
    subset := hQJ
    proper := ?_
    rim := ?_ }⟩
  · simpa only [harc] using hQB
  · simpa only [harc] using hrB

namespace Data

variable {D : WalledSurfaceCobordism.Data} {A : Set E3} {γ : ℝ → E3}
  {B : WalledArcBoundary.Data D A γ} (R : Data D B)

theorem early_injective : ∀ x : R.early.space, Function.Injective
    (FundamentalGroup.map (ContinuousMap.inclusion R.double.seam_source_subset) x) :=
  LiteralSpacePi1Transport.inclusion_injective R.early_subdivision.space_eq
    R.carrier_subdivision.space_eq D.early_subset R.double.seam_source_subset
    (fun x => (D.early_bijective x).1)

theorem seam_injective (x : R.double.seam.space) :
    Function.Injective (FundamentalGroup.map R.double.seamInclusion x) := by
  letI : Finite R.early.faces := R.finite_early.to_subtype
  exact R.double.seam_fundamentalGroup_injective R.early_injective x

theorem seam_proper : R.double.seam.space ∩
    (boundaryComplex 3 R.double.complex).space = (boundaryComplex 2 R.double.seam).space := by
  letI : Finite D.carrier.faces := D.finite_carrier.to_subtype
  letI : Finite D.early.faces := D.finite_early.to_subtype
  letI : Finite R.carrier.faces := R.finite_carrier.to_subtype
  letI : Finite R.early.faces := R.finite_early.to_subtype
  exact R.double.seam_proper (D.manifold.of_isSubdivision R.carrier_subdivision)
    (D.early_manifold.of_isSubdivision R.early_subdivision) R.boundary_subcomplex

/-- Every actual circle in the disk and away from the seam boundary
gets its disk on that same seam, with no supplied null-homotopy. -/
theorem exists_disk_in_seam {J : Set DoubleSpace}
    (hJ : IsPLSphere 1 J) (hJQ : J ⊆ R.disk) (hJS : J ⊆ R.double.seam.space)
    (hJbd : Disjoint J (boundaryComplex 2 R.double.seam).space) :
    ∃ (Q : Set DoubleSpace) (r : (Fin 3 → ℝ) → DoubleSpace),
      IsPLHomeomorphOn r (stdSimplex ℝ (Fin 3)) Q ∧ Q ⊆ R.double.seam.space ∧
      r '' stdSimplexBoundary 2 = J ∧ Disjoint Q (boundaryComplex 2 R.double.seam).space := by
  letI : Finite D.early.faces := D.finite_early.to_subtype
  letI : Finite R.early.faces := R.finite_early.to_subtype
  have hor : IsOrientable 2 R.early :=
    D.early_orientable.subdivision D.early_manifold R.early_subdivision
  have hc : IsPreconnected R.early.space :=
    R.early_subdivision.space_eq.symm ▸ D.early_connected.isPreconnected
  exact R.double.exists_disk_in_seam_of_circle_in_disk
    (D.early_manifold.of_isSubdivision R.early_subdivision) hor hc R.early_injective
    ((isPLBall_stdSimplex 2).of_isPLHomeomorphOn R.embedding) R.subset hJ hJQ hJS hJbd

end Data
end RauzyN4.WalledArcPartialDouble
