import RauzyN4.PartialDoubleBoundaryDisk

/-!
The partial-double disk construction from actual carrier containment.
The common subdivision and the boundary subcomplex are constructed
internally.  Both original spaces and the prescribed boundary arc keep
their literal points and parameters.
-/
noncomputable section

open Set Topology Classical
open scoped ContinuousMap unitInterval
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear
open RauzyN4.TwoArcNullBoundaryDisk

namespace RauzyN4.ActualPartialDouble

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]

local instance fromCarriersDecidableEq : DecidableEq E := Classical.decEq _
local instance fromCarriersDoubleDecidableEq : DecidableEq (E × E × ℝ) := Classical.decEq _

/-- Carrier containment in the actual intrinsic boundary supplies an
actual compatible boundary subcomplex after an internal subdivision. -/
theorem exists_compatible_boundary_subsurface
    (K B : Geometry.SimplicialComplex ℝ E) [Finite K.faces] [Finite B.faces]
    (hK : IsCombinatorialManifoldWithBoundary 3 K)
    (hBK : B.space ⊆ (boundaryComplex 3 K).space) :
    ∃ (S A : Geometry.SimplicialComplex ℝ E), S.faces.Finite ∧ A.faces.Finite ∧
      IsSubdivision S K ∧ IsSubdivision A B ∧
      A.faces ⊆ (boundaryComplex 3 S).faces := by
  obtain ⟨S, hS, hSfin, hA⟩ := exists_isSubdivision_restrict_isSubdivision
    K B (hBK.trans (boundaryComplex_space_subset 3 K))
  let A := restrict S B.space
  letI : Finite S.faces := hSfin.to_subtype
  have hBd : (boundaryComplex 3 S).space = (boundaryComplex 3 K).space :=
    boundaryComplex_space_of_isSubdivision K S hK hS
  have hAS : A.faces ⊆ S.faces := restrict_faces_subset S B.space
  have hABd : A.space ⊆ (boundaryComplex 3 S).space := by
    rw [hA.space_eq, hBd]
    exact hBK
  refine ⟨S, A, hSfin, restrict_faces_finite S B.space, hS, hA, ?_⟩
  intro s hs
  have hc := centroid_mem_openSimplex_of_mem_faces S s (hAS hs)
  exact mem_faces_of_mem_openSimplex_of_mem_space
    (boundaryComplex_faces_subset 3 S) (hAS hs) hc
    (hABd (A.convexHull_subset_space hs (openSimplex_subset_convexHull s hc)))

/-- No compatible triangulation is an input.  The actual disk is built
in a geometric partial double of subdivisions with the SAME original
carriers; its two boundary arcs are exactly the specified original arc
under the two actual copy maps. -/
theorem exists_disk_in_actual_partial_double_of_carrier_subset
    (K B : Geometry.SimplicialComplex ℝ E) [Finite K.faces] [Finite B.faces]
    (hK : IsCombinatorialManifoldWithBoundary 3 K)
    (hB : IsCombinatorialManifoldWithBoundary 2 B)
    (hBK : B.space ⊆ (boundaryComplex 3 K).space)
    (hor : IsOrientable 3 K) (hconn : IsPreconnected B.space)
    (a b : B.space)
    (p : Path
      (ContinuousMap.inclusion (hBK.trans (boundaryComplex_space_subset 3 K)) a)
      (ContinuousMap.inclusion (hBK.trans (boundaryComplex_space_subset 3 K)) b))
    (q : Path a b)
    (hhom : p.Homotopic (q.map
      (ContinuousMap.inclusion (hBK.trans (boundaryComplex_space_subset 3 K))).continuous))
    (hp : IsPLHomeomorphOn (pathValue p) (Icc (0 : ℝ) 1) (pathArc p))
    (hboundary : pathArc p ⊆ (boundaryComplex 3 K).space)
    (hinter : pathArc p ∩ B.space = {(a : E), (b : E)})
    (ha : (a : E) ∈ (boundaryComplex 2 B).space)
    (hb : (b : E) ∈ (boundaryComplex 2 B).space) :
    ∃ (S A : Geometry.SimplicialComplex ℝ E) (D : Data S A)
      (Q : Set (E × E × ℝ)) (r : (Fin 3 → ℝ) → E × E × ℝ),
      S.faces.Finite ∧ A.faces.Finite ∧ IsSubdivision S K ∧ IsSubdivision A B ∧
      S.space = K.space ∧ A.space = B.space ∧
      IsPLHomeomorphOn r (stdSimplex ℝ (Fin 3)) Q ∧ Q ⊆ D.complex.space ∧
      Q ∩ (boundaryComplex 3 D.complex).space =
        D.first '' pathArc p ∪ D.second '' pathArc p ∧
      r '' stdSimplexBoundary 2 = D.first '' pathArc p ∪ D.second '' pathArc p := by
  obtain ⟨S, A, hSfin, hAfin, hS, hA, hABd⟩ :=
    exists_compatible_boundary_subsurface K B hK hBK
  letI : Finite S.faces := hSfin.to_subtype
  letI : Finite A.faces := hAfin.to_subtype
  have hSm := hK.of_isSubdivision hS
  have hAm := hB.of_isSubdivision hA
  have hSbd : (boundaryComplex 3 S).space = (boundaryComplex 3 K).space :=
    boundaryComplex_space_of_isSubdivision K S hK hS
  have hAbd : (boundaryComplex 2 A).space = (boundaryComplex 2 B).space :=
    boundaryComplex_space_of_isSubdivision B A hB hA
  let a' : A.space := ⟨a, hA.space_eq.symm.subset a.property⟩
  let b' : A.space := ⟨b, hA.space_eq.symm.subset b.property⟩
  let u : C(K.space, S.space) := ContinuousMap.inclusion hS.space_eq.symm.subset
  let v : C(B.space, A.space) := ContinuousMap.inclusion hA.space_eq.symm.subset
  let i : C(B.space, K.space) :=
    ContinuousMap.inclusion (hBK.trans (boundaryComplex_space_subset 3 K))
  let i' : C(A.space, S.space) := ContinuousMap.inclusion
    (space_mono_of_faces_subset (hABd.trans (boundaryComplex_faces_subset 3 S)))
  let p' : Path (i' a') (i' b') := p.map u.continuous
  let q' : Path a' b' := q.map v.continuous
  have hpaths : p'.Homotopic (q'.map i'.continuous) := by
    have h := hhom.map u
    have heq : (q.map i.continuous).map u.continuous = q'.map i'.continuous := by
      apply Path.ext
      funext t
      rfl
    rw [heq] at h
    exact h
  have hpvalue : pathValue p' = pathValue p := rfl
  have hparc : pathArc p' = pathArc p := rfl
  have hAmconn : IsPreconnected A.space := hA.space_eq.symm ▸ hconn
  have hSor : IsOrientable 3 S := hor.subdivision hK hS
  obtain ⟨D, Q, r, hr, hQD, hQB, hrB⟩ :=
    exists_disk_in_actual_partial_double S A hSm hAm hABd hSor hAmconn a' b' p' q'
      hpaths (by rw [hpvalue, hparc]; exact hp)
      (by rw [hparc, hSbd]; exact hboundary)
      (by
        change pathArc p' ∩ A.space = {(a : E), (b : E)}
        rw [hparc, hA.space_eq]
        exact hinter)
      (hAbd.symm.subset ha) (hAbd.symm.subset hb)
  refine ⟨S, A, D, Q, r, hSfin, hAfin, hS, hA, hS.space_eq, hA.space_eq,
    hr, hQD, ?_, ?_⟩
  · exact hQB
  · exact hrB

end RauzyN4.ActualPartialDouble
