import RauzyN4.OriginalSurfaceEssentiality
import DifferentialGeometry.Topology.PiecewiseLinear.BoundaryHomology
import DifferentialGeometry.Topology.PiecewiseLinear.EulerPolyhedra
import DifferentialGeometry.Topology.PiecewiseLinear.Orientation
import DifferentialGeometry.Topology.SimplicialComplex.BoundaryCounting
import DifferentialGeometry.Topology.Homology.FieldPathCones

/-!
A connected finite three-dimensional PL manifold in three-dimensional
Euclidean space, with trivial fundamental group at ONE actual basepoint,
has only PL-sphere boundary components.

The Euler identity is proved here from the actual face/link counts.  The
rank argument uses the independent boundary fundamental-cycle calculation,
and the vanishing argument uses actual singular-chain cones.  In particular,
this file does not import BoundaryEuler, HandleCount, or a three-ball
recognition theorem.  No sphere-filling hypothesis is required.
-/

noncomputable section
open Set Topology Classical
open DifferentialGeometry DifferentialGeometry.Topology
open DifferentialGeometry.Topology.PiecewiseLinear

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2600000

namespace RauzyN4.FinitePLTrivialGroupBoundary

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]

/-- The link of an interior face is a sphere; the link of a boundary
face is a ball.  This computes the Euler characteristic of the actual link. -/
theorem link_euler_characteristic
    (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces]
    {n k : ℕ} (hK : IsCombinatorialManifoldWithBoundary (n + 1) K)
    {s : Finset E} (hs : s ∈ K.faces) (hc : s.card = k + 1) (hk : k ≤ n) :
    eulerChar (SimplicialComplex.geometricLink K s) =
      if s ∈ (boundaryComplex (n + 1) K).faces then 1
        else 1 + (-1 : ℤ) ^ (n - k) := by
  by_cases hb : s ∈ (boundaryComplex (n + 1) K).faces
  · rw [if_pos hb]
    exact eulerChar_of_isPLBall _ ((hK.mem_boundaryComplex_faces_iff K).mp hb).2.2
  · rw [if_neg hb]
    rcases hK.isPLSphere_or_isPLBall_geometricLink K hs hc hk with hS | hB
    · exact eulerChar_of_isPLSphere _ hS
    · exfalso
      apply hb
      apply (hK.mem_boundaryComplex_faces_iff K).mpr
      refine ⟨hs, by omega, ?_⟩
      simpa only [hc, Nat.add_sub_add_right] using hB

/-- Double-counting the actual vertex, edge and triangle links gives
the boundary Euler identity for this finite three-manifold. -/
theorem boundary_euler_characteristic
    (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces]
    (hK : IsCombinatorialManifoldWithBoundary 3 K) :
    eulerChar (boundaryComplex 3 K) = 2 * eulerChar K := by
  apply SimplicialComplex.faceEulerChar_eq_two_mul_of_link_counts
    K.toPreAbstractSimplicialComplex (boundaryComplex 3 K).toPreAbstractSimplicialComplex
  · exact boundaryComplex_faces_subset 3 K
  · exact fun _ hs => hK.card_le K hs
  · exact fun _ hs => ((hK.mem_boundaryComplex_faces_iff K).mp hs).2.1
  · intro s hs
    obtain ⟨hsK, hc⟩ :=
      (SimplicialComplex.mem_facesOfCard K.toPreAbstractSimplicialComplex).mp hs
    change (faceCofaces K s 4).card = if s ∈ (boundaryComplex 3 K).faces then 1 else 2
    by_cases hb : s ∈ (boundaryComplex 3 K).faces
    · rw [if_pos hb]
      exact (hK.mem_boundaryComplex_iff_card_cofaces_eq_one K hsK hc).mp hb
    · rw [if_neg hb]
      exact (hK.card_faceCofaces_eq_one_or_two K hsK hc).resolve_left fun h =>
        hb ((hK.mem_boundaryComplex_iff_card_cofaces_eq_one K hsK hc).mpr h)
  · intro s hs
    obtain ⟨hsK, hc⟩ :=
      (SimplicialComplex.mem_facesOfCard K.toPreAbstractSimplicialComplex).mp hs
    have h := link_euler_characteristic K hK hsK hc (by decide)
    change SimplicialComplex.faceEulerChar
      (SimplicialComplex.link K.toPreAbstractSimplicialComplex s) = _ at h
    norm_num at h
    exact h
  · intro s hs
    obtain ⟨hsK, hc⟩ :=
      (SimplicialComplex.mem_facesOfCard K.toPreAbstractSimplicialComplex).mp hs
    have h := link_euler_characteristic K hK hsK hc (by decide)
    change SimplicialComplex.faceEulerChar
      (SimplicialComplex.link K.toPreAbstractSimplicialComplex s) = _ at h
    norm_num at h
    exact h

/-- A nonspherical component of the actual boundary forces positive
first Betti number.  The rank lower bound comes from the independent
fundamental cycles of all the other actual boundary components. -/
theorem bettiNumber_one_pos_of_boundary_not_sphere
    (k : Type) [Field k]
    (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces]
    (hK : IsCombinatorialManifoldWithBoundary 3 K)
    (hor : IsOrientable 3 K) (hconn : IsConnected K.space)
    (c : ConnectedComponents (boundaryComplex 3 K).space)
    (hnot : ¬ IsPLSphere 2
      (connectedComponentComplex (boundaryComplex 3 K) c).space) :
    0 < Homology.bettiNumber k (TopCat.of K.space) 1 := by
  obtain ⟨o⟩ := hor
  let B := boundaryComplex 3 K
  letI : Finite B.faces := (boundaryComplex_faces_finite 3 K).to_subtype
  letI : Finite (ConnectedComponents B.space) := finite_connectedComponents_space B
  have hB : IsCombinatorialManifold 2 B := isCombinatorialManifold_boundaryComplex K hK
  have hstrict := faceEulerChar_lt_two_mul_card_of_component_not_sphere B hB c hnot
  change eulerChar B < (2 : ℤ) * Nat.card (ConnectedComponents B.space) at hstrict
  have hrank := card_otherBoundaryComponent_le_bettiNumber_two (k := k) K hK hconn o c
  change Nat.card (OtherBoundaryComponent B c) ≤
    Homology.bettiNumber k (TopCat.of K.space) 2 at hrank
  let cover : Option (OtherBoundaryComponent B c) → ConnectedComponents B.space
    | none => c
    | some d => d.1
  have hcover : Function.Surjective cover := by
    intro d
    by_cases hdc : d = c
    · subst d
      exact ⟨none, rfl⟩
    · exact ⟨some ⟨d, hdc⟩, rfl⟩
  have hcardCover := Nat.card_le_card_of_surjective cover hcover
  rw [Finite.card_option] at hcardCover
  have hcomponents : Nat.card (ConnectedComponents B.space) ≤
      Homology.bettiNumber k (TopCat.of K.space) 2 + 1 := by
    omega
  have hcomponentsInt : (Nat.card (ConnectedComponents B.space) : ℤ) ≤
      (Homology.bettiNumber k (TopCat.of K.space) 2 : ℤ) + 1 := by
    exact_mod_cast hcomponents
  have hEuler :=
    eulerChar_eq_one_sub_bettiNumber_one_add_bettiNumber_two_of_coherentOrientation
      (k := k) K hK hconn o c
  have hboundary : eulerChar B = 2 * eulerChar K :=
    boundary_euler_characteristic K hK
  by_contra hpos
  have hb₁ : Homology.bettiNumber k (TopCat.of K.space) 1 = 0 :=
    Nat.eq_zero_of_not_pos hpos
  rw [hb₁, Nat.cast_zero, sub_zero] at hEuler
  omega

/-- A finite full-dimensional three-manifold in a three-dimensional
real vector space inherits an actual coherent orientation. -/
theorem orientable_of_finrank_three
    (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces]
    (hK : IsCombinatorialManifoldWithBoundary 3 K)
    (hdim : Module.finrank ℝ E = 3) : IsOrientable 3 K := by
  obtain ⟨T, -, hTcard, hKT⟩ := exists_affineIndependent_openSimplex_superset 3 hdim
    (isPolyhedron_space K).isCompact.isBounded
  exact isOrientable_of_space_subset_convexHull K hK T hTcard
    (hKT.trans (openSimplex_subset_convexHull T))

/-- Triviality at one actual basepoint suffices.  No all-basepoint
assumption, orientability assumption, or sphere-filling assumption is added. -/
theorem boundary_isPLSphere_of_one_trivial_group
    (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces]
    (hK : IsCombinatorialManifoldWithBoundary 3 K)
    (hdim : Module.finrank ℝ E = 3) (hconn : IsConnected K.space)
    (b : K.space) [Subsingleton (FundamentalGroup K.space b)]
    (c : ConnectedComponents (boundaryComplex 3 K).space) :
    IsPLSphere 2 (connectedComponentComplex (boundaryComplex 3 K) c).space := by
  letI : PathConnectedSpace K.space := isPathConnected_iff_pathConnectedSpace.mp
    (SimplicialComplex.isPathConnected_geometricSpace K hconn)
  letI : SimplyConnectedSpace K.space :=
    OriginalSurfaceEssentiality.simplyConnected_of_one_trivial_group b
  by_contra hnot
  have hpos := bettiNumber_one_pos_of_boundary_not_sphere ℚ K hK
    (orientable_of_finrank_three K hK hdim) hconn c hnot
  have hzero := Homology.bettiOne_eq_zero_of_simplyConnectedSpace (X := K.space)
  change Homology.bettiNumber ℚ (TopCat.of K.space) 1 = 0 at hzero
  omega

open SphericalCoreDomains

local instance trivialGroupBoundaryR3DecidableEq : DecidableEq R3Coordinates :=
  Classical.decEq _

/-- The literal coordinate-space specialization used for the SAME
actual non-root component of an interior compression. -/
theorem boundary_isPLSphere_of_subsingleton_fundamentalGroup
    (K : Geometry.SimplicialComplex ℝ R3Coordinates) [Finite K.faces]
    (hK : IsCombinatorialManifoldWithBoundary 3 K) (hconn : IsConnected K.space)
    (b : K.space) [Subsingleton (FundamentalGroup K.space b)]
    (c : ConnectedComponents (boundaryComplex 3 K).space) :
    IsPLSphere 2 (connectedComponentComplex (boundaryComplex 3 K) c).space := by
  exact boundary_isPLSphere_of_one_trivial_group K hK
    (by simp [R3Coordinates]) hconn b c

end RauzyN4.FinitePLTrivialGroupBoundary
