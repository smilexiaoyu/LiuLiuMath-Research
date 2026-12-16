import RauzyN4.WalledSurfaceCobordism

/-!
The initial two closed faces of an actual compact Euclidean slab give
the literal initial object of the walled hierarchy.  Orientation and
the empty side wall are proved here; neither is a new input to the
original slab problem.
-/

noncomputable section
open Set Topology Classical
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear

namespace RauzyN4.ClosedWalledCobordism

open WalledSurfaceCobordism

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000

local instance : DecidableEq E3 := Classical.decEq _

private theorem boundaryComplex_eq_canonical
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (d : DecidableEq E) (n : ℕ) (K : Geometry.SimplicialComplex ℝ E) :
    @boundaryComplex E _ _ d n K = @boundaryComplex E _ _ (Classical.decEq E) n K :=
  congrArg (fun d' : DecidableEq E => @boundaryComplex E _ _ d' n K)
    (Subsingleton.elim d (Classical.decEq E))

theorem boundary_empty_of_closed
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {n : ℕ}
    (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces]
    (hK : IsCombinatorialManifold n K) : (boundaryComplex n K).space = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  intro x hx
  obtain ⟨s, hs, _⟩ := (boundaryComplex n K).mem_space_iff.mp hx
  cases n with
  | zero =>
    obtain ⟨_, t, ht, _, hcard, _⟩ := hs
    have := Finset.card_pos.mpr (K.nonempty_of_mem_faces ht)
    omega
  | succ n =>
    have hfaces : (boundaryComplex (n + 1) K).faces = ∅ := by
      simpa only [boundaryComplex_eq_canonical] using hK.boundaryComplex_faces_eq_empty K
    rw [hfaces] at hs
    exact hs

private theorem empty_wall : IsPLHomeomorphOn (fun _ : E3 × ℝ => (0 : E3)) ∅ ∅ := by
  have hpw := isPiecewiseAffineOn_of_affine (0 : E3 × ℝ →ᵃ[ℝ] E3) isOpen_univ
  apply isPLHomeomorphOn_of_isPiecewiseAffineOn_of_bijOn IsPolyhedron.empty
    (hpw.mono_of_isPolyhedron IsPolyhedron.empty (empty_subset _))
  constructor
  · intro x hx
    exact hx.elim
  · constructor
    · intro x hx
      exact hx.elim
    · intro x hx
      exact hx.elim

/-- Both face orientations are restrictions of the actual oriented
boundary of the same three-dimensional carrier. -/
theorem face_orientable
    (K A : Geometry.SimplicialComplex ℝ E3) [Finite K.faces] [Finite A.faces]
    (hK : IsCombinatorialManifoldWithBoundary 3 K)
    (hA : IsCombinatorialManifoldWithBoundary 2 A)
    (hAB : A.space ⊆ (boundaryComplex 3 K).space) : IsOrientable 2 A := by
  obtain ⟨T, _, hTcard, hKT⟩ := exists_affineIndependent_openSimplex_superset 3
    (by simp [E3]) (isPolyhedron_space K).isCompact.isBounded
  have hor : IsOrientable 3 K := isOrientable_of_space_subset_convexHull K hK T hTcard
    (hKT.trans (openSimplex_subset_convexHull T))
  letI : Finite (boundaryComplex 3 K).faces := (boundaryComplex_faces_finite 3 K).to_subtype
  have hB := isCombinatorialManifold_boundaryComplex K hK
  exact (IsOrientable.boundary K hK hor).of_space_subset
    (boundaryComplex 3 K) A hAB hB.isCombinatorialManifoldWithBoundary hA

/-- The initial hierarchy record uses exactly K, A and B.  Its wall
domain is empty because the two original faces are closed surfaces. -/
def of_closed_faces
    (K A B : Geometry.SimplicialComplex ℝ E3)
    [Finite K.faces] [Finite A.faces] [Finite B.faces]
    (hK : IsCombinatorialManifoldWithBoundary 3 K)
    (hA : IsCombinatorialManifold 2 A) (hB : IsCombinatorialManifold 2 B)
    (hKc : IsConnected K.space) (hAc : IsConnected A.space) (hBc : IsConnected B.space)
    (hdis : Disjoint A.space B.space)
    (hcover : A.space ∪ B.space = (boundaryComplex 3 K).space)
    (hAK : A.space ⊆ K.space) (hBK : B.space ⊆ K.space)
    (hAi : ∀ x : A.space,
      Function.Bijective (FundamentalGroup.map (ContinuousMap.inclusion hAK) x))
    (hBi : ∀ x : B.space,
      Function.Injective (FundamentalGroup.map (ContinuousMap.inclusion hBK) x))
    (hfill : ∀ S : Set E3, IsPLSphere 2 S → S ⊆ interior K.space →
      ∃ Q : Set E3, IsPLBall 3 Q ∧ frontier Q = S ∧ Q ⊆ interior K.space)
    (hns : ¬ IsPLSphere 2 B.space) : WalledSurfaceCobordism.Data := by
  have hAbd := boundary_empty_of_closed A hA
  have hBbd := boundary_empty_of_closed B hB
  exact {
    carrier := K
    early := A
    late := B
    finite_carrier := Set.toFinite K.faces
    finite_early := Set.toFinite A.faces
    finite_late := Set.toFinite B.faces
    manifold := hK
    connected := hKc
    early_manifold := hA.isCombinatorialManifoldWithBoundary
    late_manifold := hB.isCombinatorialManifoldWithBoundary
    early_orientable := face_orientable K A hK hA.isCombinatorialManifoldWithBoundary
      (subset_union_left.trans hcover.subset)
    late_orientable := face_orientable K B hK hB.isCombinatorialManifoldWithBoundary
      (subset_union_right.trans hcover.subset)
    early_connected := hAc
    late_connected := hBc
    early_subset := hAK
    late_subset := hBK
    disjoint_faces := hdis
    walls := ∅
    wall := fun _ => 0
    wall_product := by simpa only [hAbd, empty_prod] using empty_wall
    wall_zero := by intro x hx; rw [hAbd] at hx; exact hx.elim
    wall_one := by rw [hAbd, hBbd, empty_prod, image_empty]
    wall_early := by rw [hAbd, empty_inter]
    wall_late := by rw [hBbd, empty_inter]
    boundary_cover := by rwa [union_empty]
    early_bijective := hAi
    late_injective := hBi
    fillings := hfill
    late_admissible := Or.inr (fun hχ =>
      hns (hB.isPLSphere_two_of_faceEulerChar_eq_two B hBc hχ)) }

end RauzyN4.ClosedWalledCobordism
