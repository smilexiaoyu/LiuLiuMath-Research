import RauzyN4.PinnedLoopCompatible

/-!
The terminal ball case is proved for the literal finite carrier in
Euclidean three-space.  Contractibility gives zero second homology and
Euler characteristic one.  The actual boundary is therefore one PL
sphere, and the paid PL sphere separation theorem identifies the same
compact carrier as its ball.  No ball-recognition hypothesis is used.
-/

noncomputable section
open Set Topology Classical
open CategoryTheory CategoryTheory.Limits AlgebraicTopology
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear

namespace RauzyN4.ActualContractibleBall

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2600000

private abbrev E3 := EuclideanSpace ℝ (Fin 3)
local instance : DecidableEq E3 := Classical.decEq _

private theorem boundaryComplex_eq_canonical
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (d : DecidableEq E) (n : ℕ) (K : Geometry.SimplicialComplex ℝ E) :
    @boundaryComplex E _ _ d n K = @boundaryComplex E _ _ (Classical.decEq E) n K :=
  congrArg (fun d' : DecidableEq E => @boundaryComplex E _ _ d' n K)
    (Subsingleton.elim d (Classical.decEq E))

/-- Positive-dimensional homology vanishes for the supplied actual
contractible space; the comparison is made with an actual point. -/
theorem bettiNumber_pos_of_contractible
    (X : Type) [TopologicalSpace X] [ContractibleSpace X]
    (k : Type) [Field k] (n : ℕ) (hn : n ≠ 0) :
    DifferentialGeometry.Homology.bettiNumber k (TopCat.of X) n = 0 := by
  obtain ⟨e⟩ := ContractibleSpace.hequiv X PUnit
  have hz := isZero_singularHomologyFunctor_of_totallyDisconnectedSpace
    (ModuleCat k) n (ModuleCat.of k k) (TopCat.of PUnit) hn
  letI := ModuleCat.subsingleton_of_isZero hz
  have hp : DifferentialGeometry.Homology.bettiNumber k (TopCat.of PUnit) n = 0 := by
    simp only [DifferentialGeometry.Homology.bettiNumber, Module.finrank_zero_of_subsingleton]
  exact (DifferentialGeometry.Homology.bettiNumber_eq_of_homotopyEquiv k
    (X := TopCat.of X) (Y := TopCat.of PUnit) e n).trans hp

private theorem boundary_connected
    (K : Geometry.SimplicialComplex ℝ E3) [Finite K.faces]
    (hK : IsCombinatorialManifoldWithBoundary 3 K)
    (hc : IsConnected K.space) (ho : IsOrientable 3 K)
    (hne : (boundaryComplex 3 K).space.Nonempty)
    (hzero : DifferentialGeometry.Homology.bettiNumber ℚ (TopCat.of K.space) 2 = 0) :
    IsConnected (boundaryComplex 3 K).space := by
  let B := boundaryComplex 3 K
  letI : Finite B.faces := (boundaryComplex_faces_finite 3 K).to_subtype
  letI : Finite (ConnectedComponents B.space) := finite_connectedComponents_space B
  letI : Fintype (ConnectedComponents B.space) := Fintype.ofFinite _
  obtain ⟨x, hx⟩ := hne
  let c₀ : ConnectedComponents B.space := ConnectedComponents.mk ⟨x, hx⟩
  obtain ⟨o⟩ := ho
  have hbound := card_otherBoundaryComponent_le_bettiNumber_two
    (k := ℚ) K hK hc o c₀
  rw [hzero] at hbound
  letI : Fintype (OtherBoundaryComponent B c₀) := Fintype.ofFinite _
  have hcard : Nat.card (OtherBoundaryComponent B c₀) = 0 :=
    Nat.eq_zero_of_le_zero hbound
  have hempty : IsEmpty (OtherBoundaryComponent B c₀) :=
    (Nat.card_eq_zero.mp hcard).resolve_right (not_infinite_iff_finite.mpr inferInstance)
  have hall : ∀ c : ConnectedComponents B.space, c = c₀ := by
    intro c
    by_contra hc
    exact hempty.false ⟨c, hc⟩
  have heq : (connectedComponentComplex B c₀).space = B.space := by
    rw [connectedComponentComplex_space]
    apply Subset.antisymm
    · rintro y ⟨z, _, rfl⟩
      exact z.property
    · intro y hy
      exact ⟨⟨y, hy⟩, hall (ConnectedComponents.mk ⟨y, hy⟩), rfl⟩
  change IsConnected B.space
  rw [← heq]
  exact isConnected_connectedComponentComplex_space B c₀

/-- A finite contractible PL three-manifold embedded in the actual
Euclidean coordinate space is an actual PL ball.  Boundary nonemptiness,
connectedness, orientability, and the sphere parameterization are all
produced in the proof. -/
theorem isPLBall_of_contractible
    (K : Geometry.SimplicialComplex ℝ E3) [Finite K.faces]
    (hK : IsCombinatorialManifoldWithBoundary 3 K)
    [ContractibleSpace K.space] : IsPLBall 3 K.space := by
  have hcompact : IsCompact K.space := (isPolyhedron_space K).isCompact
  have hconn : IsConnected K.space := isConnected_iff_connectedSpace.mpr inferInstance
  have hfront : frontier K.space = (boundaryComplex 3 K).space := by
    simpa only [boundaryComplex_eq_canonical] using
      (frontier_space_eq_boundaryComplex_space_of_finrank (by simp [E3]) K hK)
  have hBne : (boundaryComplex 3 K).space.Nonempty := by
    rw [← hfront]
    by_contra hn
    have hempty : frontier K.space = ∅ := Set.not_nonempty_iff_eq_empty.mp hn
    have hfull : K.space = univ :=
      (isClopen_iff_frontier_eq_empty.mpr hempty).eq_univ hconn.nonempty
    exact noncompact_univ E3 (by simpa only [hfull] using hcompact)
  obtain ⟨T, _, hTcard, hKT⟩ := exists_affineIndependent_openSimplex_superset 3
    (by simp [E3]) hcompact.isBounded
  have hor : IsOrientable 3 K := isOrientable_of_space_subset_convexHull K hK T hTcard
    (hKT.trans (openSimplex_subset_convexHull T))
  have hBconn : IsConnected (boundaryComplex 3 K).space :=
    boundary_connected K hK hconn hor hBne
      (bettiNumber_pos_of_contractible K.space ℚ 2 (by decide))
  letI : Finite (boundaryComplex 3 K).faces := (boundaryComplex_faces_finite 3 K).to_subtype
  have hχ : eulerChar K = 1 := by
    rw [eulerChar_eq_singular K ℚ]
    exact DifferentialGeometry.Homology.eulerChar_of_contractible ℚ
  have hBχ : eulerChar (boundaryComplex 3 K) = 2 := by
    rw [eulerChar_boundaryComplex_eq_two_mul K hK, hχ]
    norm_num
  have hBsphere : IsPLSphere 2 (boundaryComplex 3 K).space :=
    (isCombinatorialManifold_boundaryComplex K hK).isPLSphere_two_of_faceEulerChar_eq_two
      (boundaryComplex 3 K) hBconn hBχ
  have hint : (interior K.space).Nonempty := by
    by_contra hn
    have hempty : interior K.space = ∅ := Set.not_nonempty_iff_eq_empty.mp hn
    obtain ⟨x, hx⟩ := hconn.nonempty
    have hxcl := hK.subset_closure_interior_space (by simp [E3]) hx
    simpa only [hempty, closure_empty, mem_empty_iff_false] using hxcl
  exact (hBsphere.isPLBall_of_isOpen_sdiff hcompact (boundaryComplex_space_subset 3 K)
    (by rw [← hfront, self_sdiff_frontier]; exact isOpen_interior)
    (by rwa [← hfront, self_sdiff_frontier])).1

end RauzyN4.ActualContractibleBall
