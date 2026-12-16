import RauzyN4.SurfaceBoundaryChainSupport

/-!
The actual second homology of a connected finite surface with nonempty
boundary vanishes.  A boundary edge starts the already proved dual-graph
propagation, so every normalized two-cycle itself is zero.  The actual
geometric homology comparison then gives the Euler formula.  In the
single-boundary case, the paid marked disk recognition turns failure to
be a disk into positive rational first homology.
-/

noncomputable section
open Set Topology Classical CategoryTheory CategoryTheory.Limits AlgebraicTopology
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear
open DifferentialGeometry.Topology.SimplicialComplex

namespace RauzyN4.SurfaceBoundaryEuler

open OrderedChainInclusion SurfaceBoundaryChainSupport

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000

variable {E k : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [Field k]

private theorem boundaryComplex_eq_canonical
    (d : DecidableEq E) (n : ℕ) (K : Geometry.SimplicialComplex ℝ E) :
    @boundaryComplex E _ _ d n K = @boundaryComplex E _ _ (Classical.decEq E) n K := by
  exact congrArg (fun d' : DecidableEq E => @boundaryComplex E _ _ d' n K)
    (Subsingleton.elim d (Classical.decEq E))

theorem normalized_cycle_two_eq_zero_of_boundary_edge
    [LinearOrder E] (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces]
    (hK : IsCombinatorialManifoldWithBoundary 2 K)
    (hconn : _root_.IsPreconnected K.space)
    (e : Edge K) (heb : e.1 ∈ (boundaryComplex 2 K).faces)
    (z : ((orderedSimplicialSet K.toPreAbstractSimplicialComplex).normalizedChainComplex
      (ModuleCat.of k k)).X 2)
    (hz : (((orderedSimplicialSet K.toPreAbstractSimplicialComplex).normalizedChainComplex
      (ModuleCat.of k k)).d 2 1) z = 0) : z = 0 := by
  let C := (orderedSimplicialSet K.toPreAbstractSimplicialComplex).normalizedChainComplex
    (ModuleCat.of k k)
  let e₁ := orderedNormalizedChainEquiv (k := k) K.toPreAbstractSimplicialComplex 1
  let e₂ := orderedNormalizedChainEquiv (k := k) K.toPreAbstractSimplicialComplex 2
  have hc : orderedNormalizedBoundary (k := k) K.toPreAbstractSimplicialComplex 1
      (e₂ z) = 0 := by
    change e₁ ((C.d 2 1) (e₂.symm (e₂ z))) = 0
    rw [e₂.symm_apply_apply, hz, map_zero]
  have hzero : e₂ z = 0 :=
    topChain_eq_zero_of_missing_boundary_edge K hK hconn (e₂ z)
      (fun f _ => congrFun hc f) e heb (congrFun hc e)
  apply e₂.injective
  rw [map_zero]
  exact hzero

/-- The normalized homology vanishes because its actual cycles vanish;
the comparison is the geometric realization of the original complex. -/
theorem homology_two_subsingleton_of_nonempty_boundary
    (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces]
    (hK : IsCombinatorialManifoldWithBoundary 2 K)
    (hconn : _root_.IsPreconnected K.space)
    (hbd : (boundaryComplex 2 K).space.Nonempty) :
    Subsingleton ((((singularHomologyFunctor (ModuleCat k) 2).obj
      (ModuleCat.of k k)).obj (TopCat.of K.space))) := by
  letI : LinearOrder E := linearOrderOfSTO WellOrderingRel
  have hbd' : (boundaryComplex 2 K).space.Nonempty := by
    simpa only [boundaryComplex_eq_canonical] using hbd
  let B := boundaryComplex 2 K
  letI : Finite B.faces := (boundaryComplex_faces_finite 2 K).to_subtype
  have hB : IsCombinatorialManifold 1 B := by
    dsimp only [B]
    simpa only [boundaryComplex_eq_canonical] using
      (isCombinatorialManifold_boundaryComplex K hK)
  obtain ⟨x, hx⟩ := hbd'
  obtain ⟨s, hs, _⟩ := B.mem_space_iff.mp hx
  obtain ⟨e, he, _, hecard⟩ :=
    hB.isCombinatorialManifoldWithBoundary.exists_face_superset_card_eq hs
  let eK : Edge K := ⟨e, boundaryComplex_faces_subset 2 K he, hecard⟩
  let C := (orderedSimplicialSet K.toPreAbstractSimplicialComplex).normalizedChainComplex
    (ModuleCat.of k k)
  let S := C.sc' 3 2 1
  letI : Subsingleton S.homology := by
    refine ⟨?_⟩
    intro a b
    obtain ⟨u, rfl⟩ := moduleHomologyClass_surjective S a
    obtain ⟨v, rfl⟩ := moduleHomologyClass_surjective S b
    have hu : u.val = 0 := normalized_cycle_two_eq_zero_of_boundary_edge
      K hK hconn eK he u.val u.property
    have hv : v.val = 0 := normalized_cycle_two_eq_zero_of_boundary_edge
      K hK hconn eK he v.val v.property
    exact congrArg (moduleHomologyClass S) (Subtype.ext (hu.trans hv.symm))
  letI : Subsingleton (C.homology 2) :=
    (C.homologyIsoSc' 3 2 1 (by simp) (by simp)).toLinearEquiv.injective.subsingleton
  exact (geometricHomologyIso (k := k) K 2).toLinearEquiv.surjective.subsingleton

theorem bettiNumber_two_eq_zero_of_nonempty_boundary
    (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces]
    (hK : IsCombinatorialManifoldWithBoundary 2 K)
    (hconn : _root_.IsPreconnected K.space)
    (hbd : (boundaryComplex 2 K).space.Nonempty) :
    DifferentialGeometry.Homology.bettiNumber k (TopCat.of K.space) 2 = 0 := by
  letI := homology_two_subsingleton_of_nonempty_boundary (k := k) K hK hconn hbd
  exact Module.finrank_zero_of_subsingleton

theorem eulerChar_eq_one_sub_bettiOne_of_nonempty_boundary
    (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces]
    (hK : IsCombinatorialManifoldWithBoundary 2 K)
    (hconn : _root_.IsConnected K.space)
    (hbd : (boundaryComplex 2 K).space.Nonempty) :
    eulerChar K = 1 - (DifferentialGeometry.Homology.bettiOne K.space : ℤ) := by
  have hEuler := eulerChar_eq_one_sub_bettiOne_add_bettiTwo K
    (fun s hs => hK.card_le K hs) hconn
  rw [bettiNumber_two_eq_zero_of_nonempty_boundary (k := ℚ) K hK
    hconn.isPreconnected hbd, Nat.cast_zero, add_zero] at hEuler
  exact hEuler

/-- A genuinely non-disk surface with one actual boundary circle has
positive rational first homology.  No classification or group property
is assumed: the zero-Betti alternative gives the actual marked PL disk. -/
theorem bettiOne_pos_of_single_boundary_of_not_isPLBall
    (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces]
    (hK : IsCombinatorialManifoldWithBoundary 2 K)
    (hconn : _root_.IsConnected K.space)
    (hbd : IsPLSphere 1 (boundaryComplex 2 K).space)
    (hnot : ¬ IsPLBall 2 K.space) : 0 < DifferentialGeometry.Homology.bettiOne K.space := by
  by_contra hpos
  have hb : DifferentialGeometry.Homology.bettiOne K.space = 0 := Nat.eq_zero_of_not_pos hpos
  have hχ : eulerChar K = 1 := by
    rw [eulerChar_eq_one_sub_bettiOne_of_nonempty_boundary K hK hconn
      hbd.isConnected_one.nonempty, hb, Nat.cast_zero, sub_zero]
  obtain ⟨r, hr, _⟩ := hK.exists_isPLHomeomorphOn_of_eulerChar_eq_one
    K hconn hbd rfl hχ
  exact hnot ⟨r, hr⟩

end RauzyN4.SurfaceBoundaryEuler
