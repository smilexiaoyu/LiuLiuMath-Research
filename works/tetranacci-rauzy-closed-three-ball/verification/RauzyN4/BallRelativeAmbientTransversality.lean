import RauzyN4.PinnedLoopCompatible

/-!
Actual ambient PL general position inside one actual three-ball.  The
whole boundary and any specified protected polyhedron are fixed pointwise.
Consequently a specified embedded disk and its original boundary remain
embedded and exactly marked after the move.
-/
noncomputable section

open Set Topology Classical
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear

namespace RauzyN4.BallRelativeAmbientTransversality

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000

local notation "E3" => EuclideanSpace ℝ (Fin 3)

/-- A global PL homeomorphism fixing the boundary of an actual three-ball
preserves that same ball.  Compactness and the connected exterior decide
the side; no smallness or caller-supplied invariance assumption is used. -/
theorem image_eq_of_fixed_frontier {P : Set E3} (hP : IsPLBall 3 P)
    {h : E3 → E3} (hh : IsPLHomeomorphOn h univ univ)
    (hfix : EqOn h id (frontier P)) : h '' P = P := by
  classical
  have hhP : IsPLHomeomorphOn h P (h '' P) :=
    hh.restrict hP.isPolyhedron (subset_univ _)
  have himage : IsPLBall 3 (h '' P) := hP.of_isPLHomeomorphOn hhP
  have hfront : frontier (h '' P) = frontier P := by
    calc
      frontier (h '' P) = h '' frontier P :=
        (hhP.image_frontier rfl hP.isPolyhedron.isClosed
          himage.isPolyhedron.isClosed).symm
      _ = id '' frontier P := hfix.image_eq
      _ = frontier P := image_id (frontier P)
  obtain ⟨b, hb⟩ := hP
  have hP' : IsPLBall 3 P := ⟨b, hb⟩
  let φ : P ≃ₜ Metric.closedBall (0 : E3) 1 :=
    hb.homeomorph.symm.trans
      (DifferentialGeometry.Simplex.stdSimplexNormedBallHomeomorph
        (EuclideanSpace.equiv (Fin 3) ℝ).symm)
  have hext : IsConnected Pᶜ :=
    DifferentialGeometry.Topology.isConnected_compl_of_homeomorphClosedBall_of_isBicollared
      (by rw [← Module.finrank_eq_rank']; norm_num) φ hP'.isBicollared_frontier
  exact DifferentialGeometry.Topology.eq_of_isCompact_of_frontier_eq
    himage.isPolyhedron.isCompact hP'.isPolyhedron.isCompact
    himage.closure_interior hP'.closure_interior
    (isConnected_interior_of_isPLBall hP').isPreconnected hext.isPreconnected
    himage.nonempty hfront

/-- The actual move is produced internally from the paid small-displacement
extension.  Its restriction is an actual PL self-homeomorphism of the
original ball, not merely a new parametrized ball. -/
theorem exists_actual_relative_crossing
    {P Q : Set E3} (hP : IsPLBall 3 P) (hQ : IsPolyhedron Q)
    (K L : Geometry.SimplicialComplex ℝ E3) [Finite K.faces] [Finite L.faces]
    (hK : IsCombinatorialManifoldWithBoundary 2 K)
    (hL : IsCombinatorialManifoldWithBoundary 2 L)
    (hKP : K.space ⊆ P) {ε : ℝ} (hε : 0 < ε) :
    ∃ h : E3 → E3,
      IsPLHomeomorphOn h univ univ ∧ IsPLHomeomorphOn h P P ∧
      (∀ x, dist (h x) x < ε) ∧ EqOn h id (frontier P ∪ Q) ∧
      h '' K.space ⊆ P ∧
      IsPLHomeomorphOn h K.space (h '' K.space) ∧
      IsPolyhedron ((h '' K.space) ∩ L.space) ∧
      (h '' K.space) ∩ frontier P = K.space ∩ frontier P ∧
      ∀ x ∈ (h '' K.space) ∩ L.space,
        x ∉ frontier P ∪ Q → HasPLCrossingAt (h '' K.space) L.space x := by
  classical
  have hprotected : IsPolyhedron (frontier P ∪ Q) :=
    hP.isPLSphere_frontier.isPolyhedron.union hQ
  obtain ⟨h, -, -, -, -, hh, hclose, -, hfix, hcross⟩ :=
    exists_small_homeomorph_generalPosition_off_polyhedron_with_lipschitz_displacement
      K L hK hL (by simp) hprotected isOpen_univ
      (subset_univ _) (subset_univ _) hε zero_lt_one
  have hfixB : EqOn h id (frontier P) := fun x hx => hfix (Or.inl hx)
  have hsame : h '' P = P := image_eq_of_fixed_frontier hP hh hfixB
  have hhP : IsPLHomeomorphOn h P P := by
    have h := hh.restrict hP.isPolyhedron (subset_univ P)
    rwa [hsame] at h
  have hhK : IsPLHomeomorphOn h K.space (h '' K.space) :=
    hh.restrict (isPolyhedron_space K) (subset_univ _)
  have htrace : (h '' K.space) ∩ frontier P = K.space ∩ frontier P := by
    ext y
    constructor
    · rintro ⟨⟨x, hx, hxy⟩, hyB⟩
      have hxy' : x = y := hh.bijOn.injOn (mem_univ _) (mem_univ _)
        (hxy.trans (hfixB hyB).symm)
      exact ⟨hxy' ▸ hx, hyB⟩
    · rintro ⟨hyK, hyB⟩
      exact ⟨⟨y, hyK, hfixB hyB⟩, hyB⟩
  refine ⟨h, hh, hhP, hclose, hfix, ?_, hhK, ?_, htrace, hcross⟩
  · rintro y ⟨x, hx, rfl⟩
    exact hhP.bijOn.mapsTo (hKP hx)
  · exact ((isPolyhedron_space K).image_of_isPiecewiseAffineOn
      hhK.isPiecewiseAffineOn hhK.bijOn.injOn).inter (isPolyhedron_space L)

end RauzyN4.BallRelativeAmbientTransversality
