import RauzyN4.SurfaceBoundaryPush

/-!
An intrinsic positive-time push for any actual orientable finite PL
surface with boundary.  The auxiliary closed surface is its actual
double; the second-copy finite complex and its PL homeomorphism are
constructed internally, then the push is returned to the original
carrier pointwise.  No closed ambient surface is an input.
-/

noncomputable section
open Set Topology Classical
open scoped unitInterval
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear

namespace RauzyN4.SurfaceIntrinsicPositivePush

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000

private theorem boundaryComplex_eq_canonical
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (d : DecidableEq F) (n : ℕ) (K : Geometry.SimplicialComplex ℝ F) :
    @boundaryComplex F _ _ d n K = @boundaryComplex F _ _ (Classical.decEq F) n K := by
  exact congrArg (fun d' : DecidableEq F => @boundaryComplex F _ _ d' n K)
    (Subsingleton.elim d (Classical.decEq F))

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]

theorem exists_positive_push
    (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces]
    (hK : IsCombinatorialManifoldWithBoundary 2 K) (hor : IsOrientable 2 K) :
    ∃ r : C(I × K.space, K.space), (∀ x, r (0, x) = x) ∧
      ∀ t : I, 0 < t.val → ∀ x,
        (r (t, x)).val ∉ (boundaryComplex 2 K).space := by
  let R := boundaryRelSubdivision 2 K
  let B := boundaryComplex 2 K
  let A := glued₂ K B id
  let L := double 2 K
  letI : Finite R.faces := (boundaryRelSubdivision_faces_finite 2 K).to_subtype
  letI : Finite A.faces := (glued₂_faces_finite K B id).to_subtype
  letI : Finite L.faces := (gluedComplex_faces_finite R K (isGlueIso_id B)
    (boundaryComplex_faces_subset 2 K) (boundaryComplex_full_boundaryRelSubdivision 2 K)).to_subtype
  have hL : IsCombinatorialManifold 2 L := isCombinatorialManifold_double_succ_succ K hK
  have hLo : IsOrientable 2 L := IsOrientable.double K hK hor
  let ι : E → E × E × ℝ := simplicialMap K (glueEmbed₂ B id)
  have hι : IsPLHomeomorphOn ι K.space A.space :=
    isPLHomeomorphOn_embedComplex K (glueEmbed₂ B id) (glueSnd E E) (fun _ _ _ _ => rfl)
  have hA : IsCombinatorialManifoldWithBoundary 2 A := hK.of_isPLHomeomorphOn hι
  have hAL : A.space ⊆ L.space := by
    dsimp only [L, double]
    rw [gluedComplex_space]
    exact subset_union_right
  have hboundary := boundaryComplex_space_of_isPLHomeomorphOn K A hK hι
  let e : K.space ≃ₜ A.space := hι.homeomorph
  obtain ⟨rA, hrA₀, hrApos⟩ := SurfaceBoundaryPush.exists_positive_push L A hL hLo hA hAL
  let input : C(I × K.space, I × A.space) :=
    ⟨fun q => (q.1, e q.2), continuous_fst.prodMk (e.continuous.comp continuous_snd)⟩
  let r : C(I × K.space, K.space) := (e.symm : C(A.space, K.space)).comp (rA.comp input)
  refine ⟨r, ?_, ?_⟩
  · intro x
    change e.symm (rA (0, e x)) = x
    rw [hrA₀, e.symm_apply_apply]
  · intro t ht x hx
    have hval : e (r (t, x)) = rA (t, e x) := e.apply_symm_apply _
    have hb : (e (r (t, x))).val ∈ (boundaryComplex 2 A).space := by
      simp only [boundaryComplex_eq_canonical] at hboundary hx ⊢
      rw [hboundary]
      exact ⟨(r (t, x)).val, hx, rfl⟩
    rw [hval] at hb
    apply hrApos t ht (e x)
    simpa only [boundaryComplex_eq_canonical] using hb

end RauzyN4.SurfaceIntrinsicPositivePush
