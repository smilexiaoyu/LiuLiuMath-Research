import RauzyN4.AnnularDoubleModel

/-!
The actual closed double retracts continuously onto its original
manifold.  Both copies are glued by the identity; the second affine
coordinate therefore folds both literal copies back to the original
carrier.  This proves preservation of non-nullity for actual copied
loops without an additional fundamental-group injectivity assumption.
-/

noncomputable section
open Set Topology Classical
open scoped ContinuousMap
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear

namespace RauzyN4.AnnularDoubleFold
open AnnularDoubleModel

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]

/-- The affine second coordinate sends both actual glued copies into
the original carrier.  On the first copy this uses the literal identity
gluing and the actual subdivision's unchanged carrier. -/
theorem glueSnd_mem_of_mem_double
    (N : Geometry.SimplicialComplex ℝ E) {z : E × E × ℝ}
    (hz : z ∈ (double 3 N).space) :
    glueSnd E E z ∈ N.space := by
  let R := boundaryRelSubdivision 3 N
  let Bd := boundaryComplex 3 N
  dsimp only [double] at hz
  rw [gluedComplex_space] at hz
  change z ∈ (glued₁ R Bd id).space ∪ (glued₂ N Bd id).space at hz
  rcases hz with hfirst | hsecond
  · obtain ⟨x, hx, rfl⟩ := (glued₁_space R Bd id).subset hfirst
    have hfold : glueSnd E E (simplicialMap R (glueEmbed₁ Bd id) x) = x :=
      apply_simplicialMap_of_leftInverse R (glueEmbed₁ Bd id) (glueSnd E E)
        (fun _ _ _ _ => rfl) hx
    rw [hfold]
    exact (boundaryRelSubdivision_isSubdivision 3 N).space_eq.subset hx
  · exact glueSnd_mem_of_mem_glued₂ N Bd id hsecond

/-- A continuous map on the whole actual double, with codomain the
original carrier itself. -/
def fold (N : Geometry.SimplicialComplex ℝ E) :
    C((double 3 N).space, N.space) where
  toFun z := ⟨glueSnd E E (z : E × E × ℝ), glueSnd_mem_of_mem_double N z.property⟩
  continuous_toFun := (continuous_glueSnd.comp continuous_subtype_val).subtype_mk _

/-- The original carrier's actual inclusion into the second copy. -/
def copyInclusion (N : Geometry.SimplicialComplex ℝ E) [Finite N.faces] :
    C(N.space, (double 3 N).space) where
  toFun x := ⟨inclusion N (x : E), inclusion_mapsTo_double N x.property⟩
  continuous_toFun :=
    (inclusion_isPLHomeomorphOn N).isPiecewiseAffineOn.continuousOn.domRestrict.subtype_mk _

theorem copyInclusion_val (N : Geometry.SimplicialComplex ℝ E) [Finite N.faces]
    (x : N.space) :
    (copyInclusion N x : E × E × ℝ) = inclusion N (x : E) := rfl

/-- Exact return for any actual copied value, not merely for a chosen
representative of its homotopy class. -/
theorem fold_eq_of_value
    (N : Geometry.SimplicialComplex ℝ E)
    {x : (double 3 N).space} {y : N.space}
    (hxy : (x : E × E × ℝ) = inclusion N (y : E)) :
    fold N x = y := by
  apply Subtype.ext
  change glueSnd E E (x : E × E × ℝ) = (y : E)
  rw [hxy]
  exact glueSnd_simplicialMap N (boundaryComplex 3 N) id y.property

theorem fold_copyInclusion
    (N : Geometry.SimplicialComplex ℝ E) [Finite N.faces] (x : N.space) :
    fold N (copyInclusion N x) = x :=
  fold_eq_of_value N rfl

theorem fold_leftInverse_copyInclusion
    (N : Geometry.SimplicialComplex ℝ E) [Finite N.faces] :
    Function.LeftInverse (fold N) (copyInclusion N) := fold_copyInclusion N

/-- Nullity is equivalent before and after the actual copy inclusion.
The backward implication is obtained by composing the nullhomotopy
with the continuous fold on the entire double. -/
theorem copyInclusion_comp_nullhomotopic_iff
    (N : Geometry.SimplicialComplex ℝ E) [Finite N.faces]
    {X : Type*} [TopologicalSpace X] (γ : C(X, N.space)) :
    ((copyInclusion N).comp γ).Nullhomotopic ↔ γ.Nullhomotopic := by
  constructor
  · intro hnull
    have hfold := hnull.comp_right (fold N)
    have heq : (fold N).comp ((copyInclusion N).comp γ) = γ := by
      apply ContinuousMap.ext
      intro x
      exact fold_copyInclusion N (γ x)
    exact heq ▸ hfold
  · intro hnull
    exact hnull.comp_right (copyInclusion N)

/-- The normalizer's actual specified late values suffice to transfer
the original non-nullity into the actual double.  No abstract injective
fundamental-group map is supplied. -/
theorem not_nullhomotopic_of_original_values
    (N : Geometry.SimplicialComplex ℝ E)
    {X : Type*} [TopologicalSpace X]
    (γ : C(X, N.space)) (δ : C(X, (double 3 N).space))
    (hvalues : ∀ x, (δ x : E × E × ℝ) = inclusion N (γ x : E))
    (hnon : ¬ γ.Nullhomotopic) :
    ¬ δ.Nullhomotopic := by
  intro hnull
  have hfold := hnull.comp_right (fold N)
  have heq : (fold N).comp δ = γ := by
    apply ContinuousMap.ext
    intro x
    exact fold_eq_of_value N (hvalues x)
  exact hnon (heq ▸ hfold)

end RauzyN4.AnnularDoubleFold
