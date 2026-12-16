import RauzyN4.PartialDoubleSeamInjection
import RauzyN4.SurfaceNullCircleDisk

/-! An actual intersection circle in the embedded disk bounds an
actual disk in the same incompressible seam.  Null-homotopy in the
double is produced from the actual disk, not supplied by a caller. -/

noncomputable section
open Set Topology Classical
open scoped ContinuousMap
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear

namespace RauzyN4.ActualPartialDouble

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {K B : Geometry.SimplicialComplex ℝ E}

local instance : DecidableEq E := Classical.decEq _
local instance : DecidableEq (E × E × ℝ) := Classical.decEq _

/-- The circle, the containing disk and the seam are literal subsets
of the same actual partial double.  Original early incompressibility
forces the circle's actual null-homotopy in the seam. -/
theorem Data.exists_disk_in_seam_of_circle_in_disk
    (D : Data K B) [Finite B.faces]
    (hB : IsCombinatorialManifoldWithBoundary 2 B) (hor : IsOrientable 2 B)
    (hconn : IsPreconnected B.space)
    (hi : ∀ x : B.space, Function.Injective
      (FundamentalGroup.map (ContinuousMap.inclusion D.seam_source_subset) x))
    {Q J : Set (E × E × ℝ)} (hQ : IsPLBall 2 Q) (hQD : Q ⊆ D.complex.space)
    (hJ : IsPLSphere 1 J) (hJQ : J ⊆ Q) (hJS : J ⊆ D.seam.space)
    (hJbd : Disjoint J (boundaryComplex 2 D.seam).space) :
    ∃ (R : Set (E × E × ℝ)) (r : (Fin 3 → ℝ) → E × E × ℝ),
      IsPLHomeomorphOn r (stdSimplex ℝ (Fin 3)) R ∧ R ⊆ D.seam.space ∧
      r '' stdSimplexBoundary 2 = J ∧ Disjoint R (boundaryComplex 2 D.seam).space := by
  letI : Finite D.seam.faces := D.seam_finite.to_subtype
  have hSconn : IsPreconnected D.seam.space := by
    rw [D.seam_first]
    exact hconn.image D.first D.seam_pl.isPiecewiseAffineOn.continuousOn
  have hSor : IsOrientable 2 D.seam :=
    (isOrientable_iff_of_isPLHomeomorphOn hB D.seam_pl).mp hor
  apply SurfaceNullCircleDisk.exists_disk_of_circle_loops_null
    D.seam D.seam_manifold hSor hSconn hJ hJS hJbd
  intro x p
  letI : SimplyConnectedSpace Q := hQ.simplyConnectedSpace
  let a : C(J, Q) := ContinuousMap.inclusion hJQ
  let j : C(Q, D.complex.space) := ContinuousMap.inclusion hQD
  have hp : (p.map a.continuous).Homotopic (Path.refl (a x)) :=
    Path.Homotopic.Quotient.eq.mp
      (Subsingleton.elim (Path.Homotopic.Quotient.mk (p.map a.continuous))
        (Path.Homotopic.Quotient.refl (a x)))
  have hdouble := hp.map j
  apply Path.Homotopic.Quotient.eq.mp
  apply D.seam_fundamentalGroup_injective hi (Set.inclusion hJS x)
  change Path.Homotopic.Quotient.mk
      ((p.map (continuous_inclusion hJS)).map D.seamInclusion.continuous) =
    Path.Homotopic.Quotient.refl (D.seamInclusion (Set.inclusion hJS x))
  exact Path.Homotopic.Quotient.eq.mpr hdouble

end RauzyN4.ActualPartialDouble
