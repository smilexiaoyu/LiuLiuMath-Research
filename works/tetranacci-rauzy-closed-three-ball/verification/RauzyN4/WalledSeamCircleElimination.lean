import RauzyN4.WalledSeamCleanDiskPatch
import RauzyN4.SeamCircleReplacement
import RauzyN4.SeamCircleSubfamily

/-!
Actual finite circle elimination in the original partial double.
The input data are the current proper embedded disk and its actual
general-position intersection: an anchored arc and finitely many
disjoint PL circles.  Each step internally obtains a seam filling
disk from the original seam injection, chooses an actual innermost
disk and clean patch, constructs the cap and returns the new disk.
The finite number of circles strictly decreases.  The whole old rim
is fixed throughout.  The arc and the raw crossings at all surviving
circles are preserved, so no new general-position or surgery input is
needed during the induction.
-/

noncomputable section
open Set Topology Classical Filter
open scoped Manifold
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear
open RauzyN4.WalledSurfaceCobordism RauzyN4.WalledArcPartialDouble

namespace RauzyN4.WalledSeamCircleElimination
open AnnularDoubleModel SeamPatchOpenRegion CopySetTopology

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4500000

local notation "Three" => EuclideanSpace ℝ (Fin 3)

local instance : DecidableEq E3 := Classical.decEq _
local instance : DecidableEq DoubleSpace := Classical.decEq _

variable {D : WalledSurfaceCobordism.Data} {A : Set E3} {γ : ℝ → E3}
  {B : WalledArcBoundary.Data D A γ}

def HasCircleCrossings (R : WalledArcPartialDouble.Data D B)
    (Q : Set DoubleSpace) (C : Set (Set DoubleSpace)) : Prop :=
  letI : Finite R.double.complex.faces := R.double.complex_finite.to_subtype
  letI := combinatorialChartedSpace (double 3 R.double.complex)
    (isCombinatorialManifold_double_succ_succ R.double.complex R.double.manifold)
  ∀ J ∈ C, ∀ y ∈ copySet R.double.complex J,
    ∃ e ∈ atlas Three (double 3 R.double.complex).space, y ∈ e.source ∧
      HasPLCrossingAt (e '' (copySet R.double.complex Q ∩ e.source))
        (e '' (copySet R.double.complex R.double.seam.space ∩ e.source)) (e y)

/-- These are literal geometric data of one disk and its actual finite
intersection.  In particular there is no assumed seam disk, cap,
replacement map, next state or complexity decrease. -/
structure Data (R : WalledArcPartialDouble.Data D B) (H : Set DoubleSpace) where
  disk : Set DoubleSpace
  parameter : (Fin 3 → ℝ) → DoubleSpace
  product : IsPLHomeomorphOn parameter (stdSimplex ℝ (Fin 3)) disk
  subset : disk ⊆ R.double.complex.space
  proper : disk ∩ (boundaryComplex 3 R.double.complex).space = parameter '' stdSimplexBoundary 2
  circles : Set (Set DoubleSpace)
  finite_circles : circles.Finite
  circles_sphere : ∀ J ∈ circles, IsPLSphere 1 J
  circles_disjoint : circles.PairwiseDisjoint id
  circles_interior : ∀ J ∈ circles, Disjoint J (boundaryComplex 2 R.double.seam).space
  arc_connected : IsPreconnected H
  arc_closed : IsClosed H
  arc_disjoint : ∀ J ∈ circles, Disjoint H J
  arc_anchor : (H ∩ (boundaryComplex 2 R.double.seam).space).Nonempty
  intersection : disk ∩ R.double.seam.space = H ∪ ⋃₀ circles
  crossings : HasCircleCrossings R disk circles

namespace Data

variable {R : WalledArcPartialDouble.Data D B} {H : Set DoubleSpace}

theorem exists_actual_step (S : Data R H) (hne : S.circles.Nonempty) :
    ∃ T : Data R H, T.circles ⊂ S.circles ∧ T.circles.ncard < S.circles.ncard ∧
      EqOn T.parameter S.parameter (stdSimplexBoundary 2) := by
  classical
  letI : Finite R.double.complex.faces := R.double.complex_finite.to_subtype
  letI : Finite R.double.seam.faces := R.double.seam_finite.to_subtype
  let _ := combinatorialChartedSpace (double 3 R.double.complex)
    (isCombinatorialManifold_double_succ_succ R.double.complex R.double.manifold)
  have hFN : R.double.seam.space ⊆ R.double.complex.space :=
    R.double.inter_eq.symm.subset.trans
      (inter_subset_left.trans (subset_union_left.trans R.double.union_eq.symm.subset))
  obtain ⟨P⟩ := WalledSeamCleanDiskPatch.exists_actual_patch R
    (show IsPLBall 2 S.disk from ⟨S.parameter, S.product⟩) S.subset S.finite_circles hne
    S.circles_sphere S.circles_disjoint S.circles_interior S.arc_connected S.arc_closed
    S.arc_disjoint S.arc_anchor S.intersection
  have hraw := S.crossings P.circle P.circle_mem
  obtain ⟨Q, q, hq, hQN, hfix, hproper, hsub, hclopen, hdeleted, hgerm⟩ :=
    SeamCircleReplacement.exists_actual_replacement R.double.complex R.double.seam
      R.double.manifold hFN R.seam_proper S.product S.subset S.proper P hraw
  have hanchorNew : (H ∩ (Q ∩ R.double.seam.space)).Nonempty := by
    obtain ⟨x, hxH, hxBdS⟩ := S.arc_anchor
    have hxOld := S.intersection.symm.subset (Or.inl hxH)
    have hxBdN := (R.seam_proper.symm.subset hxBdS).2
    have hxRim := S.proper.subset ⟨hxOld.1, hxBdN⟩
    exact ⟨x, hxH, (hproper.symm.subset hxRim).1, hxOld.2⟩
  obtain ⟨C', hC'fin, hC'strict, hC'card, -, hinter⟩ :=
    SeamCircleSubfamily.exists_strict_circle_subfamily S.finite_circles S.intersection
      S.arc_connected (fun J hJ => (S.circles_sphere J hJ).isConnected)
      hsub hclopen hanchorNew P.circle_mem hdeleted
  have hC'sub : C' ⊆ S.circles := hC'strict.subset
  have hnewCross : HasCircleCrossings R Q C' := by
    intro J hJC y hy
    obtain ⟨e, he, hye, hc⟩ := S.crossings J (hC'sub hJC) y hy
    have hJQ : J ⊆ Q ∩ R.double.seam.space := fun x hx =>
      hinter.symm.subset (Or.inr (mem_sUnion.mpr ⟨J, hJC, hx⟩))
    have hyNew := copySet_mono R.double.complex hJQ hy
    have hg := chart_image_germ e hye (hgerm y hyNew)
    refine ⟨e, he, hye, hc.congr ?_ (Filter.Eventually.of_forall (fun _ => Iff.rfl))⟩
    filter_upwards [hg] with z hz
    exact hz.symm
  let T : Data R H := {
    disk := Q
    parameter := q
    product := hq
    subset := hQN
    proper := hproper.trans hfix.image_eq.symm
    circles := C'
    finite_circles := hC'fin
    circles_sphere := fun J hJ => S.circles_sphere J (hC'sub hJ)
    circles_disjoint := fun J hJ L hL hJL =>
      S.circles_disjoint (hC'sub hJ) (hC'sub hL) hJL
    circles_interior := fun J hJ => S.circles_interior J (hC'sub hJ)
    arc_connected := S.arc_connected
    arc_closed := S.arc_closed
    arc_disjoint := fun J hJ => S.arc_disjoint J (hC'sub hJ)
    arc_anchor := S.arc_anchor
    intersection := hinter
    crossings := hnewCross }
  exact ⟨T, hC'strict, hC'card, hfix⟩

/-- The actual finite chain terminates because its actual circle count
strictly decreases at every constructed step. -/
theorem exists_actual_circle_free_data (S : Data R H) :
    ∃ T : Data R H, T.circles = ∅ ∧ EqOn T.parameter S.parameter (stdSimplexBoundary 2) := by
  classical
  have go : ∀ n : ℕ, ∀ S : Data R H, S.circles.ncard = n →
      ∃ T : Data R H, T.circles = ∅ ∧ EqOn T.parameter S.parameter (stdSimplexBoundary 2) := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro S hSn
      by_cases hS : S.circles = ∅
      · exact ⟨S, hS, fun _ _ => rfl⟩
      · obtain ⟨T, -, hcard, hfix⟩ := S.exists_actual_step (Set.nonempty_iff_ne_empty.mpr hS)
        have hcard' : T.circles.ncard < n := by simpa only [hSn] using hcard
        obtain ⟨U, hU, hUfix⟩ := ih T.circles.ncard hcard' T rfl
        exact ⟨U, hU, fun x hx => (hUfix hx).trans (hfix hx)⟩
  exact go S.circles.ncard S rfl

/-- The final disk is an actual PL embedding in the original partial
double, and its exact intersection with the seam is the original
returning arc.  The original disk parameter is fixed on the whole rim. -/
theorem exists_actual_circle_free_disk (S : Data R H) :
    ∃ (Q : Set DoubleSpace) (q : (Fin 3 → ℝ) → DoubleSpace),
      IsPLHomeomorphOn q (stdSimplex ℝ (Fin 3)) Q ∧
      Q ⊆ R.double.complex.space ∧
      EqOn q S.parameter (stdSimplexBoundary 2) ∧
      Q ∩ (boundaryComplex 3 R.double.complex).space = S.parameter '' stdSimplexBoundary 2 ∧
      Q ∩ R.double.seam.space = H := by
  obtain ⟨T, hT, hfix⟩ := S.exists_actual_circle_free_data
  refine ⟨T.disk, T.parameter, T.product, T.subset, hfix,
    T.proper.trans hfix.image_eq, ?_⟩
  simpa only [hT, sUnion_empty, union_empty] using T.intersection

end Data

end RauzyN4.WalledSeamCircleElimination
