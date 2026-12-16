import RauzyN4.OriginalFaithfulSlabInterior
import RauzyN4.OriginalLayerSphereFilling

/-!
The SAME global filling ball is retained in every sufficiently late
actual slab. The earlier core cannot be swallowed because it contains
the original root outside the earlier original open end. The later
closed tail cannot be swallowed because the produced cofinal tails
escape that compact ball. No arbitrary-subdomain irreducibility is used.
-/
noncomputable section
open Set Topology Classical
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear
namespace RauzyN4.OriginalFaithfulEndSystem
open SphericalCoreDomains R148ActualSphereCompactification FiniteCapDecomposition
open OriginalPLSurfaceCore OriginalSurfaceCoreExhaustion OriginalComplementComponents
open OriginalIncompressibleEndSurfaces OriginalFiniteTails
open OriginalSphereConfinementGoal OriginalTerminalTailFilling
open EssentialAnchorSeparation GeometricEngulfingGoal

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
local instance slabFillingSphereLPC : LocallyPathConnectedSpace SphereThree :=
  ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 3)) SphereThree

variable {O : Set SphereThree} {hO : ControlledDomain O} {p : SphereThree}
  {hp : p ∉ O}

theorem System.closedTail_connected (d : System O hO p hp) (j : ℕ) (i : Index O) :
    IsConnected (d.closedTail j i) :=
  (d.closedTailWithin_connected j i).image _ continuous_subtype_val.continuousOn

theorem System.tail_subset_original_open_end (d : System O hO p hp)
    (j : ℕ) (i : Index O) :
    d.tail j i ⊆ OriginalFiniteTails.tail O (sequence O hO p hp (d.stage j)).carrier i := by
  intro x hx
  rcases hx.1 with hs | ht
  · exact (hx.2 ((d.core j i).original_root_subset hs)).elim
  · exact ht

/-- Every fixed actual closed tail has a point outside each compact
subset of O. This uses the constructed common cofinal family itself. -/
theorem System.closedTail_not_subset_compact (d : System O hO p hp)
    (k : ℕ) (i : Index O) (Q : Set SphereThree) (hQ : IsCompact Q) (hQO : Q ⊆ O) :
    ¬ d.closedTail k i ⊆ Q := by
  obtain ⟨J, hJ⟩ := d.closed_tails_eventually_avoid_compact Q hQ hQO
  let l := max J (k + 1)
  have hkl : k ≤ l := (Nat.le_succ k).trans (le_max_right _ _)
  obtain ⟨x, hx⟩ := (d.closedTail_connected l i).nonempty
  intro hsub
  exact disjoint_left.mp (hJ l (le_max_left _ _) i)
    (hsub (d.closedTail_antitone i hkl hx)) hx

/-- The original earlier-tail filling is an intermediate paid input;
the following uniform theorem supplies it from the original hypotheses. -/
theorem System.slab_filling_of_original_tail (d : System O hO p hp)
    {j k : ℕ} (hjk : j < k) (i : Index O)
    (hfill : TailSphereFilling O hO p (sequence O hO p hp (d.stage j))) :
    RetainedChartFillings.ChartSphereFilling p (d.slabCoordinates j k i) := by
  intro S hS hSin
  rw [d.slab_coordinate_image j k i] at hSin
  have hStail : chartMap p '' S ⊆
      OriginalFiniteTails.tail O (sequence O hO p hp (d.stage j)).carrier i := by
    intro x hx
    exact d.tail_subset_original_open_end j i ((d.slab_interior j k i).subset (hSin hx)).1
  obtain ⟨B, hBc, hBS, hB, hBi⟩ := hfill i S hS hStail
  let Q : Set SphereThree := chartMap p '' B
  have hQc : IsCompact Q := hBc.image (chartMap p).continuous
  have hQO : Q ⊆ O := fun x hx => (hBi hx).2
  have hpW : p ∉ interior (d.slab j k i) :=
    fun hpw => hp (d.slab_inside j k i (interior_subset hpw))
  have hfrQ : frontier Q ⊆ interior (d.slab j k i) :=
    chart_cap_frontier (interior (d.slab j k i)) p hpW B hBc
      (fun x hx => hSin ⟨x, hBS ▸ hx, rfl⟩)
  have hdA : Disjoint (d.original j i) (frontier Q) := by
    apply disjoint_left.mpr
    intro x hx hf
    exact ((d.slab_interior j k i).subset (hfrQ hf)).1.2 hx
  have hAout : d.original j i ⊆ Qᶜ := by
    rcases connected_avoiding_frontier
      (d.core j i).original_pathConnected.isConnected.isPreconnected hQc.isClosed hdA
      with hin | hout
    · let b := (d.step j).base i
      have hbA : b.val ∈ d.original j i := (d.core j i).original_root_subset b.property
      have hbQ : b.val ∈ Q := interior_subset (hin hbA)
      exact (connectedComponentIn_subset _ _ (hBi hbQ).1
        (surface_subset_core _ i b.property)).elim
    · exact hout
  have hdT : Disjoint (d.closedTail k i) (frontier Q) := by
    apply disjoint_left.mpr
    intro x hx hf
    exact ((d.slab_interior j k i).subset (hfrQ hf)).2 hx
  have hTout : d.closedTail k i ⊆ Qᶜ := by
    rcases connected_avoiding_frontier (d.closedTail_connected k i).isPreconnected
      hQc.isClosed hdT with hin | hout
    · exact (d.closedTail_not_subset_compact k i Q hQc hQO
        (hin.trans interior_subset)).elim
    · exact hout
  have hQin : Q ⊆ interior (d.slab j k i) := by
    intro x hx
    rw [d.slab_interior j k i]
    exact ⟨⟨Or.inr (hBi hx), fun hA => hAout hA hx⟩, fun hT => hTout hT hx⟩
  refine ⟨B, hBc, hBS, hB, ?_⟩
  rw [d.slab_coordinate_image j k i]
  exact hQin

/-- One threshold pays the earlier-tail filling for every later pair of
actual selected stages and every original end. No filling, confinement,
compact core or irreducibility condition is added to the original inputs. -/
theorem System.eventually_slab_filling (d : System O hO p hp)
    (hSF : ChartwiseSphereFilling O) (hno : ¬ BallEngulfing O p) :
    ∃ J : ℕ, ∀ j : ℕ, J ≤ j → ∀ k : ℕ, j < k → ∀ i : Index O,
      RetainedChartFillings.ChartSphereFilling p (d.slabCoordinates j k i) := by
  obtain ⟨J, _, hconf⟩ := OriginalGeometricConfinement.eventual_geometric_anchor O hO p hp hno
  refine ⟨J, ?_⟩
  intro j hj k hjk i
  have hn : J ≤ d.stage j := hj.trans (d.index_le_stage j)
  have hfill := tail_filling_of_confined O hO p hp hSF
    (sequence O hO p hp (d.stage j)) (hconf (d.stage j) hn)
  exact d.slab_filling_of_original_tail hjk i hfill

end RauzyN4.OriginalFaithfulEndSystem
