import RauzyN4.RootNormalCoreState
import RauzyN4.RootComponentGroups
import RauzyN4.RootNormalCutSupport
import RauzyN4.RootNormalSubgroupRestriction

/-!
One genuine interior compression retains the same normally generated
subgroup in the actual component containing the entire root.  The actual
handle detector and weak Kurosh pay support in the whole cut; literal
component loop lifting pays passage to the same root component.
Both separating and nonseparating cuts are handled in this one proof.
-/

noncomputable section
open Set Topology Classical
open scoped ContinuousMap
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear

namespace RauzyN4.RootNormalCoreState

open SphericalCoreDomains OriginalPLSurfaceCore
open MixedCoreGoal RelativeInnerCoreGoal RetainedChartFillings
open RootComponentGeometry RootProtectedInnerCut RootNormalSubgroupTransport

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000
local instance : DecidableEq R3Coordinates := Classical.decEq _

variable {p : SphereThree} {U S R : Set R3Coordinates} {b : S}

/-- The raw actual cut and the whole root determine the retained
component.  The next subgroup is exactly the comap of the old subgroup. -/
theorem exists_inner_restriction (s : State p U S R b) (d : Cut S s.core) :
    ∃ a : ConnectedComponents d.data.cut.space,
      ∃ t : RestrictionStep s,
        t.next.core = selectedCore (cutCore s.core d.data) a := by
  obtain ⟨hSC, hsupp, _hcutinj⟩ := RootNormalCutSupport.actual_cut_support
    d.data S s.root_inside d.away_root b
    s.normalData.subgroup.subtype (fun x y h => Subtype.ext h)
    s.normalData.root s.normalData.normally_generated s.normalData.root_exact
  obtain ⟨a, hSa⟩ := InteriorCutComponents.exists_component_containing_connected_subset
    d.data.cut s.root_connected hSC
  let T := selectedCore (cutCore s.core d.data) a
  obtain ⟨hconn, hTC, hP, hcost, V, hV, hSV, hg⟩ :=
    d.selected_geometry (by simp [R3Coordinates]) s.root_protected a hSa
  change T.carrier ⊆ s.core.carrier at hTC
  let j := FundamentalGroup.map (ContinuousMap.inclusion hTC) (Set.inclusion hSa b)
  let q := FundamentalGroup.map (RootComponentGroups.inclusion d.data.cut a)
    (Set.inclusion hSa b)
  let k := FundamentalGroup.map (HandleReconstructionGoal.cutInclusion d.data)
    (Set.inclusion hSC b)
  have hq : Function.Surjective q :=
    RootComponentGroups.inclusion_surjective d.data.cut a (Set.inclusion hSa b)
  have htriangle : j = k.comp q := by
    apply MonoidHom.ext
    intro g
    induction g using Path.Homotopic.Quotient.ind with
    | mk z => rfl
  have hj : Function.Injective j := by
    obtain ⟨hAC, _ρ, _hleft, hinj⟩ := d.data.component_retraction a
    exact hinj (Set.inclusion hSa b)
  have hsupport : s.normalData.subgroup ≤ j.range := by
    intro g hg
    obtain ⟨z, hz⟩ := hsupp ⟨⟨g, hg⟩, rfl⟩
    obtain ⟨w, hw⟩ := hq z
    refine ⟨w, ?_⟩
    exact (DFunLike.congr_fun htriangle w).trans ((congrArg k hw).trans hz)
  let t : State p U S R b := {
    core := T
    connected := hconn
    root_protected := hP
    root_inside := hSa
    normalData := s.normalData.restrict hSa hTC hj hsupport
    filling := selected_cut_sphere_filling p s.core d.data d.diskBoundary s.filling a
    germ := compose_germs ⟨V, hV, hSV, hg⟩ s.germ
  }
  refine ⟨a, {
    next := t
    inside := hTC
    inclusion_injective := hj
    subgroup_exact := ?_
    cost_lt := hcost
  }, rfl⟩
  exact s.normalData.restrict_subgroup hSa hTC hj hsupport

/-- Here the cut itself is produced from failure of inner
incompressibility.  No disk, support map or step operation is an input. -/
theorem exists_inner_step (s : State p U S R b)
    (hnot : ¬ InnerIncompressible s.core) : Nonempty (RestrictionStep s) := by
  obtain ⟨d⟩ := s.exists_raw_inner_cut hnot
  obtain ⟨_, t, _⟩ := exists_inner_restriction s d
  exact ⟨t⟩

/-- Every least-cost state is inward incompressible.  All geometry and
both actual handle branches have been paid by the preceding producers. -/
theorem Minimal.inner {s : State p U S R b} (hmin : Minimal s) :
    InnerIncompressible s.core := by
  by_contra hnot
  obtain ⟨t⟩ := exists_inner_step s hnot
  exact (not_lt_of_ge (hmin t.next)) t.cost_lt

end RauzyN4.RootNormalCoreState
