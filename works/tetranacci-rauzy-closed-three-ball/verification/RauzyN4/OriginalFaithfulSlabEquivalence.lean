import RauzyN4.OriginalFaithfulSlabCover
import RauzyN4.CollaredClosedCoverEquivalence

/-!
Actual cross-stage fundamental-group isomorphisms.  The later boundary
already maps isomorphically into its own tail, so the genuine collared
closed cover makes the slab map isomorphically into the earlier tail.
The earlier boundary then maps isomorphically into the same slab by the
literal inclusion triangle.  No late-boundary-to-slab injectivity is
assumed, and no product recognition is asserted.
-/
noncomputable section
open Set Topology Classical
open scoped ContinuousMap
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear
open DifferentialGeometry.Topology.VanKampen

namespace RauzyN4.OriginalFaithfulEndSystem

open SphericalCoreDomains FiniteCapDecomposition OriginalPLSurfaceCore
open OriginalSurfaceCoreExhaustion OriginalComplementComponents
open OriginalIncompressibleEndSurfaces OriginalFaithfulTailCollar
open TerminalCollarPrimitives GeometricEngulfingGoal

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2600000
local instance slabEquivalenceDecidableEq : DecidableEq R3Coordinates := Classical.decEq _

variable {O : Set SphereThree} {hO : ControlledDomain O} {p : SphereThree}
  {hp : p ∉ O}

def System.slabInsideEarlierTail (d : System O hO p hp) (j k : ℕ) (i : Index O) :
    d.slab j k i ⊆ d.closedTail j i := by
  rintro x ⟨y, hy, rfl⟩
  exact ⟨y, hy.1, rfl⟩

def System.slabInclusion (d : System O hO p hp) (j k : ℕ) (i : Index O) :
    C(d.slab j k i, d.closedTail j i) :=
  ContinuousMap.inclusion (d.slabInsideEarlierTail j k i)

def System.earlyNewSurfaceInsideSlab (d : System O hO p hp)
    {j k : ℕ} (hjk : j < k) (i : Index O) : d.newSurface j i ⊆ d.slab j k i :=
  fun _ hx => (d.slab_compact j k i).isClosed.frontier_subset
    ((d.slab_frontier hjk i).symm.subset (Or.inl hx))

def System.earlyBoundaryToSlab (d : System O hO p hp)
    {j k : ℕ} (hjk : j < k) (i : Index O) :
    C(d.newSurface j i, d.slab j k i) :=
  ContinuousMap.inclusion (d.earlyNewSurfaceInsideSlab hjk i)

theorem System.early_boundary_slab_triangle (d : System O hO p hp)
    {j k : ℕ} (hjk : j < k) (i : Index O) :
    (d.slabInclusion j k i).comp (d.earlyBoundaryToSlab hjk i) =
      d.newBoundaryInclusion j i := by
  ext x
  rfl

/-- The right boundary map in the actual slab cover is compared with
the already proved original-sphere boundary inclusion by actual chart
and nested-subspace homeomorphisms. -/
theorem System.slab_right_boundary_bijective (d : System O hO p hp)
    {j k : ℕ} (hjk : j < k) (i : Index O)
    (c : ThreeManifold.TwoSidedCollar (d.coordinateBoundaryToEarlierTailWithin hjk i))
    (hBQ : Set.range (d.coordinateBoundaryToEarlierTailWithin hjk i) ⊆
      d.slabRightWithinTail j k i)
    (x : boundary (d.core k i) (d.newIndex k i)) :
    Function.Bijective (FundamentalGroup.map (domainBoundaryInclusion c hBQ) x) := by
  let eS : boundary (d.core k i) (d.newIndex k i) ≃ₜ d.newSurface k i :=
    (coordinateChart_open p).isEmbedding.homeomorphImage _
  let eQ := d.slabRightHomeomorph hjk i
  let aMap : C(boundary (d.core k i) (d.newIndex k i), d.newSurface k i) :=
    ⟨eS, eS.continuous⟩
  let qMap : C(d.slabRightWithinTail j k i, d.closedTail k i) := ⟨eQ, eQ.continuous⟩
  let r := domainBoundaryInclusion c hBQ
  let a := FundamentalGroup.map aMap x
  let g := FundamentalGroup.map r x
  let q := FundamentalGroup.map qMap (r x)
  let f := FundamentalGroup.map (d.newBoundaryInclusion k i) (aMap x)
  have ha : Function.Bijective a :=
    bijective_fundamentalGroup_map_of_homotopyEquiv_leftInverse
      eS.symm.toHomotopyEquiv aMap (fun y => eS.symm_apply_apply y) x
  have hq : Function.Bijective q :=
    bijective_fundamentalGroup_map_of_homotopyEquiv_leftInverse
      eQ.symm.toHomotopyEquiv qMap (fun y => eQ.symm_apply_apply y) (r x)
  have hf : Function.Bijective f := d.new_boundary_bijective k i (aMap x)
  have triangle : q.comp g = f.comp a := by
    apply MonoidHom.ext
    intro u
    induction u using Path.Homotopic.Quotient.ind with
    | mk z => rfl
  constructor
  · intro u v huv
    apply ha.1
    apply hf.1
    exact (DFunLike.congr_fun triangle u).symm.trans
      ((congrArg q huv).trans (DFunLike.congr_fun triangle v))
  · intro v
    obtain ⟨w, hw⟩ := hf.2 (q v)
    obtain ⟨u, hu⟩ := ha.2 w
    refine ⟨u, hq.1 ?_⟩
    exact (DFunLike.congr_fun triangle u).trans ((congrArg f hu).trans hw)

/-- Actual van Kampen absorption, still on the literal subspace of the
earlier tail.  The collar and every cover hypothesis are produced here. -/
theorem System.slab_left_inclusion_bijective (d : System O hO p hp)
    {j k : ℕ} (hjk : j < k) (i : Index O)
    (x : d.slabLeftWithinTail j k i) :
    Function.Bijective (FundamentalGroup.map (subsetToAmbient (d.slabLeftWithinTail j k i)) x) := by
  letI : PathConnectedSpace (boundary (d.core k i) (d.newIndex k i)) :=
    isPathConnected_iff_pathConnectedSpace.mp
      (boundary_pathConnected (d.core k i) (d.newIndex k i))
  obtain ⟨c⟩ := d.exists_later_boundary_collar hjk i
  obtain ⟨hc, hm, hl, hr⟩ := d.slab_actual_closed_cover hjk i
  exact CollaredClosedCoverEquivalence.left_bijective_of_right_boundary_bijective c
    hc hm hl hr (d.slabLeftWithinTail_pathConnected hjk i)
    (d.slabRightWithinTail_pathConnected hjk i)
    (d.slab_right_boundary_bijective hjk i c (hm.symm.subset.trans inter_subset_right)) x

/-- The conclusion is the literal original-sphere inclusion from the
same actual compact slab into the same earlier closed tail, at every
original slab basepoint. -/
theorem System.slab_inclusion_bijective (d : System O hO p hp)
    {j k : ℕ} (hjk : j < k) (i : Index O) (x : d.slab j k i) :
    Function.Bijective (FundamentalGroup.map (d.slabInclusion j k i) x) := by
  let eP := d.slabLeftHomeomorph j k i
  let eT := d.closedTailWithinHomeomorph j i
  obtain ⟨y, rfl⟩ := eP.surjective x
  let aMap : C(d.slabLeftWithinTail j k i, d.slab j k i) := ⟨eP, eP.continuous⟩
  let tMap : C(d.closedTailWithin j i, d.closedTail j i) := ⟨eT, eT.continuous⟩
  let c := subsetToAmbient (d.slabLeftWithinTail j k i)
  let a := FundamentalGroup.map aMap y
  let f := FundamentalGroup.map (d.slabInclusion j k i) (aMap y)
  let g := FundamentalGroup.map c y
  let t := FundamentalGroup.map tMap (c y)
  have ha : Function.Bijective a :=
    bijective_fundamentalGroup_map_of_homotopyEquiv_leftInverse
      eP.symm.toHomotopyEquiv aMap (fun z => eP.symm_apply_apply z) y
  have hg : Function.Bijective g := d.slab_left_inclusion_bijective hjk i y
  have ht : Function.Bijective t :=
    bijective_fundamentalGroup_map_of_homotopyEquiv_leftInverse
      eT.symm.toHomotopyEquiv tMap (fun z => eT.symm_apply_apply z) (c y)
  have triangle : f.comp a = t.comp g := by
    apply MonoidHom.ext
    intro u
    induction u using Path.Homotopic.Quotient.ind with
    | mk z => rfl
  constructor
  · intro u v huv
    obtain ⟨u', rfl⟩ := ha.2 u
    obtain ⟨v', rfl⟩ := ha.2 v
    apply congrArg a
    apply hg.1
    apply ht.1
    exact (DFunLike.congr_fun triangle u').symm.trans
      (huv.trans (DFunLike.congr_fun triangle v'))
  · intro z
    obtain ⟨v, hv⟩ := ht.2 z
    obtain ⟨u, hu⟩ := hg.2 v
    refine ⟨a u, ?_⟩
    exact (DFunLike.congr_fun triangle u).trans ((congrArg t hu).trans hv)

/-- The earlier new surface maps isomorphically into the actual slab.
This follows from the exact inclusion triangle and the two proved maps
to the earlier tail; no assertion about the later face is used. -/
theorem System.early_boundary_to_slab_bijective (d : System O hO p hp)
    {j k : ℕ} (hjk : j < k) (i : Index O) (x : d.newSurface j i) :
    Function.Bijective (FundamentalGroup.map (d.earlyBoundaryToSlab hjk i) x) := by
  let g := FundamentalGroup.map (d.earlyBoundaryToSlab hjk i) x
  let f := FundamentalGroup.map (d.slabInclusion j k i) (d.earlyBoundaryToSlab hjk i x)
  let h := FundamentalGroup.map (d.newBoundaryInclusion j i) x
  have hf : Function.Bijective f :=
    d.slab_inclusion_bijective hjk i (d.earlyBoundaryToSlab hjk i x)
  have hh : Function.Bijective h := d.new_boundary_bijective j i x
  have triangle : f.comp g = h := by
    apply MonoidHom.ext
    intro u
    induction u using Path.Homotopic.Quotient.ind with
    | mk z => rfl
  constructor
  · intro u v huv
    apply hh.1
    exact (DFunLike.congr_fun triangle u).symm.trans
      ((congrArg f huv).trans (DFunLike.congr_fun triangle v))
  · intro v
    obtain ⟨u, hu⟩ := hh.2 (f v)
    exact ⟨u, hf.1 ((DFunLike.congr_fun triangle u).trans hu)⟩

/-- Original-input producer: the actual compatible system, literal
finite PL slabs, and both original inclusion isomorphisms are produced
without a caller-supplied system or geometric/group-theoretic bridge. -/
theorem original_terminal_slab_equivalences
    (O : Set SphereThree) (hO : ControlledDomain O) (p : SphereThree) (hp : p ∉ O)
    (hSF : ChartwiseSphereFilling O) (hno : ¬ BallEngulfing O p) :
    ∃ d : System O hO p hp, ∀ j k : ℕ, ∀ hjk : j < k, ∀ i : Index O,
      Nonempty (SlabTriangulation d j k i) ∧
      (∀ x : d.slab j k i,
        Function.Bijective (FundamentalGroup.map (d.slabInclusion j k i) x)) ∧
      (∀ x : d.newSurface j i,
        Function.Bijective (FundamentalGroup.map (d.earlyBoundaryToSlab hjk i) x)) := by
  obtain ⟨d⟩ := exists_system O hO p hp hSF hno
  exact ⟨d, fun _ _ hjk i => ⟨d.exists_slabTriangulation hjk i,
    d.slab_inclusion_bijective hjk i, d.early_boundary_to_slab_bijective hjk i⟩⟩

end RauzyN4.OriginalFaithfulEndSystem
