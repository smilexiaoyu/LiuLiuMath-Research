import RauzyN4.WalledAnnularCutTopology
import RauzyN4.AnnularPLSeparatingObstruction
import RauzyN4.AnnularActualClosedCutPi1DescentOfCut
import RauzyN4.LiteralCutPi1Transfer
import RauzyN4.ActualCurveCutBoundaryInjection
import RauzyN4.SurfaceCircleProductNeighborhood

/-!
The actual annular hierarchy step pays its own connectivity and
fundamental-group comparisons.  The original late homology detector
first connects the late cut.  The actual seam bridge connects the
three-dimensional cut.  The actual target cover then rules out a
separating early rim, and actual HNN descent gives the original
inclusion of the same finite early cut into the same finite 3D cut.
-/

noncomputable section
open Set Topology Classical
open scoped ContinuousMap
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear
open DifferentialGeometry.Topology.VanKampen

namespace RauzyN4.WalledAnnularCutPi1

open WalledAnnularCutTopology AnnularPrismClosedCut

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000

local instance : DecidableEq E3 := Classical.decEq _

private theorem map_comp {X Y Z : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    (f : C(X, Y)) (g : C(Y, Z)) (x : X) :
    (FundamentalGroup.map g (f x)).comp (FundamentalGroup.map f x) =
      FundamentalGroup.map (g.comp f) x := by
  apply MonoidHom.ext
  intro p
  change Path.Homotopic.Quotient.map
      (Path.Homotopic.Quotient.map p f) g = Path.Homotopic.Quotient.map p (g.comp f)
  rw [← Path.Homotopic.Quotient.map_comp]

variable {D : WalledSurfaceCobordism.Data} {U : Set E3}
  {f : (Fin 3 → ℝ) × ℝ → E3}
  {C : RelativeAnnulusCutCore.Data D.carrier (f '' Cylinder) U}
  {S : RelativeAnnulusSeam.Coordinates C} {P : ActualCenteredAnnulusProduct.Data S}

structure Invariants (G : WalledAnnularCutGeometry.Data P (1 / 4) (3 / 4)) : Prop where
  early_connected : IsConnected G.earlyCut.remainder.space
  late_connected : IsConnected G.lateCut.remainder.space
  carrier_connected : IsConnected G.cut.remainder.space
  early_bijective : ∀ x : G.earlyCut.remainder.space,
    Function.Bijective (FundamentalGroup.map (ContinuousMap.inclusion G.early_subset) x)
  late_injective : ∀ x : G.lateCut.remainder.space,
    Function.Injective (FundamentalGroup.map (ContinuousMap.inclusion G.late_subset) x)

/-- The hypotheses are the original actual late detector and its
original actual annulus.  Every cut, cover, connectedness proof and
group comparison is produced for the same geometric cut records. -/
theorem actual_invariants
    (G : WalledAnnularCutGeometry.Data P (1 / 4) (3 / 4))
    (T : WalledAnnularCutTopology.Data G)
    (hf : IsPLHomeomorphOn f Cylinder (f '' Cylinder))
    (h0 : S.trace0.space ⊆ D.early.space) (h1 : S.trace1.space ⊆ D.late.space)
    (h0b : Disjoint S.trace0.space (boundaryComplex 2 D.early).space)
    (h1b : Disjoint S.trace1.space (boundaryComplex 2 D.late).space)
    (hbd : IsPreconnected (boundaryComplex 2 D.late).space)
    (hdet : ∀ z : WalledAnnularCutTopology.Circle, Function.Injective (FundamentalGroup.map
      (ActualAnnulusDetectorTransfer.originalLateMap C hf) z))
    {z : WalledAnnularCutTopology.Circle} (q : Path z z)
    (hq : fieldLoopHomologyClass (k := ℚ) (q.map
      ((ContinuousMap.inclusion h1).comp
        (ActualAnnulusHomologyTransfer.originalLateTraceMap C hf S)).continuous) ≠ 0) :
    Invariants G := by
  letI : Finite D.carrier.faces := D.finite_carrier.to_subtype
  letI : Finite D.early.faces := D.finite_early.to_subtype
  letI : Finite D.late.faces := D.finite_late.to_subtype
  letI : Finite P.surface.faces := P.finite_surface.to_subtype
  letI : Finite CircleComplex.faces := circle_finite.to_subtype
  letI : Finite G.earlyCut.remainder.faces := G.earlyCut.finite_remainder.to_subtype
  letI : Finite G.lateCut.remainder.faces := G.lateCut.finite_remainder.to_subtype
  letI : Finite G.cut.remainder.faces := G.cut.finite_remainder.to_subtype
  letI : CompactSpace CircleComplex.space :=
    isCompact_iff_compactSpace.mp (isPolyhedron_space CircleComplex).isCompact
  letI : PathConnectedSpace CircleComplex.space :=
    isPathConnected_iff_pathConnectedSpace.mp circle_sphere.isPathConnected_one
  let κ := parameterHomeomorph P
  let es := earlyProduct P h0
  let el := lateProduct P h1
  let et := targetProduct P
  let inc : C(D.early.space, D.carrier.space) := ContinuousMap.inclusion D.early_subset
  letI : CompactSpace P.surface.space :=
    isCompact_iff_compactSpace.mp (isPolyhedron_space P.surface).isCompact
  letI : PathConnectedSpace unitInterval :=
    isPathConnected_iff_pathConnectedSpace.mp
      ((convex_Icc (0 : ℝ) 1).isPathConnected ⟨0, le_rfl, zero_le_one⟩)
  letI : PathConnectedSpace P.surface.space := κ.surjective.pathConnectedSpace κ.continuous
  obtain ⟨a0⟩ := (inferInstance : Nonempty CircleComplex.space)
  have hlateNonsep : IsPreconnected
      (D.late.space \ ActualAnnulusHomologyTransfer.lateCircle P) := by
    have he : (ContinuousMap.id D.late.space).comp (ContinuousMap.inclusion h1) =
        ContinuousMap.inclusion h1 := by
      apply ContinuousMap.ext
      intro x
      rfl
    have heQ := congrArg (fun m : C(S.trace1.space, D.late.space) =>
      fieldLoopHomologyClass (k := ℚ) (q.map
        (m.comp (ActualAnnulusHomologyTransfer.originalLateTraceMap C hf S)).continuous) ≠ 0) he
    have hqId := Eq.mpr heQ hq
    exact ActualAnnulusHomologyTransfer.new_late_complement_isPreconnected C hf P
      D.late D.late_manifold D.late_orientable D.late_connected.isPreconnected
      hbd h1 h1b (ContinuousMap.id D.late.space) q hqId
  have hlateCore : IsPreconnected (level el (1 / 2))ᶜ := by
    rw [late_midlevel P h1]
    exact preconnected_relative_complement hlateNonsep
  have hlatePath : IsPathConnected G.lateCut.remainder.space :=
    T.lateTopology.remainder_pathConnected_of_nonseparating_core late_product h1 a0 hlateCore
  have htargetConn : IsConnected G.cut.remainder.space :=
    WalledAnnularCutTopology.Data.remainder_connected_of_late_connected
      (G := G) hlatePath.isConnected
  have htargetPath : IsPathConnected G.cut.remainder.space :=
    SimplicialComplex.isPathConnected_geometricSpace G.cut.remainder htargetConn
  letI : PathConnectedSpace G.cut.remainder.space :=
    isPathConnected_iff_pathConnectedSpace.mp htargetPath
  letI : PathConnectedSpace ↥((band et (1 / 4) (3 / 4))ᶜ) :=
    T.remainderHomeomorph.surjective.pathConnectedSpace T.remainderHomeomorph.continuous
  have htargetCut : IsPathConnected (band et (1 / 4) (3 / 4))ᶜ :=
    isPathConnected_iff_pathConnectedSpace.mpr inferInstance
  obtain ⟨cover, hU, _, _⟩ := NonseparatingPrismCover.exists_actual_cover_of_cut_connected
    et (κ (a0, 0)) T.complement_closed htargetCut T.complement_cover T.complement_end_trace
  letI := cover.cover.connectedU
  letI := cover.cover.connectedV
  let pU := PathConnectedSpace.somePath (cover.cover.pointU false) (cover.cover.pointU true)
  let pV := PathConnectedSpace.somePath (cover.cover.pointV false) (cover.cover.pointV true)
  let hJE : earlyCircle P ⊆ D.early.space := (earlyCircle_subset_trace P).trans h0
  have hJbd : Disjoint (earlyCircle P) (boundaryComplex 2 D.early).space :=
    h0b.mono_left (earlyCircle_subset_trace P)
  obtain ⟨c⟩ := SurfaceCircleProductNeighborhood.exists_product_neighborhood
    D.early D.early_manifold D.early_orientable (earlyCircle_sphere P) hJE hJbd
  have htrace := early_product_trace P h0 h1
  have hcomm := early_product_commutes P h0
  let j := AnnularPrismFiberHomotopy.markedLevel κ (0 : unitInterval)
  have hcoretrace : inc ⁻¹' level et (1 / 2) = range (Set.inclusion hJE) := by
    rw [AnnularPrismMapGeometry.preimage_level es et inc j htrace hcomm (1 / 2),
      early_midlevel P h0, Set.range_inclusion]
    rfl
  obtain ⟨xj, hxj⟩ := (earlyCircle_sphere P).nonempty
  let j0 : earlyCircle P := ⟨xj, hxj⟩
  have hearlyNonsep : IsPreconnected (D.early.space \ earlyCircle P) :=
    AnnularPLSeparatingObstruction.isPreconnected_complement_of_actual_core_trace_and_surjectivity_withBoundary
      D.early D.early_manifold D.early_orientable D.early_connected.isPreconnected
      (earlyCircle_sphere P) hJE hJbd c.collar cover.cover pU pV inc
      (level et (1 / 2)) hcoretrace hU.symm.subset j0
      (D.early_bijective (Set.inclusion hJE j0)).2
  have hearlyCore : IsPreconnected (level es (1 / 2))ᶜ := by
    rw [early_midlevel P h0]
    exact preconnected_relative_complement hearlyNonsep
  have hearlyPath : IsPathConnected G.earlyCut.remainder.space :=
    T.earlyTopology.remainder_pathConnected_of_nonseparating_core early_product h0 a0 hearlyCore
  letI : PathConnectedSpace G.earlyCut.remainder.space :=
    isPathConnected_iff_pathConnectedSpace.mp hearlyPath
  letI : PathConnectedSpace T.earlyTopology.cut.remainder.space :=
    isPathConnected_iff_pathConnectedSpace.mp hearlyPath
  letI : PathConnectedSpace ↥((band es (1 / 4) (3 / 4))ᶜ) :=
    (T.earlyTopology.remainderHomeomorph early_product h0).surjective.pathConnectedSpace
      (T.earlyTopology.remainderHomeomorph early_product h0).continuous
  have hearlyCut : IsPathConnected (band es (1 / 4) (3 / 4))ᶜ :=
    isPathConnected_iff_pathConnectedSpace.mpr inferInstance
  have hsurface := (ActualAnnulusDetectorTransfer.new_surface_and_neighborhood_injective C hf P hdet).1
  have hlevel : AnnularPrismBandMaps.levelMap et (⟨1 / 2, by norm_num⟩ : unitInterval) =
      ContinuousMap.inclusion (ActualAnnulusDetectorTransfer.surfaceInN P) := by
    apply ContinuousMap.ext
    intro x
    apply Subtype.ext
    exact P.middle x x.property
  have hmarked : ∀ x : CircleComplex.space, Function.Injective (FundamentalGroup.map
      ((AnnularPrismBandMaps.levelMap et ⟨1 / 2, by norm_num⟩).comp
        (AnnularPrismFiberHomotopy.markedLevel κ (1 : unitInterval))) x) := by
    intro x
    apply Eq.mpr (congrArg (fun k : C(P.surface.space, D.carrier.space) =>
      Function.Injective (FundamentalGroup.map
        (k.comp (AnnularPrismFiberHomotopy.markedLevel κ (1 : unitInterval))) x)) hlevel)
    rw [← map_comp]
    exact (hsurface (AnnularPrismFiberHomotopy.markedLevel κ 1 x)).comp
      (AnnularPrismFiberHomotopy.fundamentalGroup_markedLevel_bijective κ 1 x).1
  have hraw := AnnularActualClosedCutPi1Descent.closed_cut_pi1_bijective_of_actual_products_of_cut_connected
    κ 0 1 ⟨1 / 2, by norm_num⟩ es et a0 inc
    T.earlyTopology.complement_closed hearlyCut
    (T.earlyTopology.complement_cover early_product)
    (T.earlyTopology.complement_end_trace early_product h0)
    T.complement_closed htargetCut T.complement_cover T.complement_end_trace
    htrace hcomm hmarked (D.early_bijective _)
  let hm := AnnularPrismMapGeometry.mapsTo_cut es et inc j htrace hcomm (1 / 4) (3 / 4)
  have hsource : ((↑) : D.early.space → E3) ⁻¹' G.earlyCut.remainder.space =
      (band es (1 / 4) (3 / 4))ᶜ := T.earlyTopology.remainder_preimage early_product h0
  have htarget : ((↑) : D.carrier.space → E3) ⁻¹' G.cut.remainder.space =
      (band et (1 / 4) (3 / 4))ᶜ := T.remainder_preimage
  have hliteral := LiteralCutPi1Transfer.actual_restriction_bijective inc
    G.earlyCut.remainder_subset G.cut.remainder_subset hsource htarget hm hraw
  have hearly : ∀ x : G.earlyCut.remainder.space,
      Function.Bijective (FundamentalGroup.map (ContinuousMap.inclusion G.early_subset) x) := by
    have he : LiteralCutPi1Transfer.actualRestriction inc G.earlyCut.remainder_subset
        (LiteralCutPi1Transfer.mapsTo_actual inc G.earlyCut.remainder_subset hsource htarget hm) =
        ContinuousMap.inclusion G.early_subset := by
      apply ContinuousMap.ext
      intro x
      apply Subtype.ext
      rfl
    exact Eq.mp (congrArg (fun k : C(G.earlyCut.remainder.space, G.cut.remainder.space) =>
      ∀ x : G.earlyCut.remainder.space, Function.Bijective (FundamentalGroup.map k x)) he)
      hliteral
  have hlate : ∀ x : G.lateCut.remainder.space,
      Function.Injective (FundamentalGroup.map (ContinuousMap.inclusion G.late_subset) x) := by
    intro x a b hab
    have hcutinj := ActualCurveCutBoundaryInjection.remainder_injective_of_nonseparating_core
      T.lateTopology late_product h1 circle_sphere a0 hlateCore x
    let old : C(G.lateCut.remainder.space, D.late.space) :=
      ActualCurveCutBoundaryInjection.remainderInclusion T.lateTopology
    let oldN : C(D.late.space, D.carrier.space) := ContinuousMap.inclusion D.late_subset
    let newN : C(G.cut.remainder.space, D.carrier.space) := ContinuousMap.inclusion G.cut.remainder_subset
    let new : C(G.lateCut.remainder.space, G.cut.remainder.space) := ContinuousMap.inclusion G.late_subset
    have hcomp : Function.Injective (FundamentalGroup.map (oldN.comp old) x) := by
      rw [← map_comp]
      exact (D.late_injective (old x)).comp hcutinj
    have he : oldN.comp old = newN.comp new := by
      apply ContinuousMap.ext
      intro y
      rfl
    have hnewcomp := Eq.mp (congrArg (fun k : C(G.lateCut.remainder.space, D.carrier.space) =>
      Function.Injective (FundamentalGroup.map k x)) he) hcomp
    rw [← map_comp] at hnewcomp
    exact hnewcomp (congrArg (FundamentalGroup.map newN (new x)) hab)
  exact {
    early_connected := hearlyPath.isConnected
    late_connected := hlatePath.isConnected
    carrier_connected := htargetConn
    early_bijective := hearly
    late_injective := hlate }

end RauzyN4.WalledAnnularCutPi1
