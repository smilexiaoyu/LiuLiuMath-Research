import RauzyN4.OriginalNormalOuterFilledCore
import RauzyN4.OriginalTwoSidedReduction

/-!
Coordinate transport on the SAME original core and the SAME subgroup.
The subgroup in R3 is the literal image under the inverse of the actual
chart-induced fundamental-group isomorphism.  Mapping it forward gives
exactly the original subgroup.  Reindexing the basepoint uses the actual
root homeomorphism and never constructs or chooses another core.
-/

noncomputable section
open Set Topology Classical
open scoped ContinuousMap
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear

namespace RauzyN4.OriginalNormalOuterFilledCore

open SphericalCoreDomains OriginalPLSurfaceCore OriginalSurfaceCoreExhaustion
open OriginalComplementComponents OriginalIncompressibleEndSurfaces
open OriginalRelativeLayerSource OriginalClosedSideGeometry OriginalTwoSidedReduction
open RootNormalSubgroupTransport

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2600000

private theorem normal_range_comp_surjective
    {H G K : Type*} [Group H] [Group G] [Group K]
    (r : H →* G) (hn : Subgroup.normalClosure (Set.range r) = ⊤)
    (f : G →* K) (hf : Function.Surjective f) :
    Subgroup.normalClosure (Set.range (f.comp r)) = ⊤ := by
  change Subgroup.normalClosure (Set.range (f ∘ r)) = ⊤
  rw [Set.range_comp, ← Subgroup.map_normalClosure _ _ hf, hn]
  apply top_unique
  intro y _
  obtain ⟨x, rfl⟩ := hf y
  exact Subgroup.mem_map.mpr ⟨x, by trivial, rfl⟩

variable {O : Set SphereThree} {hO : ControlledDomain O} {p : SphereThree}

def coordinateRootHomeomorph (C : EndSurfaceCore O hO p) (i : Index O) :
    rootCoordinates C i ≃ₜ surface C i :=
  (coordinateChart_open p).isEmbedding.homeomorphImage (rootCoordinates C i)

def coordinateRootMap (C : EndSurfaceCore O hO p) (i : Index O) :
    C(rootCoordinates C i, surface C i) :=
  ⟨coordinateRootHomeomorph C i, (coordinateRootHomeomorph C i).continuous⟩

def coordinateCoreHomeomorph (A : Set R3Coordinates) :
    A ≃ₜ coordinateChart p '' A :=
  (coordinateChart_open p).isEmbedding.homeomorphImage A

def coordinateCoreMap (A : Set R3Coordinates) : C(A, coordinateChart p '' A) :=
  ⟨coordinateCoreHomeomorph A, (coordinateCoreHomeomorph A).continuous⟩

variable {hp : p ∉ O} {n : ℕ} {i : Index O}
  {x : rootCoordinates (sequence O hO p hp n) i}

/-- This is induced by the actual restricted chart, at the coordinate
root point and its exact original image. -/
def Result.coordinateCoreGroupEquiv
    (d : Result O hO p hp n i (coordinateRootMap _ i x)) :
    FundamentalGroup d.core.carrier (Set.inclusion d.whole_root_subset x) ≃*
      FundamentalGroup (coordinateChart p '' d.core.carrier)
        (Set.inclusion d.rootInside (coordinateRootMap _ i x)) :=
  MulEquiv.ofBijective
    (FundamentalGroup.map (coordinateCoreMap d.core.carrier)
      (Set.inclusion d.whole_root_subset x))
    (bijective_fundamentalGroup_map_of_homotopyEquiv_leftInverse
      (coordinateCoreHomeomorph d.core.carrier).symm.toHomotopyEquiv
      (coordinateCoreMap d.core.carrier)
      (fun z => (coordinateCoreHomeomorph d.core.carrier).symm_apply_apply z)
      (Set.inclusion d.whole_root_subset x))

/-- No new subgroup is selected: this homomorphism transports each
element of the already produced original subgroup. -/
def Result.coordinateImageHom
    (d : Result O hO p hp n i (coordinateRootMap _ i x)) :
    d.normalData.subgroup →*
      FundamentalGroup d.core.carrier (Set.inclusion d.whole_root_subset x) :=
  d.coordinateCoreGroupEquiv.symm.toMonoidHom.comp d.normalData.subgroup.subtype

/-- All root and end maps are the literal coordinate inclusions of the
same core.  Normal generation and surjectivity are carried by the actual
chart commutative squares. -/
def Result.coordinateNormalData
    (d : Result O hO p hp n i (coordinateRootMap _ i x)) :
    RootNormalSubgroupTransport.Data d.whole_root_subset d.core.inside x := by
  let C := sequence O hO p hp n
  let s := FundamentalGroup.map (coordinateRootMap C i) x
  have hs : Function.Bijective s :=
    bijective_fundamentalGroup_map_of_homotopyEquiv_leftInverse
      (coordinateRootHomeomorph C i).symm.toHomotopyEquiv
      (coordinateRootMap C i)
      (fun z => (coordinateRootHomeomorph C i).symm_apply_apply z) x
  let e := d.coordinateCoreGroupEquiv
  let j := FundamentalGroup.map (ContinuousMap.inclusion d.whole_root_subset) x
  let jO := FundamentalGroup.map (ContinuousMap.inclusion d.rootInside)
    (coordinateRootMap C i x)
  let q := FundamentalGroup.map (ContinuousMap.inclusion d.core.inside)
    (Set.inclusion d.whole_root_subset x)
  let qO := FundamentalGroup.map
    (ContinuousMap.inclusion (OriginalOuterFilledCore.original_inside C i d.core))
    (Set.inclusion d.rootInside (coordinateRootMap C i x))
  let t := FundamentalGroup.map (toOriginalEnd C i)
    (Set.inclusion (d.whole_root_subset.trans d.core.inside) x)
  have ht : Function.Bijective t := toOriginalEnd_pi1_bijective C hp i _
  have hroot (g : FundamentalGroup (rootCoordinates C i) x) :
      e (j g) = jO (s g) := by
    induction g using Path.Homotopic.Quotient.ind with
    | mk a => rfl
  have hend (g : FundamentalGroup d.core.carrier (Set.inclusion d.whole_root_subset x)) :
      t (q g) = qO (e g) := by
    induction g using Path.Homotopic.Quotient.ind with
    | mk a => rfl
  have hnormal : Subgroup.normalClosure (Set.range (d.normalData.root.comp s)) = ⊤ := by
    have hrange : Set.range (d.normalData.root.comp s) = Set.range d.normalData.root := by
      ext y
      constructor
      · rintro ⟨a, rfl⟩
        exact ⟨s a, rfl⟩
      · rintro ⟨a, rfl⟩
        obtain ⟨a', rfl⟩ := hs.2 a
        exact ⟨a', rfl⟩
    rw [hrange]
    exact d.normalData.normally_generated
  refine {
    subgroup := d.coordinateImageHom.range
    fg := Group.fg_of_surjective d.coordinateImageHom.rangeRestrict_surjective
    root := d.coordinateImageHom.rangeRestrict.comp (d.normalData.root.comp s)
    root_exact := ?_
    normally_generated := normal_range_comp_surjective
      (d.normalData.root.comp s) hnormal
      d.coordinateImageHom.rangeRestrict d.coordinateImageHom.rangeRestrict_surjective
    onto_end := ?_
    root_in_end := (original_closed_side C hp i).root_injective x
  }
  · apply MonoidHom.ext
    intro g
    apply e.injective
    change e (e.symm ((d.normalData.root (s g)).val)) = e (j g)
    rw [e.apply_symm_apply]
    exact (DFunLike.congr_fun d.normalData.root_exact (s g)).trans (hroot g).symm
  · intro z
    obtain ⟨a, ha⟩ := d.normalData.onto_end (t z)
    refine ⟨d.coordinateImageHom.rangeRestrict a, ?_⟩
    apply ht.1
    change t (q (d.coordinateImageHom a)) = t z
    calc
      t (q (d.coordinateImageHom a)) = qO (e (d.coordinateImageHom a)) :=
        hend (d.coordinateImageHom a)
      _ = qO a.val := congrArg qO (e.apply_symm_apply a.val)
      _ = t z := ha

theorem Result.coordinate_subgroup_is_actual_image
    (d : Result O hO p hp n i (coordinateRootMap _ i x)) :
    d.coordinateNormalData.subgroup = d.coordinateImageHom.range := rfl

/-- Mapping the coordinate subgroup forward gives EXACTLY the original
subgroup on this same core, not merely another subgroup mapping onto the
same original end. -/
theorem Result.coordinate_subgroup_chart_exact
    (d : Result O hO p hp n i (coordinateRootMap _ i x)) :
    d.coordinateNormalData.subgroup.map d.coordinateCoreGroupEquiv.toMonoidHom =
      d.normalData.subgroup := by
  rw [d.coordinate_subgroup_is_actual_image]
  ext z
  constructor
  · intro hz
    obtain ⟨y, hy, hyz⟩ := Subgroup.mem_map.mp hz
    obtain ⟨a, rfl⟩ := hy
    rw [← hyz]
    change d.coordinateCoreGroupEquiv (d.coordinateCoreGroupEquiv.symm a.val) ∈ _
    rw [d.coordinateCoreGroupEquiv.apply_symm_apply]
    exact a.property
  · intro hz
    refine Subgroup.mem_map.mpr
      ⟨d.coordinateImageHom ⟨z, hz⟩, ⟨⟨z, hz⟩, rfl⟩, ?_⟩
    exact d.coordinateCoreGroupEquiv.apply_symm_apply z

theorem Result.coordinate_root_triangle
    (d : Result O hO p hp n i (coordinateRootMap _ i x)) :
    d.coordinateNormalData.subgroup.subtype.comp d.coordinateNormalData.root =
      FundamentalGroup.map (ContinuousMap.inclusion d.whole_root_subset) x :=
  d.coordinateNormalData.root_exact

theorem Result.coordinate_end_triangle
    (d : Result O hO p hp n i (coordinateRootMap _ i x)) :
    ((FundamentalGroup.map (ContinuousMap.inclusion d.core.inside)
      (Set.inclusion d.whole_root_subset x)).domRestrict
        d.coordinateNormalData.subgroup).comp d.coordinateNormalData.root =
      FundamentalGroup.map
        (ContinuousMap.inclusion (d.whole_root_subset.trans d.core.inside)) x :=
  d.coordinateNormalData.end_triangle

/-- Every original basepoint has a coordinate preimage.  Dependent
reindexing retains the supplied `d`, hence its core and original subgroup. -/
theorem Result.has_coordinateNormalData
    {b : surface (sequence O hO p hp n) i}
    (d : Result O hO p hp n i b) :
    ∃ x : rootCoordinates (sequence O hO p hp n) i,
      coordinateRootMap (sequence O hO p hp n) i x = b ∧
      Nonempty (RootNormalSubgroupTransport.Data d.whole_root_subset d.core.inside x) := by
  obtain ⟨x, rfl⟩ := (coordinateRootHomeomorph (sequence O hO p hp n) i).surjective b
  exact ⟨x, rfl, ⟨d.coordinateNormalData⟩⟩

end RauzyN4.OriginalNormalOuterFilledCore
