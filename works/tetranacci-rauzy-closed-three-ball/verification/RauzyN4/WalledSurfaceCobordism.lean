import RauzyN4.SurfaceNullCircleDisk
import RauzyN4.AnnularPrismBandMaps
import RauzyN4.ActualDiskWallProduct

/-!
The actual data retained throughout the surface-cut hierarchy.  The
three-dimensional carrier, both finite horizontal faces, and the
entire prescribed side-wall map remain literal sets and maps.  The
disk base case is proved internally from the actual early inclusion
and the whole specified wall.
-/

noncomputable section
open Set Topology Classical
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear

namespace RauzyN4.WalledSurfaceCobordism

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2600000

abbrev E3 := EuclideanSpace ℝ (Fin 3)
local instance : DecidableEq E3 := Classical.decEq _

structure Data where
  carrier : Geometry.SimplicialComplex ℝ E3
  early : Geometry.SimplicialComplex ℝ E3
  late : Geometry.SimplicialComplex ℝ E3
  finite_carrier : carrier.faces.Finite
  finite_early : early.faces.Finite
  finite_late : late.faces.Finite
  manifold : IsCombinatorialManifoldWithBoundary 3 carrier
  connected : IsConnected carrier.space
  early_manifold : IsCombinatorialManifoldWithBoundary 2 early
  late_manifold : IsCombinatorialManifoldWithBoundary 2 late
  early_orientable : letI : Finite early.faces := finite_early.to_subtype
    IsOrientable 2 early
  late_orientable : letI : Finite late.faces := finite_late.to_subtype
    IsOrientable 2 late
  early_connected : IsConnected early.space
  late_connected : IsConnected late.space
  early_subset : early.space ⊆ carrier.space
  late_subset : late.space ⊆ carrier.space
  disjoint_faces : Disjoint early.space late.space
  walls : Set E3
  wall : E3 × ℝ → E3
  wall_product : IsPLHomeomorphOn wall
    ((boundaryComplex 2 early).space ×ˢ Icc (0 : ℝ) 1) walls
  wall_zero : ∀ x ∈ (boundaryComplex 2 early).space, wall (x, 0) = x
  wall_one : wall '' ((boundaryComplex 2 early).space ×ˢ {(1 : ℝ)}) =
    (boundaryComplex 2 late).space
  wall_early : walls ∩ early.space = (boundaryComplex 2 early).space
  wall_late : walls ∩ late.space = (boundaryComplex 2 late).space
  boundary_cover : (early.space ∪ late.space) ∪ walls = (boundaryComplex 3 carrier).space
  early_bijective : ∀ x : early.space,
    Function.Bijective (FundamentalGroup.map (ContinuousMap.inclusion early_subset) x)
  late_injective : ∀ x : late.space,
    Function.Injective (FundamentalGroup.map (ContinuousMap.inclusion late_subset) x)
  fillings : ∀ S : Set E3, IsPLSphere 2 S → S ⊆ interior carrier.space →
    ∃ B : Set E3, IsPLBall 3 B ∧ frontier B = S ∧ B ⊆ interior carrier.space
  late_admissible : (boundaryComplex 2 late).space.Nonempty ∨
    (letI : Finite late.faces := finite_late.to_subtype; eulerChar late ≠ 2)

namespace Data

variable (D : Data)

def HasMarkedProduct : Prop := ∃ F : E3 × ℝ → E3,
  IsPLHomeomorphOn F (D.early.space ×ˢ Icc (0 : ℝ) 1) D.carrier.space ∧
  (∀ x ∈ D.early.space, F (x, 0) = x) ∧
  F '' (D.early.space ×ˢ {(1 : ℝ)}) = D.late.space ∧
  EqOn F D.wall ((boundaryComplex 2 D.early).space ×ˢ Icc (0 : ℝ) 1)

def lateEuler : ℤ :=
  letI : Finite D.late.faces := D.finite_late.to_subtype
  eulerChar D.late

def complexity : ℕ := (2 - D.lateEuler).toNat

/-- Each macro step ends with a proper-arc cut and hence with nonempty
late boundary.  Its increase of Euler characteristic gives strict
descent of one natural number, including the initially closed case. -/
theorem complexity_lt_of_euler_step (T : Data)
    (hbd : (boundaryComplex 2 T.late).space.Nonempty)
    (hχ : T.lateEuler = D.lateEuler + 1) : T.complexity < D.complexity := by
  letI : Finite T.late.faces := T.finite_late.to_subtype
  have hbound : T.lateEuler ≤ 1 := by
    change eulerChar T.late ≤ 1
    rw [SurfaceBoundaryEuler.eulerChar_eq_one_sub_bettiOne_of_nonempty_boundary
      T.late T.late_manifold T.late_connected hbd]
    omega
  dsimp only [complexity]
  omega

theorem wall_subset : D.walls ⊆ D.carrier.space :=
  subset_union_right.trans (D.boundary_cover.subset.trans
    (boundaryComplex_space_subset 3 D.carrier))

theorem early_boundary : D.early.space ⊆ (boundaryComplex 3 D.carrier).space :=
  subset_union_left.trans (subset_union_left.trans D.boundary_cover.subset)

theorem late_boundary : D.late.space ⊆ (boundaryComplex 3 D.carrier).space :=
  subset_union_right.trans (subset_union_left.trans D.boundary_cover.subset)

theorem top_wall_parameter : IsPLHomeomorphOn
    (fun x : E3 => D.wall (x, 1)) (boundaryComplex 2 D.early).space
      (boundaryComplex 2 D.late).space := by
  letI : Finite D.early.faces := D.finite_early.to_subtype
  letI : Finite (boundaryComplex 2 D.early).faces :=
    (boundaryComplex_faces_finite 2 D.early).to_subtype
  have hpoly := isPolyhedron_space (boundaryComplex 2 D.early)
  have h := (hpoly.isPLHomeomorphOn_prod_const (1 : ℝ)).trans
    (D.wall_product.restrict (hpoly.prod (isHPolytope_singleton (1 : ℝ)).isPolyhedron)
      (show (boundaryComplex 2 D.early).space ×ˢ {(1 : ℝ)} ⊆
          (boundaryComplex 2 D.early).space ×ˢ Icc (0 : ℝ) 1 from
        fun p hp => ⟨hp.1, (show p.2 = 1 from hp.2).symm ▸ ⟨zero_le_one, le_rfl⟩⟩))
  change IsPLHomeomorphOn (fun x : E3 => D.wall (x, 1))
    (boundaryComplex 2 D.early).space
      (D.wall '' ((boundaryComplex 2 D.early).space ×ˢ {(1 : ℝ)})) at h
  rwa [D.wall_one] at h

private theorem map_comp {S T U : Type*}
    [TopologicalSpace S] [TopologicalSpace T] [TopologicalSpace U]
    (f : C(S, T)) (g : C(T, U)) (x : S) :
    (FundamentalGroup.map g (f x)).comp (FundamentalGroup.map f x) =
      FundamentalGroup.map (g.comp f) x := by
  apply MonoidHom.ext
  intro p
  change Path.Homotopic.Quotient.map
      (Path.Homotopic.Quotient.map p f) g = Path.Homotopic.Quotient.map p (g.comp f)
  rw [← Path.Homotopic.Quotient.map_comp]

/-- The full wall transfers the late boundary's disk filling to the
early boundary.  Actual early incompressibility then forces the entire
early surface to be a disk. -/
theorem early_disk_of_late_disk (hB : IsPLBall 2 D.late.space) :
    IsPLBall 2 D.early.space := by
  letI : Finite D.early.faces := D.finite_early.to_subtype
  letI : Finite D.late.faces := D.finite_late.to_subtype
  let J := (boundaryComplex 2 D.early).space
  have hJ : IsPLSphere 1 J :=
    (isPLSphere_boundaryComplex_space_of_isPLBall D.late hB).of_isPLHomeomorphOn
      D.top_wall_parameter.symm
  let a : C(J, D.early.space) := ContinuousMap.inclusion
    (boundaryComplex_space_subset 2 D.early)
  let ea : C(D.early.space, D.carrier.space) := ContinuousMap.inclusion D.early_subset
  let eb : C(D.late.space, D.carrier.space) := ContinuousMap.inclusion D.late_subset
  let t : C(J, D.late.space) :=
    ⟨fun x => ⟨D.wall (x, 1), boundaryComplex_space_subset 2 D.late
        (D.top_wall_parameter.bijOn.mapsTo x.property)⟩,
      D.top_wall_parameter.isPiecewiseAffineOn.continuousOn.domRestrict.subtype_mk _⟩
  have H : (ea.comp a).Homotopy (eb.comp t) := {
    toFun := fun q => ⟨D.wall (q.2.val, q.1.val),
      D.wall_subset (D.wall_product.bijOn.mapsTo ⟨q.2.property, q.1.property⟩)⟩
    continuous_toFun := (D.wall_product.isPiecewiseAffineOn.continuousOn.comp_continuous
      ((continuous_subtype_val.comp continuous_snd).prodMk
        (continuous_subtype_val.comp continuous_fst))
      (fun q => ⟨q.2.property, q.1.property⟩)).subtype_mk _
    map_zero_left := fun x => Subtype.ext (D.wall_zero x x.property)
    map_one_left := fun _ => rfl }
  obtain ⟨x, hx⟩ := hJ.nonempty
  let j : J := ⟨x, hx⟩
  apply SurfaceBoundaryInjection.isPLBall_of_boundary_circle_not_injective
    D.early D.early_manifold D.early_orientable D.early_connected hJ (Subset.refl _) j
  intro hi
  have ha : Function.Injective (FundamentalGroup.map a j) := hi
  have hea : Function.Injective (FundamentalGroup.map (ea.comp a) j) := by
    rw [← map_comp]
    exact (D.early_bijective (a j)).1.comp ha
  have hbt := AnnularPrismBandMaps.map_injective_of_homotopy H.symm j hea
  rw [← map_comp] at hbt
  letI : SimplyConnectedSpace D.late.space := hB.simplyConnectedSpace
  obtain ⟨p, hp⟩ := SurfaceNullCircleDisk.exists_nontrivial_loop_of_circle hJ j
  have hq : FundamentalGroup.map t j (Path.Homotopic.Quotient.mk p) =
      FundamentalGroup.map t j (Path.Homotopic.Quotient.refl j) := Subsingleton.elim _ _
  have hq' := congrArg (FundamentalGroup.map eb (t j)) hq
  exact hp (Path.Homotopic.Quotient.eq.mp (hbt hq'))

/-- The genuine terminal case for the hierarchy, with the whole old
wall fixed pointwise as a parameterized map. -/
theorem markedProduct_of_late_disk (hB : IsPLBall 2 D.late.space) :
    D.HasMarkedProduct := by
  letI : Finite D.carrier.faces := D.finite_carrier.to_subtype
  letI : Finite D.early.faces := D.finite_early.to_subtype
  letI : Finite D.late.faces := D.finite_late.to_subtype
  exact ActualDiskWallProduct.exists_product_preserving_wall
    D.carrier D.early D.late D.manifold (D.early_disk_of_late_disk hB) hB
    D.disjoint_faces D.wall D.wall_product D.wall_zero D.wall_one
    D.wall_early D.wall_late D.boundary_cover

end Data
end RauzyN4.WalledSurfaceCobordism
