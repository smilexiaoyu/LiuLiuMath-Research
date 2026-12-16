import RauzyN4.SurfaceNullCircleDisk
import DifferentialGeometry.Topology.PiecewiseLinear.Exhaustion
import DifferentialGeometry.Topology.PiecewiseLinear.SubcomplexNhdsWithin
import DifferentialGeometry.Topology.PiecewiseLinear.ComponentComplex
import DifferentialGeometry.Topology.PiecewiseLinear.BoundaryFaces
import DifferentialGeometry.Topology.PiecewiseLinear.Orientation
import DifferentialGeometry.Topology.Homotopy.FreeLoopNullhomotopy
import Mathlib.Tactic

/-!
New source, not a byte reconstruction of the earlier open-sphere helper.
A whole nullhomotopy is placed in a finite relative surface neighborhood.
Its connected image selects one actual connected subcomplex. Boundary
avoidance uses intrinsic boundary complexes, never the ambient frontier
of a two-dimensional surface in three-space.
-/

noncomputable section
open Set Topology
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear
open scoped ContinuousMap

namespace RauzyN4.BingOpenSphereIntrinsicDisk

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 6000000

private abbrev E := EuclideanSpace ℝ (Fin 3)
private abbrev inc {A B : Set E} (h : A ⊆ B) : C(↥A, ↥B) :=
  ⟨Set.inclusion h, continuous_inclusion h⟩

/-- An actual simple circle which is null in an open part of a PL sphere
bounds a complete embedded PL disk in that same open part. -/
theorem exists_PL_disk_in_open_sphere_of_nullhomotopic
    {S O J : Set E} (hS : IsPLSphere 2 S) (hO : IsOpen O)
    (hJ : IsPLSphere 1 J) (hJsub : J ⊆ S ∩ O)
    (hnull : (inc hJsub).Nullhomotopic) :
    ∃ (D : Set E) (q : (Fin 3 → ℝ) → E),
      IsPLHomeomorphOn q (stdSimplex ℝ (Fin 3)) D ∧
      D ⊆ S ∩ O ∧ q '' stdSimplexBoundary 2 = J := by
  classical
  letI : DecidableEq E := Classical.decEq E
  obtain ⟨y, ⟨H⟩⟩ := hnull
  letI : CompactSpace J := isCompact_iff_compactSpace.mp hJ.isPolyhedron.isCompact
  letI : PreconnectedSpace J :=
    isPreconnected_iff_preconnectedSpace.mp hJ.isConnected.isPreconnected
  let f : C(unitInterval × J, E) :=
    ⟨fun z => (H z : E), continuous_subtype_val.comp H.continuous⟩
  let C : Set E := range f
  have hCc : IsCompact C := isCompact_range f.continuous
  have hCconn : IsPreconnected C := isPreconnected_range f.continuous
  have hCS : C ⊆ S := by
    rintro x ⟨z, rfl⟩
    exact (H z).property.1
  have hCO : C ⊆ O := by
    rintro x ⟨z, rfl⟩
    exact (H z).property.2
  have hJC : J ⊆ C := by
    intro x hx
    refine ⟨(0, (⟨x, hx⟩ : J)), ?_⟩
    exact congrArg Subtype.val (H.apply_zero ⟨x, hx⟩)
  obtain ⟨x₀, hx₀⟩ := hJ.nonempty
  have hyC : (y : E) ∈ C := by
    refine ⟨(1, (⟨x₀, hx₀⟩ : J)), ?_⟩
    exact congrArg Subtype.val (H.apply_one ⟨x₀, hx₀⟩)
  obtain ⟨K, hKfin, hKspace⟩ := hS.isPolyhedron.exists_simplicialComplex
  letI : Finite K.faces := hKfin.to_subtype
  have hKsphere : IsPLSphere 2 K.space := hKspace.symm ▸ hS
  have hK : IsCombinatorialManifold 2 K := hKsphere.isCombinatorialManifold
  have hKw : IsCombinatorialManifoldWithBoundary 2 K :=
    hK.isCombinatorialManifoldWithBoundary
  have hKor : IsOrientable 2 K := isOrientable_of_isPLSphere hKsphere
  have hCK : C ⊆ K.space := hCS.trans hKspace.symm.subset
  obtain ⟨K', L, hK'K, hK'fin, hLK', hL, hLO, hnhds⟩ :=
    hKw.exists_isSubdivision_neighborhood hCc hCK hO hCO
  letI : Finite K'.faces := hK'fin.to_subtype
  have hLfin : L.faces.Finite := hK'fin.subset hLK'
  letI : Finite L.faces := hLfin.to_subtype
  have hLK : L.space ⊆ K.space :=
    (space_mono_of_faces_subset hLK').trans hK'K.space_eq.subset
  have hCL : C ⊆ L.space := by
    intro x hx
    obtain ⟨V, hV, hxV, hVL⟩ := mem_nhdsWithin.mp (hnhds x hx)
    exact hVL ⟨hxV, hCK hx⟩
  have hLor : IsOrientable 2 L :=
    (hKor.subdivision hKw hK'K).of_le K' L hLK'
      (hKw.of_isSubdivision hK'K) hL
  let M := restrict L (connectedComponentIn L.space x₀)
  have hMspace : M.space = connectedComponentIn L.space x₀ :=
    restrict_connectedComponentIn_space L x₀
  letI : Finite M.faces := (restrict_faces_finite L _).to_subtype
  have hM : IsCombinatorialManifoldWithBoundary 2 M :=
    hL.restrict_connectedComponentIn x₀
  have hML : M.space ⊆ L.space :=
    space_mono_of_faces_subset (restrict_faces_subset L _)
  have hCM : C ⊆ M.space := by
    rw [hMspace]
    exact hCconn.subset_connectedComponentIn (hJC hx₀) hCL
  have hMc : IsPreconnected M.space := by
    rw [hMspace]
    exact isPreconnected_connectedComponentIn
  have hMor : IsOrientable 2 M :=
    hLor.of_le L M (restrict_faces_subset L _) hL hM
  have hJL : J ⊆ L.space := hJC.trans hCL
  have hJM : J ⊆ M.space := hJC.trans hCM
  have hJBdL : Disjoint J (boundaryComplex 2 L).space := by
    apply disjoint_left.mpr
    intro x hxJ hxBd
    have hxK : x ∈ (boundaryComplex 2 K).space :=
      (mem_boundaryComplex_space_iff_of_space_mem_nhdsWithin K L hKw hL hLK
        (hJL hxJ) (hnhds x (hJC hxJ))).mp hxBd
    obtain ⟨s, hs, _⟩ := (boundaryComplex 2 K).mem_space_iff.mp hxK
    rw [hK.boundaryComplex_faces_eq_empty K] at hs
    exact hs.elim
  have hJBdM : Disjoint J (boundaryComplex 2 M).space := by
    apply disjoint_left.mpr
    intro x hxJ hxBd
    change x ∈ (boundaryComplex 2 (restrict L (connectedComponentIn L.space x₀))).space at hxBd
    rw [boundaryComplex_space_restrict_connectedComponentIn] at hxBd
    exact disjoint_left.mp hJBdL hxJ hxBd.1
  let yM : M.space := ⟨y, hCM hyC⟩
  let HM : (inc hJM).Homotopy (ContinuousMap.const J yM) :=
    { toFun := fun z => ⟨H z, hCM (mem_range_self z)⟩
      continuous_toFun := f.continuous.subtype_mk _
      map_zero_left := fun z => Subtype.ext
        (congrArg (Subtype.val : ↥(S ∩ O) → E) (H.apply_zero z))
      map_one_left := fun z => Subtype.ext
        (congrArg (Subtype.val : ↥(S ∩ O) → E) (H.apply_one z)) }
  have hnullM : (inc hJM).Nullhomotopic := ⟨yM, ⟨HM⟩⟩
  have hloops (x : J) (p : Path x x) :
      (p.map (continuous_inclusion hJM)).Homotopic (Path.refl (Set.inclusion hJM x)) := by
    have hn := hnullM.comp_left (pathToCircle p)
    rw [← pathToCircle_natural (inc hJM) x p] at hn
    exact (pathToCircle_nullhomotopic_iff _).mp hn
  obtain ⟨D, q, hq, hDM, hqJ, _hDboundary⟩ :=
    SurfaceNullCircleDisk.exists_disk_of_circle_loops_null
      M hM hMor hMc hJ hJM hJBdM hloops
  exact ⟨D, q, hq,
    fun x hx => ⟨hKspace.subset (hLK (hML (hDM hx))), hLO (hML (hDM hx))⟩,
    hqJ⟩

end RauzyN4.BingOpenSphereIntrinsicDisk
