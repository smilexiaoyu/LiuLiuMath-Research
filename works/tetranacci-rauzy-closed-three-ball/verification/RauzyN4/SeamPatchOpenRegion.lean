import RauzyN4.SeamCleanDiskPatch
import RauzyN4.AnnularDoubleOpenCopy

/-!
Actual open support for clean seam-disk replacement.  The relative
neighborhood of the selected disk inside its seam patch produces an
open cutoff.  The actual open interior of the original copy in its
closed double is then intersected with this cutoff.  Consequently the
support avoids the original boundary and meets the whole seam only
inside the clean patch.  No target collar or open support is assumed.
-/

noncomputable section
open Set Topology Classical Filter
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear

namespace RauzyN4.SeamPatchOpenRegion
open AnnularDoubleModel

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]

def copySet (N : Geometry.SimplicialComplex ℝ E) (A : Set E) :
    Set (double 3 N).space :=
  Subtype.val ⁻¹' (inclusion N '' A)

theorem isClosed_copySet
    (N : Geometry.SimplicialComplex ℝ E) [Finite N.faces]
    {A : Set E} (hA : IsCompact A) (hAN : A ⊆ N.space) :
    IsClosed (copySet N A) :=
  (hA.image_of_continuousOn
    ((inclusion_isPLHomeomorphOn N).isPiecewiseAffineOn.continuousOn.mono hAN)).isClosed.preimage
      continuous_subtype_val

theorem exists_open_cutoff
    {K A R : Set E} (h : ∀ x ∈ R, A ∈ 𝓝[K] x) :
    ∃ U : Set E, IsOpen U ∧ R ⊆ U ∧ U ∩ K ⊆ A := by
  classical
  choose U hU hmem hsub using fun x : R => mem_nhdsWithin.mp (h x x.property)
  refine ⟨⋃ x : R, U x, isOpen_iUnion hU, ?_, ?_⟩
  · intro x hx
    exact mem_iUnion.mpr ⟨⟨x, hx⟩, hmem ⟨x, hx⟩⟩
  · rintro x ⟨hx, hxK⟩
    obtain ⟨y, hxy⟩ := mem_iUnion.mp hx
    exact hsub y ⟨hxy, hxK⟩

theorem exists_actual_region
    (N : Geometry.SimplicialComplex ℝ E) [Finite N.faces]
    (hN : IsCombinatorialManifoldWithBoundary 3 N)
    {K A R : Set E} (hK : IsCompact K) (hKN : K ⊆ N.space)
    (hRgerm : ∀ x ∈ R, A ∈ 𝓝[K] x)
    (hRint : R ⊆ N.space \ (boundaryComplex 3 N).space) :
    ∃ V : Set (double 3 N).space,
      IsOpen V ∧ copySet N R ⊆ V ∧
      V ⊆ copyCarrier N ∧ Disjoint V (boundaryWall N) ∧
      V ∩ copySet N K ⊆ copySet N A := by
  classical
  obtain ⟨U, hU, hRU, hUK⟩ := exists_open_cutoff hRgerm
  let Bad := K \ U
  have hBad : IsCompact Bad := hK.inter_right hU.isClosed_compl
  have hBadN : Bad ⊆ N.space := sdiff_subset.trans hKN
  let V := (copyCarrier N \ boundaryWall N) \ copySet N Bad
  have hV : IsOpen V := (AnnularDoubleOpenCopy.isOpen_copyCarrier_sdiff_boundaryWall N hN).sdiff
    (isClosed_copySet N hBad hBadN)
  have hι := inclusion_isPLHomeomorphOn N
  refine ⟨V, hV, ?_, fun x hx => hx.1.1, ?_, ?_⟩
  · rintro y ⟨x, hxR, hxy⟩
    refine ⟨⟨⟨x, (hRint hxR).1, hxy⟩, ?_⟩, ?_⟩
    · rintro ⟨z, hz, hzy⟩
      have hzx : z = x := hι.bijOn.injOn
        (boundaryComplex_space_subset 3 N hz) (hRint hxR).1 (hzy.trans hxy.symm)
      exact (hRint hxR).2 (hzx ▸ hz)
    · rintro ⟨z, hz, hzy⟩
      have hzx : z = x := hι.bijOn.injOn (hBadN hz) (hRint hxR).1
        (hzy.trans hxy.symm)
      exact hz.2 (hzx.symm ▸ hRU hxR)
  · exact disjoint_left.mpr fun x hx hxb => hx.1.2 hxb
  · rintro y ⟨hyV, x, hxK, hxy⟩
    have hxU : x ∈ U := by
      by_contra hx
      exact hyV.2 ⟨x, ⟨hxK, hx⟩, hxy⟩
    exact ⟨x, hUK ⟨hxU, hxK⟩, hxy⟩

/-- For the selected actual seam patch, strict position away from the
original three-boundary is a consequence of the actual seam boundary
formula.  All remaining support data are then manufactured internally. -/
theorem exists_actual_patch_region
    (N K : Geometry.SimplicialComplex ℝ E) [Finite N.faces] [Finite K.faces]
    (hN : IsCombinatorialManifoldWithBoundary 3 N)
    (hKN : K.space ⊆ N.space)
    (hproper : K.space ∩ (boundaryComplex 3 N).space = (boundaryComplex 2 K).space)
    {Q : Set E} {C : Set (Set E)} (T : SeamCleanDiskPatch.Data K Q C) :
    ∃ V : Set (double 3 N).space,
      IsOpen V ∧ copySet N T.disk ⊆ V ∧
      V ⊆ copyCarrier N ∧ Disjoint V (boundaryWall N) ∧
      V ∩ copySet N K.space ⊆ copySet N T.neighborhood.space := by
  apply exists_actual_region N hN (isPolyhedron_space K).isCompact hKN T.neighborhood_germ
  intro x hx
  refine ⟨hKN (T.disk_interior hx).1, ?_⟩
  intro hxb
  exact (T.disk_interior hx).2 (hproper.subset ⟨(T.disk_interior hx).1, hxb⟩)

end RauzyN4.SeamPatchOpenRegion
