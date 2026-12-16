import RauzyN4.R148ExactCellSideAccess
import RauzyN4.R148BoundarySideCrosscuts
import RauzyN4.R148PointSeparatingSubdivision

/-!
Actual crosscuts at any two specified distinct points of an original Cell
circle.  Exact access at each specified point is joined through the actual
inside.  Existing arc extraction preserves the endpoints and the entire
allowed carrier; every nonendpoint parameter is forced into the inside.

The existing crosscut partition constructs both actual Jordan children.
The final BinarySplit retains the ordered specified endpoints literally.
No supplied crosscut, access certificate, chart, disk, or mesh is an input.
-/
noncomputable section
open Set Topology
open DifferentialGeometry.Topology
namespace RauzyN4.R148PrescribedEndpointCrosscuts
open R148FiniteJordanProtection R148CellBridges R148ProtectedJordanSubdivision
open R148ExactCellSideAccess R148BoundarySideCrosscuts
open R148PointSeparatingSubdivision
set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000
set_option maxRecDepth 4000

/-- A genuine whole embedded crosscut at the two prescribed original circle
points.  All other parameters lie strictly in the actual parent inside. -/
theorem exists_prescribed_endpoint_crosscut (P : Cell) (a b : BoundarySpace)
    (ha : a ∈ range P.circle) (hb : b ∈ range P.circle) (hab : a ≠ b) :
    ∃ η : Path a b, IsClosedEmbedding η ∧ range η ⊆ P.closed ∧
      (∀ t : unitInterval, t ≠ 0 → t ≠ 1 → η t ∈ P.inside) ∧
      range η ∩ range P.circle = {a,b} := by
  obtain ⟨x,hx,α,_,_,hαI,_⟩ :=
    exists_inside_access_arc P a ha univ isOpen_univ (mem_univ a)
  obtain ⟨y,hy,β,_,_,hβI,_⟩ :=
    exists_inside_access_arc P b hb univ isOpen_univ (mem_univ b)
  have hjoin : JoinedIn P.inside x y := P.inside_pathConnected.joinedIn x hx y hy
  let μ : Path x y := hjoin.somePath
  let γ : Path a b := α.trans (μ.trans β.symm)
  have hγ : range γ ⊆ P.inside ∪ {a,b} := by
    change range (α.trans (μ.trans β.symm)) ⊆ P.inside ∪ {a,b}
    rw [Path.trans_range,Path.trans_range,Path.symm_range]
    rintro z (hz | hz | hz)
    · obtain ⟨t,rfl⟩ := hz
      by_cases ht : t = 0
      · exact Or.inr (Or.inl (ht ▸ α.source))
      · exact Or.inl (hαI t ht)
    · obtain ⟨t,rfl⟩ := hz
      exact Or.inl (hjoin.somePath_mem t)
    · obtain ⟨t,rfl⟩ := hz
      by_cases ht : t = 0
      · exact Or.inr (Or.inr (ht ▸ β.source))
      · exact Or.inl (hβI t ht)
  obtain ⟨η,hη,hsub,hint⟩ := extract_crosscut P.inside γ hab hγ
  have hwhole : range η ⊆ P.closed := by
    intro z hz
    rcases hγ (hsub hz) with hi | he | he
    · exact subset_closure hi
    · rw [he]
      exact circle_subset_closed P ha
    · rw [he]
      exact circle_subset_closed P hb
  refine ⟨η,hη,hwhole,hint,?_⟩
  ext z
  constructor
  · rintro ⟨⟨t,rfl⟩,hc⟩
    by_cases h0 : t = 0
    · exact Or.inl (h0 ▸ η.source)
    by_cases h1 : t = 1
    · exact Or.inr (h1 ▸ η.target)
    exact False.elim ((P.sides_cover.subset (Or.inl (hint t h0 h1))) hc)
  · rintro (rfl | rfl)
    · exact ⟨⟨0,η.source⟩,ha⟩
    · exact ⟨⟨1,η.target⟩,hb⟩

/-- Both complete children are constructed by the existing actual crosscut
partition.  The literal endpoint fields have the specified order a,b. -/
theorem exists_prescribed_endpoint_split (P : Cell) (a b : BoundarySpace)
    (ha : a ∈ range P.circle) (hb : b ∈ range P.circle) (hab : a ≠ b) :
    ∃ S : BinarySplit P, S.a = a ∧ S.b = b := by
  obtain ⟨η,hη,hwhole,hint,hmeet⟩ :=
    exists_prescribed_endpoint_crosscut P a b ha hb hab
  obtain ⟨S,hS⟩ := binarySplit_of_crosscut P a b ha hb hab η hη hwhole hmeet
  let R : BinarySplit P := {
    left := S.left
    right := S.right
    a := a
    b := b
    distinct := hab
    cut := η
    embedded := hη
    carrier_in := hwhole
    interior_in := hint
    parent_meet := hmeet
    child_disjoint := S.child_disjoint
    left_in := S.left_in
    right_in := S.right_in
    residual := by simpa only [hS] using S.residual
    closure_union := S.closure_union
    closure_meet := by simpa only [hS] using S.closure_meet
    circle_union := by simpa only [hS] using S.circle_union
    circle_meet := by simpa only [hS] using S.circle_meet }
  exact ⟨R,rfl,rfl⟩

end RauzyN4.R148PrescribedEndpointCrosscuts
