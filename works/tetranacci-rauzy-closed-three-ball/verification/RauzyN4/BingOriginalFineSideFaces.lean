import RauzyN4.BingOriginalBicollarHalf
import DifferentialGeometry.Topology.PiecewiseLinear.LinkDimension
import DifferentialGeometry.Topology.PiecewiseLinear.Mesh

noncomputable section
open Set Metric Topology
open DifferentialGeometry.Topology.PiecewiseLinear
open scoped ContinuousMap

namespace RauzyN4.BingOriginalFineSideFaces
open R148ActualEuclideanBoundarySphere

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2400000

abbrev SourceSpace := Fin 4 → ℝ
abbrev sourceComplex := BingSphereSidePush.standardSphereComplex

/-- The full parameter sphere of a subdivision of the actual tetrahedron boundary. -/
def parameter (R : Geometry.SimplicialComplex ℝ SourceSpace)
    (hR : IsSubdivision R sourceComplex) : R.space ≃ₜ StandardSphere :=
  (Homeomorph.setCongr hR.space_eq).trans BingSphereSidePush.standardSphereComplexHomeomorph

/-- The closed stars associated with any face contain the entire face. -/
theorem face_subset_closedStars (R : Geometry.SimplicialComplex ℝ SourceSpace)
    (s : R.faces) :
    convexHull ℝ (↑s.val : Set SourceSpace) ⊆ ⋃ v ∈ s.val, closedStar R v := by
  intro x hx
  obtain ⟨v, hv⟩ := R.nonempty_of_mem_faces s.property
  exact mem_iUnion₂.mpr ⟨v, hv,
    mem_iUnion₂.mpr ⟨s.val, ⟨s.property, subset_convexHull ℝ _ hv⟩, hx⟩⟩

/-- A singular inward cylinder and an actual finite triangulation of its
parameter sphere. Each closed star union has a single physical ball with
positive clearance for all its pushed vertices. The closed ball of twice
that radius lies in the interior and is pointwise close to the complete
corresponding unpushed face. -/
theorem exists_actual_inner_fine_faces {ε : ℝ} (hε : 0 < ε) :
    ∃ (R : Geometry.SimplicialComplex ℝ SourceSpace) (hR : IsSubdivision R sourceComplex)
      (F : C(StandardSphere, Space3)) (H : C(unitInterval × StandardSphere, Space3))
      (r : ℝ) (p : R.faces → Space3),
      R.faces.Finite ∧ (∀ s ∈ R.faces, s.card ≤ 3) ∧ 0 < r ∧
      (∀ q, H (0, q) = F q) ∧ (∀ q, H (1, q) = boundaryEmbedding q) ∧
      (∀ t q, t < 1 → H (t, q) ∈ euclideanInside) ∧
      (∀ z, dist (H z) (boundaryEmbedding z.2) < ε / 4) ∧
      (∀ s : R.faces, closedBall (p s) r ⊆ euclideanInside) ∧
      (∀ (s : R.faces) (x : R.space), x.val ∈ (⋃ v ∈ s.val, closedStar R v) →
        F (parameter R hR x) ∈ ball (p s) (r / 2)) ∧
      (∀ (s : R.faces) (x : R.space), x.val ∈ convexHull ℝ (↑s.val : Set SourceSpace) →
        ∀ y ∈ closedBall (p s) r, dist y (boundaryEmbedding (parameter R hR x)) < ε) ∧
      (∀ s ∈ R.faces, diam (convexHull ℝ (↑s : Set SourceSpace)) < ε) ∧ r ≤ ε / 4 := by
  classical
  obtain ⟨F, H, hF, _, hH0, hH1, hHU, hHclose⟩ :=
    BingOriginalBicollarHalf.exists_actual_inner_half
      (div_pos hε (by norm_num : (0 : ℝ) < 4))
  obtain ⟨η, hη, hηU⟩ :=
    (isCompact_range F.continuous).exists_thickening_subset_open euclideanInside_isOpen hF
  let r : ℝ := min (η / 2) (ε / 4)
  have hr : 0 < r := lt_min (half_pos hη) (div_pos hε (by norm_num))
  have hrη : r < η := (min_le_left _ _).trans_lt (half_lt_self hη)
  have hrε : r ≤ ε / 4 := min_le_right _ _
  let : Finite sourceComplex.faces :=
    (simplexBoundary_faces_finite (stdVertices 2) (stdVertices_affineIndependent 2)).to_subtype
  let c : sourceComplex.space ≃ₜ StandardSphere :=
    BingSphereSidePush.standardSphereComplexHomeomorph
  let g : C(sourceComplex.space, Space3) := F.comp ⟨c, c.continuous⟩
  let W (q : sourceComplex.space) : Set SourceSpace :=
    Subtype.val '' (ball q (ε / 4) ∩ g ⁻¹' ball (g q) (r / 2))
  have hWopen (q : sourceComplex.space) :
      IsOpen ((Subtype.val : sourceComplex.space → SourceSpace) ⁻¹' W q) := by
    change IsOpen ((Subtype.val : sourceComplex.space → SourceSpace) ⁻¹'
      ((Subtype.val : sourceComplex.space → SourceSpace) ''
        (ball q (ε / 4) ∩ g ⁻¹' ball (g q) (r / 2))))
    rw [Set.preimage_image_eq _ Subtype.val_injective]
    exact isOpen_ball.inter (isOpen_ball.preimage g.continuous)
  have hWcover : sourceComplex.space ⊆ ⋃ q, W q := by
    intro x hx
    let q : sourceComplex.space := ⟨x, hx⟩
    exact mem_iUnion.mpr ⟨q, q, ⟨mem_ball_self (by positivity), mem_ball_self (half_pos hr)⟩,
      rfl⟩
  obtain ⟨R, hR, hRfinite, hstars⟩ :=
    exists_isSubdivision_closedStars_subset_cover sourceComplex W hWopen hWcover
  let : Finite R.faces := hRfinite.to_subtype
  have hRsphere : IsPLSphere 2 R.space := hR.space_eq.symm ▸ isPLSphere_simplexBoundary_std 2
  have hRcard : ∀ s ∈ R.faces, s.card ≤ 3 :=
    fun s hs => card_le_of_isPLSphere R hRsphere hs
  have hrow (s : R.faces) : ∃ q : sourceComplex.space,
      (⋃ v ∈ s.val, closedStar R v) ⊆ W q :=
    hstars s.val s.property
  choose q hq using hrow
  let p : R.faces → Space3 := fun s => g (q s)
  have hrowMem (s : R.faces) (x : SourceSpace)
      (hx : x ∈ ⋃ v ∈ s.val, closedStar R v) :
      ∃ b : sourceComplex.space, dist (b : SourceSpace) (q s : SourceSpace) < ε / 4 ∧
        g b ∈ ball (p s) (r / 2) ∧ (b : SourceSpace) = x := by
    obtain ⟨b, hb, rfl⟩ := hq s hx
    exact ⟨b, hb.1, hb.2, rfl⟩
  have hball (s : R.faces) : closedBall (p s) r ⊆ euclideanInside := by
    intro y hy
    exact hηU (mem_thickening_iff.mpr
      ⟨p s, mem_range_self (c (q s)), (mem_closedBall.mp hy).trans_lt hrη⟩)
  have hstarMem (s : R.faces) (x : R.space)
      (hx : x.val ∈ ⋃ v ∈ s.val, closedStar R v) :
      F (parameter R hR x) ∈ ball (p s) (r / 2) := by
    obtain ⟨b, _, hb, hbx⟩ := hrowMem s x hx
    have heq : b = Homeomorph.setCongr hR.space_eq x := Subtype.ext hbx
    rw [heq] at hb
    exact hb
  refine ⟨R, hR, F, H, r, p, hRfinite, hRcard, hr, hH0, hH1, hHU, hHclose, hball,
    hstarMem, ?_, ?_, hrε⟩
  · intro s x hx y hy
    have hyq := mem_closedBall.mp hy
    have hqx := mem_ball.mp (hstarMem s x (face_subset_closedStars R s hx))
    rw [dist_comm] at hqx
    have hf := hHclose (0, parameter R hR x)
    rw [hH0] at hf
    have h₁ := dist_triangle y (p s) (F (parameter R hR x))
    have h₂ := dist_triangle y (F (parameter R hR x)) (boundaryEmbedding (parameter R hR x))
    linarith
  · intro s hs
    apply lt_of_le_of_lt (b := ε / 2) ?_ (half_lt_self hε)
    refine diam_le_of_forall_dist_le (half_pos hε).le ?_
    intro x hx y hy
    obtain ⟨b, hb, _, rfl⟩ := hrowMem ⟨s, hs⟩ x (face_subset_closedStars R ⟨s, hs⟩ hx)
    obtain ⟨d, hd, _, rfl⟩ := hrowMem ⟨s, hs⟩ y (face_subset_closedStars R ⟨s, hs⟩ hy)
    rw [dist_comm] at hd
    exact (dist_triangle (b : SourceSpace) (q ⟨s, hs⟩) d).trans (by linarith)

end RauzyN4.BingOriginalFineSideFaces
