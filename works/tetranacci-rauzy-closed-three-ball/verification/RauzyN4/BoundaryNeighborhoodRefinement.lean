import RauzyN4.OriginalBoundaryRootIntersections
import RauzyN4.MaximumNerveRegions
import Mathlib.Topology.TietzeExtension

/-! Open-neighborhood refinement for the twelve unchanged original boundary
faces. The maximum-coordinate nerve region is open for any finite nerve;
no collapse or contractibility of that nerve is assumed. Only the coordinate
map is extended to the whole source. The resulting exact closed cover lives
on its open inverse image, which contains the entire prescribed closed set. -/
noncomputable section
open Set Topology
open scoped Classical
namespace RauzyN4.BoundaryNeighborhood
open BoundaryRootIntersections
universe u
set_option autoImplicit false
set_option maxHeartbeats 6000000

/-- Distance to an actual complete boundary face, with the empty case kept
explicit so that the construction needs no chosen face point. -/
def score (r : Fin 12) (x : BoundarySpace) : ℝ :=
  if h : (boundaryFace r).Nonempty then -Metric.infDist x (boundaryFace r) else -1

theorem score_continuous (r : Fin 12) : Continuous (score r) := by
  change Continuous (fun x =>
    if h : (boundaryFace r).Nonempty then -Metric.infDist x (boundaryFace r) else -1)
  split_ifs
  · exact (Metric.continuous_infDist_pt (boundaryFace r)).neg
  · exact continuous_const

theorem score_nonpos (r : Fin 12) (x : BoundarySpace) : score r x ≤ 0 := by
  unfold score
  split_ifs
  · exact neg_nonpos.mpr Metric.infDist_nonneg
  · norm_num

theorem score_zero (r : Fin 12) (x : BoundarySpace) :
    score r x = 0 ↔ x ∈ boundaryFace r := by
  by_cases h : (boundaryFace r).Nonempty
  · simp only [score, dif_pos h, neg_eq_zero]
    exact ((boundaryFace_isClosed r).mem_iff_infDist_zero h).symm
  · have hx : x ∉ boundaryFace r := fun hx => h ⟨x,hx⟩
    simp [score,h,hx]

theorem score_top (x : BoundarySpace) :
    MaxNerve.top (fun r => score r x) = 0 := by
  apply MaxNerve.top_eq_of_bounds
  · exact fun r => score_nonpos r x
  · obtain ⟨r,hr⟩ := boundaryFace_cover x
    exact ⟨r,(score_zero r x).mpr hr⟩

theorem score_mem (x : BoundarySpace) :
    (fun r => score r x) ∈ MaxNerve.region boundaryRootFaces := by
  let s : Finset (Fin 12) := Finset.univ.filter (fun r => x ∈ boundaryFace r)
  have hs : s.Nonempty := by
    obtain ⟨r,hr⟩ := boundaryFace_cover x
    exact ⟨r,Finset.mem_filter.mpr ⟨Finset.mem_univ r,hr⟩⟩
  have hj : (boundaryJoint s).Nonempty :=
    ⟨x,fun r hr => (Finset.mem_filter.mp hr).2⟩
  refine ⟨s,(boundaryRootFaces_exact s).mpr ⟨hs,hj⟩,?_⟩
  intro r hr
  rw [score_top x]
  have hnot : x ∉ boundaryFace r := by simpa [s] using hr
  exact lt_of_le_of_ne (score_nonpos r x) (by
    intro he
    exact hnot ((score_zero r x).mp he))

/-- The true closed cover on an open neighborhood of the prescribed closed
domain. Every original membership is retained in both directions on A.
`positive` includes all finite joints, not only pairs or maximal masks. -/
structure NeighborhoodRefinement {Y : Type u} [MetricSpace Y]
    (A : Set Y) (f : C(A,BoundarySpace)) where
  U : Set Y
  isOpen : IsOpen U
  contains : A ⊆ U
  piece : Fin 12 → Set U
  closed : ∀ r, IsClosed (piece r)
  covers : (⋃ r, piece r) = univ
  trace : ∀ (a : A) r,
    (⟨a.val,contains a.property⟩ : U) ∈ piece r ↔ f a ∈ boundaryFace r
  positive : ∀ s : Finset (Fin 12),
    (ClosedCarrier.joint piece s).Nonempty →
      (ClosedCarrier.joint boundaryFace s).Nonempty

/-- Extend the score coordinates by ordinary Tietze, and restrict to the
open maximum-nerve region before constructing the closed source cover.
No extension into the nerve region or into the boundary is presupposed. -/
theorem exists_neighborhood_refinement {Y : Type u} [MetricSpace Y]
    (A : Set Y) (hA : IsClosed A) (f : C(A,BoundarySpace)) :
    Nonempty (NeighborhoodRefinement A f) := by
  let W : C(A,Fin 12 → ℝ) := {
    toFun a := fun r => score r (f a)
    continuous_toFun := continuous_pi (fun r => (score_continuous r).comp f.continuous) }
  obtain ⟨g,hg⟩ := W.exists_restrict_eq hA
  let U : Set Y := g ⁻¹' MaxNerve.region boundaryRootFaces
  have hU : IsOpen U := (MaxNerve.region_isOpen boundaryRootFaces).preimage g.continuous
  have hAU : A ⊆ U := by
    intro a ha
    have he : g a = W ⟨a,ha⟩ :=
      congrArg (fun q : C(A,Fin 12 → ℝ) => q ⟨a,ha⟩) hg
    change g a ∈ MaxNerve.region boundaryRootFaces
    rw [he]
    exact score_mem (f ⟨a,ha⟩)
  let P : Fin 12 → Set U :=
    fun r => {y | g y.val r = MaxNerve.top (g y.val)}
  have hP (r : Fin 12) : IsClosed (P r) := isClosed_eq
    ((continuous_apply r).comp (g.continuous.comp continuous_subtype_val))
    (MaxNerve.continuous_top.comp (g.continuous.comp continuous_subtype_val))
  have hcover : (⋃ r, P r) = univ := by
    apply eq_univ_iff_forall.mpr
    intro y
    obtain ⟨r,hr⟩ := MaxNerve.exists_top (g y.val)
    exact mem_iUnion.mpr ⟨r,hr⟩
  refine ⟨⟨U,hU,hAU,P,hP,hcover,?_,?_⟩⟩
  · intro a r
    have he : g a.val = W a :=
      congrArg (fun q : C(A,Fin 12 → ℝ) => q a) hg
    change g a.val r = MaxNerve.top (g a.val) ↔ f a ∈ boundaryFace r
    rw [he]
    change score r (f a) = MaxNerve.top (fun v => score v (f a)) ↔
      f a ∈ boundaryFace r
    rw [score_top (f a)]
    exact score_zero r (f a)
  · intro s hs
    obtain ⟨y,hy⟩ := hs
    have hregion : g y.val ∈ MaxNerve.region boundaryRootFaces := y.property
    obtain ⟨t,ht,hmax⟩ := hregion
    obtain ⟨z,hz⟩ := ((boundaryRootFaces_exact t).mp ht).2
    refine ⟨z,?_⟩
    intro r hr
    apply hz r
    by_contra hnot
    have hlt := hmax r hnot
    have he := hy r hr
    change g y.val r = MaxNerve.top (g y.val) at he
    rw [he] at hlt
    exact lt_irrefl _ hlt

end RauzyN4.BoundaryNeighborhood
