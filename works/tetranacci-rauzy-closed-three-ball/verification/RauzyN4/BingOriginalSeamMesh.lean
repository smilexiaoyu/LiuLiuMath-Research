import RauzyN4.BingOriginalGlobalSeam

noncomputable section

open Set Metric Topology
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear
open scoped ContinuousMap

namespace RauzyN4.BingOriginalSeamMesh
open BingOriginalSphereRetraction BingOriginalSeparatingStage BingOriginalFineSideFaces
open BingActualSphereSimplicialMap BingR148PullbackFaces BingOriginalTargetSeam
open BingEssentialSeamComponent BingWholeSurfaceLevel BingWholeSeamSides
open BingSeamMacroscopic BingOriginalLabelDegree BingOriginalGlobalSeam R148ActualEuclideanBoundarySphere

/-- Physical distances on every closed simplex of this particular target triangulation. -/
def PhysicalMesh (A : AdjacentFaces) (μ : ℝ) : Prop :=
  ∀ (u : A.R.faces) (x y : A.R.space),
    x.val ∈ convexHull ℝ (u.val : Set SourceSpace) →
    y.val ∈ convexHull ℝ (u.val : Set SourceSpace) →
    dist (e (parameter A.R A.subdivision x)) (e (parameter A.R A.subdivision y)) < μ

/-- On an already fixed separating sphere, choose a single fine target and a single
simplicial map, and select the global seam of that very map. -/
theorem fixed_stage_with_mesh :
    ∃ κ > 0, ∀ {a : E} {δ ε μ : ℝ} (s : SeparatingStage a δ), 0 < δ → 2*δ < ε →
      16*δ ≤ infDist a (range e) → 16*δ ≤ κ → 0 < μ →
      ∃ w : GlobalSeam a ε κ, w.δ = δ ∧ HEq w.s s ∧ w.s.P = s.P ∧ PhysicalMesh w.A μ := by
  obtain ⟨κ,hκ,scale_bound⟩ := exists_macroscopic_scale
  refine ⟨κ,hκ,?_⟩
  intro a δ ε μ s hδ hδε hanchor hscale hμ
  obtain ⟨A,_,hphysical⟩ := exists_adjacent_faces (lt_min hδ hμ)
  have mesh : PhysicalMesh A μ := fun u x y hx hy =>
    (hphysical u x y hx hy).trans_le (min_le_right _ _)
  obtain ⟨D⟩ := exists_approximation s.toStage A s.toStage.label
  have hom (t : unitInterval) (x : s.P.space) :
      dist (e (D.comparison (t,x))) (s.toStage.retract ⟨x.val,s.sphere_subset x.property⟩) < δ :=
    (D.comparison_near hphysical t x).trans_le (min_le_left _ _)
  have qnear (x : s.P.space) : dist (e (D.q x)) x.val < 2*δ := by
    have herr : dist (e (D.q x)) (e (s.toStage.label x)) < δ := by
      simpa only [ContinuousMap.Homotopy.apply_one,Stage.retract_on_sphere] using hom 1 x
    exact (dist_triangle _ (e (s.toStage.label x)) _).trans_lt
      (by linarith [s.toStage.label_small x])
  obtain ⟨T⟩ := exists_seam A
  have hr := regular_of_target D heightCoordinate T.t T.regular
  obtain ⟨C,hfin,hdis,hcir,hfull⟩ := exists_seam_family D heightCoordinate T.t hr
  have heq : (Subtype.val : s.P.space → E) '' {x : s.P.space | height A (D.q x) = T.t} = ⋃₀ C := by
    rw [← hfull]
    ext z
    constructor
    · rintro ⟨x,hx,rfl⟩
      exact ⟨x.property,(height_q D x).symm.trans hx⟩
    · rintro ⟨hz,hx⟩
      exact ⟨⟨z,hz⟩,(height_q D ⟨z,hz⟩).trans hx,rfl⟩
  have poles := poles_separated T
  obtain ⟨J,hJ,⟨W⟩⟩ := exists_essential_component D.q (height A) T.t (pole A 1) (pole A 0)
    (poles.1.trans T.l_lt) (T.t_lt.trans poles.2) (finite_not_nullhomotopic s D)
    (levelChart T) C hfin hdis hcir heq
  have mr := scale_bound A ⟨T.t,seam_in_window T⟩ J
    (fun u : J => D.q (Set.inclusion W.subset_source u)) (2*δ)
    W.range_eq (by positivity) (by linarith : 2*δ ≤ κ/4)
    (fun u => (qnear (Set.inclusion W.subset_source u)).le)
  let w : GlobalSeam a ε κ :=
    ⟨δ,hδ,hδε,hanchor,hscale,s,A,D,T,hom,qnear,C,hfin,hdis,hcir,hfull,J,hJ,W,
      fun η hη => exists_signed_collar_of_member D heightCoordinate T.t hr C hfin hdis hcir hfull J hJ η hη,
      mr.1,mr.2⟩
  exact ⟨w,rfl,HEq.rfl,rfl,mesh⟩

/-- The physical mesh tolerance may be prescribed independently of the approximation tolerance. -/
theorem original_global_seams_with_mesh :
    ∃ κ > 0, ∀ a ∈ euclideanInside, ∀ ε μ : ℝ, 0 < ε → 0 < μ →
      ∃ w : GlobalSeam a ε κ, PhysicalMesh w.A μ := by
  obtain ⟨κ,hκ,assemble⟩ := fixed_stage_with_mesh
  refine ⟨κ,hκ,?_⟩
  intro a ha ε μ hε hμ
  let d := infDist a (range e)
  have hd : 0 < d := (anchor_gap ha).1
  let δ := min (min (ε/4) (κ/16)) (d/16)
  have hδ : 0 < δ := lt_min (lt_min (by linarith) (by linarith)) (by linarith)
  have he : δ ≤ ε/4 := (min_le_left _ _).trans (min_le_left _ _)
  have hk : δ ≤ κ/16 := (min_le_left _ _).trans (min_le_right _ _)
  have hda : δ ≤ d/16 := min_le_right _ _
  obtain ⟨s⟩ := exists_separating_stage a ha hδ
  obtain ⟨w,_,_,_,hw⟩ := assemble s hδ (by linarith : 2*δ < ε)
    (by change 16*δ ≤ d; linarith) (by linarith) hμ
  exact ⟨w,hw⟩

end RauzyN4.BingOriginalSeamMesh
