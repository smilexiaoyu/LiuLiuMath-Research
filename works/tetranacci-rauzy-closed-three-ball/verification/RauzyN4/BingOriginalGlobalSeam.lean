import RauzyN4.BingOriginalLabelDegree
import RauzyN4.BingEssentialSeamComponent
import RauzyN4.BingSeamMacroscopic
import RauzyN4.BingWholeSeamSides

noncomputable section
open Set Metric Topology Classical
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear
open DifferentialGeometry.LocalDegree
open scoped ContinuousMap

namespace RauzyN4.BingOriginalGlobalSeam
open BingOriginalSphereRetraction BingOriginalSeparatingStage BingOriginalFineSideFaces
open BingActualSphereSimplicialMap BingR148PullbackFaces BingOriginalTargetSeam
open BingEssentialSeamComponent BingWholeSurfaceLevel BingWholeSeamSides
open BingSeamMacroscopic BingOriginalLabelDegree R148ActualEuclideanBoundarySphere

set_option autoImplicit false
set_option maxHeartbeats 1600000

def levelChart {A : AdjacentFaces} (T : Seam A) : loopCircle ≃ₜ level A T.t :=
  (levelHomeomorphLoopCircle A (by linarith [T.lower,T.l_lt]) (by linarith [T.t_lt,T.upper])).symm

/-- One separating approximation, its actual finite simplicial map, the full
regular fiber and a globally winding member of that very fiber. -/
structure GlobalSeam (a : E) (ε κ : ℝ) where
  δ : ℝ
  error_pos : 0 < δ
  error_lt : 2 * δ < ε
  anchor_scale : 16 * δ ≤ infDist a (range e)
  physical_scale : 16 * δ ≤ κ
  s : SeparatingStage a δ
  A : AdjacentFaces
  D : Approximation s.toStage A s.toStage.label
  T : Seam A
  comparison : ∀ (t : unitInterval) (x : s.P.space),
    dist (e (D.comparison (t,x))) (s.toStage.retract ⟨x.val,s.sphere_subset x.property⟩) < δ
  q_near : ∀ x : s.P.space, dist (e (D.q x)) x.val < 2 * δ
  family : Set (Set E)
  finite : family.Finite
  disjoint : family.PairwiseDisjoint id
  circles : ∀ J ∈ family, IsPLSphere 1 J
  complete : s.P.space ∩ {x | scalar D x = T.t} = ⋃₀ family
  J : Set E
  member : J ∈ family
  essential : EssentialComponent D.q (height A) T.t (levelChart T) J
  collars : ∀ η : ℝ, 0 < η → Nonempty (SignedCollar D heightCoordinate T.t J η)
  large : ∃ x ∈ J, ∃ y ∈ J, κ/2 ≤ dist x y
  near_circle : hausdorffDist J (e '' level A T.t) ≤ 2 * δ

/-- The same physical normalization scale works for every actual inside point
and every requested boundary tolerance. No degree, seam, circle map or collar
is supplied to this constructor. -/
theorem original_global_seams :
    ∃ κ > 0, ∀ a ∈ euclideanInside, ∀ ε : ℝ, 0 < ε → Nonempty (GlobalSeam a ε κ) := by
  obtain ⟨κ,hκ,scale_bound⟩ := exists_macroscopic_scale
  refine ⟨κ,hκ,?_⟩
  intro a ha ε hε
  let d := infDist a (range e)
  have hd : 0 < d := (anchor_gap ha).1
  let δ := min (min (ε/4) (κ/16)) (d/16)
  have hδ : 0 < δ := lt_min (lt_min (by linarith) (by linarith)) (by linarith)
  have hδe : δ ≤ ε/4 := (min_le_left _ _).trans (min_le_left _ _)
  have hδm : δ ≤ κ/16 := (min_le_left _ _).trans (min_le_right _ _)
  have hδd : δ ≤ d/16 := min_le_right _ _
  have hδε : 2*δ < ε := by linarith
  have hδκ : 2*δ ≤ κ/4 := by linarith
  obtain ⟨s⟩ := exists_separating_stage a ha hδ
  obtain ⟨A,D,_,hom,err⟩ := exists_retraction_approximation s.toStage hδ
  obtain ⟨T⟩ := exists_seam A
  have hr := regular_of_target D heightCoordinate T.t T.regular
  obtain ⟨C,hfin,hdis,hcir,hfull⟩ := exists_seam_family D heightCoordinate T.t hr
  have heq : (Subtype.val : s.P.space → E) '' {x : s.P.space | height A (D.q x) = T.t} = ⋃₀ C := by
    rw [← hfull]
    ext z
    constructor
    · rintro ⟨x,hx,rfl⟩
      exact ⟨x.property, (height_q D x).symm.trans hx⟩
    · rintro ⟨hz,hx⟩
      exact ⟨⟨z,hz⟩,(height_q D ⟨z,hz⟩).trans hx,rfl⟩
  have poles := poles_separated T
  obtain ⟨J,hJ,⟨W⟩⟩ := exists_essential_component D.q (height A) T.t (pole A 1) (pole A 0)
    (poles.1.trans T.l_lt) (T.t_lt.trans poles.2) (finite_not_nullhomotopic s D)
    (levelChart T) C hfin hdis hcir heq
  have qnear (x : s.P.space) : dist (e (D.q x)) x.val < 2*δ :=
    (dist_triangle _ (e (s.toStage.label x)) _).trans_lt (by
      have h := err x
      change dist (e (D.q x)) (e (s.toStage.label x)) < δ at h
      linarith [s.toStage.label_small x])
  have mr := scale_bound A ⟨T.t,seam_in_window T⟩ J
    (fun u : J => D.q (Set.inclusion W.subset_source u)) (2*δ)
    W.range_eq (by positivity) hδκ (fun u => (qnear (Set.inclusion W.subset_source u)).le)
  exact ⟨⟨δ,hδ,hδε,by change 16*δ ≤ d; linarith,by linarith,s,A,D,T,hom,qnear,C,hfin,hdis,hcir,hfull,J,hJ,W,
    fun η hη => exists_signed_collar_of_member D heightCoordinate T.t hr C hfin hdis hcir hfull J hJ η hη,
    mr.1,mr.2⟩⟩

theorem original_fixed_anchor :
    ∃ a ∈ euclideanInside, 0 < infDist a (range e) ∧ ∃ κ > 0,
      ∀ ε : ℝ, 0 < ε → Nonempty (GlobalSeam a ε κ) := by
  obtain ⟨a,ha⟩ := euclideanInside_isConnected.nonempty
  obtain ⟨κ,hκ,run⟩ := original_global_seams
  exact ⟨a,ha,(anchor_gap ha).1,κ,hκ,run a ha⟩

namespace GlobalSeam
variable {a : E} {ε κ : ℝ} (w : GlobalSeam a ε κ)

theorem original_and_finite_degree (p : S2 ≃ₜ w.s.P.space) :
    let L := w.s.toStage.label.comp (p : C(S2,w.s.P.space))
    let Q := w.D.q.comp (p : C(S2,w.s.P.space))
    (euclideanSphereDegree L = 1 ∨ euclideanSphereDegree L = -1) ∧
      euclideanSphereDegree Q = euclideanSphereDegree L :=
  ⟨Int.isUnit_iff.mp (original_degrees w.s p).2.2,(finite_degree w.s w.D p).1⟩

theorem physical_level_image :
    (fun x : w.J => e (w.D.q (Set.inclusion w.essential.subset_source x))) '' univ =
      e '' level w.A w.T.t := by
  rw [image_univ]
  change range (e ∘ (fun x : w.J => w.D.q (Set.inclusion w.essential.subset_source x))) = _
  rw [range_comp, w.essential.range_eq]
  rfl

/-- Every complete carrier of this circle already contains a pair separated at
the fixed macroscopic scale. This applies in particular to either whole closed
complementary disk before a finer skeleton is constructed. -/
theorem whole_carrier_lower_bound {K : Set E} (h : w.J ⊆ K) :
    ∃ x ∈ K, ∃ y ∈ K, κ/2 ≤ dist x y := by
  obtain ⟨x,hx,y,hy,d⟩ := w.large
  exact ⟨x,h hx,y,h hy,d⟩

/-- The physical source and target distances differ by less than 4δ on the
whole original approximation. In particular each full point fiber is small
although its cardinality is not controlled. -/
theorem distance_distortion (x y : w.s.P.space) :
    |dist x.val y.val - dist (e (w.D.q x)) (e (w.D.q y))| < 4*w.δ := by
  have hx := w.q_near x
  have hy := w.q_near y
  have h1 := dist_triangle x.val (e (w.D.q x)) y.val
  have h2 := dist_triangle (e (w.D.q x)) (e (w.D.q y)) y.val
  have h3 := dist_triangle (e (w.D.q x)) x.val (e (w.D.q y))
  have h4 := dist_triangle x.val y.val (e (w.D.q y))
  rw [dist_comm x.val (e (w.D.q x))] at h1
  rw [dist_comm y.val (e (w.D.q y))] at h4
  exact abs_lt.mpr ⟨by linarith,by linarith⟩

theorem point_fiber_small (x y : w.s.P.space) (h : w.D.q x = w.D.q y) :
    dist x.val y.val < 4*w.δ := by
  simpa [h,abs_of_nonneg dist_nonneg] using w.distance_distortion x y

/-- Both closed sides contain the same separated physical pair. Their actual
labels also contain a pair separated at a fixed scale, for every requested
stage precision and every chosen thickness of this same collar. -/
theorem complete_disks_need_subdivision {η : ℝ}
    (W : SignedCollar w.D heightCoordinate w.T.t w.J η) :
    ∃ x y : w.s.P.space,
      x.val ∈ W.disks.lower ∩ W.disks.upper ∧ y.val ∈ W.disks.lower ∩ W.disks.upper ∧
      κ/2 ≤ dist x.val y.val ∧
      κ/4 < dist (e (w.D.q x)) (e (w.D.q y)) := by
  obtain ⟨u,hu,v,hv,huv⟩ := w.large
  let x : w.s.P.space := ⟨u,w.essential.subset_source hu⟩
  let y : w.s.P.space := ⟨v,w.essential.subset_source hv⟩
  refine ⟨x,y,W.disks.meets.symm.subset hu,W.disks.meets.symm.subset hv,huv,?_⟩
  change κ/2 ≤ dist x.val y.val at huv
  linarith [(abs_lt.mp (w.distance_distortion x y)).2,w.physical_scale]

end GlobalSeam
end RauzyN4.BingOriginalGlobalSeam
