import RauzyN4.BingOriginalGlobalSeam
import RauzyN4.BingTargetBandTransport
import RauzyN4.BingEssentialSeamPoles
import DifferentialGeometry.Topology.PiecewiseLinear.ClosedStarNeighborhood
import DifferentialGeometry.Topology.PiecewiseLinear.SphereSchoenflies
import DifferentialGeometry.Topology.PiecewiseLinear.PlanarBoundaryCollars

noncomputable section
open Set Metric Topology
open scoped ContinuousMap
open DifferentialGeometry.Topology.PiecewiseLinear
open RauzyN4.BingOriginalSphereRetraction RauzyN4.BingOriginalGlobalSeam
open RauzyN4.BingOriginalTargetSeam RauzyN4.BingTargetSeamPunctures
open RauzyN4.BingTargetBandTransport RauzyN4.BingR148PullbackFaces
open RauzyN4.BingWholeSeamSides RauzyN4.BingEssentialSeamPoles

namespace RauzyN4.BingErasurePhysicalBudget

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2800000

/-- On the fixed actual source sphere, a sufficiently small circle about the
given point bounds one full complementary disk and has an outer collar of
the requested physical size. The input radius is chosen after the sphere. -/
theorem fixed_stage_small_disk_and_outer_collar {a : E} {ε κ : ℝ}
    (w : GlobalSeam a ε κ) (c : w.s.P.space) {β : ℝ} (hβ : 0 < β) :
    ∃ r > 0, ∀ K : Set E, IsPLSphere 1 K → K ⊆ w.s.P.space ∩ ball c.val r →
      ∃ (Q U : Set E) (d : (Fin 3 → ℝ) → E) (ρ : E × ℝ → E),
        IsPLHomeomorphOn d (stdSimplex ℝ (Fin 3)) Q ∧
        d '' stdSimplexBoundary 2 = K ∧
        Q ⊆ w.s.P.space ∩ ball c.val β ∧
        U ⊆ closure (w.s.P.space \ Q) ∩ ball c.val β ∧
        Q ∩ U = K ∧
        IsPLHomeomorphOn ρ (K ×ˢ Icc (0 : ℝ) 1) U ∧
        (∀ x ∈ K, ρ (x, 1) = x) ∧
        U ∈ 𝓝ˢ[closure (w.s.P.space \ Q)] K := by
  classical
  let : Finite w.s.P.faces := w.s.finite_faces.to_subtype
  let S := w.s.P.space
  have hS : IsPLSphere 2 S := w.s.pl_sphere
  have hman : IsCombinatorialManifold 2 w.s.P := w.s.pl_sphere.isCombinatorialManifold
  obtain ⟨B, hB, hBsub, hBn⟩ := hman.exists_isPLBall_subset_of_mem_nhds c.property
    (ball_mem_nhds c.val hβ)
  obtain ⟨O, hO, hOB⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp hBn
  obtain ⟨r, hr, hOr⟩ := Metric.mem_nhds_iff.mp hO
  have hfar : closure (S \ B) ⊆ (ball c.val r)ᶜ :=
    closure_minimal (fun _ hy hyb => hy.2 (hOB ⟨hOr hyb, hy.1⟩)) isOpen_ball.isClosed_compl
  have hSclosed : IsClosed S := hS.isPolyhedron.isClosed
  have hCS : closure (S \ B) ⊆ S := closure_minimal sdiff_subset hSclosed
  have hCball := hS.isPLBall_closure_sdiff hB (hBsub.trans inter_subset_left)
  refine ⟨r, hr, fun K hK hKs => ?_⟩
  have hKrim : Disjoint (closure (S \ B)) K :=
    Set.disjoint_left.mpr fun x hx hy => hfar hx (hKs hy).2
  obtain ⟨Q, d, hd, hQS, hCQ, hQrim⟩ :=
    hS.exists_isPLBall_with_boundary_disjoint_of_isPreconnected
      hCball.isConnected.isPreconnected hCS hK (hKs.trans inter_subset_left) hKrim
  have hQB : Q ⊆ B := fun x hx => by
    by_contra hxb
    exact disjoint_left.mp hCQ (subset_closure ⟨hQS hx, hxb⟩) hx
  have hQsub : Q ⊆ S ∩ ball c.val β := hQB.trans hBsub
  have hQ : IsPLBall 2 Q := ⟨d, hd⟩
  let C := closure (S \ Q)
  obtain ⟨g, hg⟩ := hS.isPLBall_closure_sdiff hQ hQS
  have hQC : Q ∩ C = K :=
    (hS.inter_closure_sdiff_eq_image_stdSimplexBoundary hd hQS).trans hQrim
  have hgK : g '' stdSimplexBoundary 2 = K :=
    (hS.image_stdSimplexBoundary_complement hQ hQS hg).trans (inter_comm C Q |>.trans hQC)
  have hball : ball c.val β ∈ 𝓝ˢ[C] (g '' stdSimplexBoundary 2) := by
    rw [hgK]
    exact mem_nhdsSetWithin.mpr ⟨_, isOpen_ball,
      fun x hx => (hQsub (hQC.symm.subset hx).1).2, inter_subset_left⟩
  obtain ⟨U, V, ρ, _, _, hUb, hcoverUV, hρ, hρfix, _, hUn, _⟩ :=
    hg.exists_disk_boundary_collar hball
  rw [hgK] at hρ hρfix hUn
  have hUC : U ⊆ C := fun x hx => hcoverUV.symm.subset (Or.inr hx)
  have hKU : K ⊆ U := by
    intro x hx
    have he := hρ.bijOn.mapsTo
      (show (x, (1 : ℝ)) ∈ K ×ˢ Icc (0 : ℝ) 1 from ⟨hx, by norm_num⟩)
    rwa [hρfix x hx] at he
  refine ⟨Q, U, d, ρ, hd, hQrim, hQsub, subset_inter hUC hUb, ?_, hρ, hρfix, hUn⟩
  exact Subset.antisymm
    (fun x hx => hQC.subset ⟨hx.1, hUC hx.2⟩)
    (fun x hx => ⟨(hQC.symm.subset hx).1, hKU hx⟩)

/-- A complete inverse image fits a paid physical ball on this same sphere
if the radius covers the target radius and the two actual q-errors. -/
theorem full_inverse_image_fits_local_ball {a : E} {ε κ : ℝ} (w : GlobalSeam a ε κ)
    (c : w.s.P.space) {U : Set S2} {r : ℝ}
    (hU : ∀ q ∈ U, dist (e q) (e (w.D.q c)) + 4 * w.δ ≤ r) :
    (Subtype.val : w.s.P.space → E) '' (w.D.q ⁻¹' U) ⊆ w.s.P.space ∩ ball c.val r := by
  rintro _ ⟨x, hx, rfl⟩
  refine ⟨x.property, ?_⟩
  change dist x.val c.val < r
  have hp := (abs_lt.mp (w.distance_distortion x c)).2
  linarith [hU (w.D.q x) hx]

/-- A small actual support containing a level point gives a uniform height
bound on its entire original q-image when its diameter plus 4δ fits the
physical modulus. This applies to a complete closed disk and collar. -/
theorem small_support_controls_height {α : ℝ} (hα : 0 < α) :
    ∃ r > 0, ∀ {a : E} {ε κ : ℝ} (w : GlobalSeam a ε κ) (K : Set E)
      (c : w.s.P.space), Bornology.IsBounded K → c.val ∈ K →
      height w.A (w.D.q c) = w.T.t → diam K + 4 * w.δ ≤ r →
      ∀ x : w.s.P.space, x.val ∈ K → |height w.A (w.D.q x) - w.T.t| < α := by
  obtain ⟨r, hr, hmod⟩ := physical_height_modulus hα
  refine ⟨r, hr, ?_⟩
  intro a ε κ w K c hbounded hc hlev hsum x hx
  have hdiam := dist_le_diam_of_mem hbounded hx hc
  have hdist := (abs_lt.mp (w.distance_distortion x c)).1
  have hphys : dist (e (w.D.q x)) (e (w.D.q c)) < r := by linarith
  simpa only [Real.dist_eq, hlev] using hmod w.A (w.D.q x) (w.D.q c) hphys

/-- The original physical embedding of the target band is uniformly
continuous in height with its central label kept fixed. -/
theorem vertical_physical_modulus {A : AdjacentFaces} (T : Seam A) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ r > 0, ∀ (z : level A T.t) (b c : Icc T.l T.u),
      |b.val - c.val| < r →
      dist (e (targetChart T (z, b)).val) (e (targetChart T (z, c)).val) < ε := by
  let : CompactSpace S2 := isCompact_iff_compactSpace.mp (isCompact_sphere (0 : E) 1)
  let : CompactSpace ↥(level A T.t) := isCompact_iff_compactSpace.mp
    (level_isClosed A T.t).isCompact
  let : CompactSpace ↥(Icc T.l T.u) := isCompact_iff_compactSpace.mp isCompact_Icc
  let F (z : level A T.t × Icc T.l T.u) : E := e (targetChart T z).val
  have hF : UniformContinuous F := CompactSpace.uniformContinuous_of_continuous
    (e.continuous.comp (continuous_subtype_val.comp (targetChart T).continuous))
  obtain ⟨r, hr, h⟩ := Metric.uniformContinuous_iff.mp hF ε hε
  refine ⟨r, hr, fun z b c hb => h ?_⟩
  rw [dist_prod_same_left]
  change dist b.val c.val < r
  rwa [Real.dist_eq]

/-- The maximum height deviation on the complete actual closed disk is attained. -/
theorem disk_height_max {a : E} {ε κ : ℝ} (w : GlobalSeam a ε κ) {Q : Set E}
    (hQ : IsPLBall 2 Q) (hQP : Q ⊆ w.s.P.space) :
    ∃ x : w.s.P.space, x.val ∈ Q ∧ ∀ y : w.s.P.space, y.val ∈ Q →
      |height w.A (w.D.q y) - w.T.t| ≤ |height w.A (w.D.q x) - w.T.t| := by
  let : CompactSpace w.s.P.space := isCompact_iff_compactSpace.mp w.s.pl_sphere.isPolyhedron.isCompact
  let C := (Subtype.val : w.s.P.space → E) ⁻¹' Q
  have hC : IsCompact C := (hQ.isPolyhedron.isClosed.preimage continuous_subtype_val).isCompact
  obtain ⟨x, hx⟩ := hQ.nonempty
  have hne : C.Nonempty := ⟨⟨x, hQP hx⟩, hx⟩
  have hf : Continuous (fun x : w.s.P.space => |height w.A (w.D.q x) - w.T.t|) :=
    (((height w.A).continuous.comp w.D.q.continuous).sub continuous_const).abs
  obtain ⟨y, hy, hmax⟩ := hC.exists_isMaxOn hne hf.continuousOn
  exact ⟨y, hy, fun z hz => hmax hz⟩

/-- A height change on the actual q costs at most one target vertical modulus.
A collar and its disk can share the larger of their old height bounds. -/
theorem physical_budget_of_vertical_repair {a : E} {ε κ : ℝ}
    (w : GlobalSeam a ε κ) {ζ : ℝ} (hζ : 0 < ζ) :
    ∃ r > 0, ∀ (K : Set w.s.P.space) (q' : w.s.P.space → S2) {M τ : ℝ},
      M + τ < r →
      EqOn q' w.D.q Kᶜ →
      (∀ x ∈ K, ∃ (z : level w.A w.T.t) (b c : Icc w.T.l w.T.u),
        w.D.q x = (targetChart w.T (z, b)).val ∧
        q' x = (targetChart w.T (z, c)).val ∧
        |height w.A (w.D.q x) - w.T.t| ≤ M ∧
        |height w.A (q' x) - w.T.t| ≤ τ) →
      ∀ x : w.s.P.space, dist (e (w.D.q x)) (e (q' x)) < ζ := by
  obtain ⟨r, hr, hmod⟩ := vertical_physical_modulus w.T hζ
  refine ⟨r, hr, fun K q' M τ hsum hoff hon x => ?_⟩
  by_cases hx : x ∈ K
  · obtain ⟨z, b, c, h1, h2, hb, hc⟩ := hon x hx
    rw [h1, targetChart_height] at hb
    rw [h2, targetChart_height] at hc
    rw [h1, h2]
    apply hmod z b c
    have h := dist_triangle b.val w.T.t c.val
    rw [dist_comm w.T.t c.val] at h
    simp only [Real.dist_eq] at h
    exact h.trans_lt (by linarith)
  · rw [hoff hx, dist_self]
    exact hζ

/-- Moving either fixed pole to the middle band, or to the opposite closed
side, has a positive physical cost independent of the mesh and the scale. -/
theorem uniform_pole_movement_gap :
    ∃ ρ > 0, ∀ (A : AdjacentFaces) (q : S2),
      (height A q ≤ 2 / 3 → ρ ≤ dist (e (north A)) (e q)) ∧
      (1 / 3 ≤ height A q → ρ ≤ dist (e (south A)) (e q)) := by
  obtain ⟨ρ, hρ, hmod⟩ := physical_height_modulus (α := 1 / 3) (by norm_num)
  refine ⟨ρ, hρ, fun A q => ⟨?_, ?_⟩⟩
  · intro hq
    by_contra! hd
    have hh := hmod A (north A) q hd
    rw [north_height, Real.dist_eq, abs_lt] at hh
    linarith [hh.2]
  · intro hq
    by_contra! hd
    have hh := hmod A (south A) q hd
    rw [south_height, Real.dist_eq, abs_lt] at hh
    linarith [hh.1]

/-- The complete disks of the essential circle each reach beyond the
fixed middle window, regardless of the stage tolerance. -/
theorem essential_disks_height_excursion {a : E} {ε κ η : ℝ} (w : GlobalSeam a ε κ)
    (W : SignedCollar w.D heightCoordinate w.T.t w.J η) :
    ∃ (x y : w.s.P.space), x.val ∈ W.disks.lower \ w.J ∧ y.val ∈ W.disks.upper \ w.J ∧
      1 / 3 < |height w.A (w.D.q x) - w.T.t| ∧
      1 / 3 < |height w.A (w.D.q y) - w.T.t| := by
  obtain ⟨x, y, hx, hy, hor⟩ := opposite_disks_hit_actual_poles w.T w.essential W.disks
    (BingOriginalLabelDegree.finite_not_nullhomotopic w.s w.D)
  have hn (z : w.s.P.space) (hz : w.D.q z = north w.A) :
      1 / 3 < |height w.A (w.D.q z) - w.T.t| := by
    rw [hz, north_height, abs_of_nonneg (by linarith [w.T.t_lt, w.T.upper])]
    linarith [w.T.t_lt, w.T.upper]
  have hs (z : w.s.P.space) (hz : w.D.q z = south w.A) :
      1 / 3 < |height w.A (w.D.q z) - w.T.t| := by
    rw [hz, south_height, abs_of_nonpos (by linarith [w.T.lower, w.T.l_lt])]
    linarith [w.T.lower, w.T.l_lt]
  rcases hor with hh | hh
  · exact ⟨x, y, hx, hy, hn x hh.1, hs y hh.2⟩
  · exact ⟨x, y, hx, hy, hs x hh.1, hn y hh.2⟩

/-- Both closed disks of the actual essential circle have a fixed positive
obstruction to replacing their q-values by values confined to the band. -/
theorem essential_disks_replacement_lower_bound :
    ∃ ρ > 0, ∀ {a : E} {ε κ η : ℝ} (w : GlobalSeam a ε κ)
      (W : SignedCollar w.D heightCoordinate w.T.t w.J η)
      (q' : w.s.P.space → S2),
      ((∀ x : w.s.P.space, x.val ∈ W.disks.lower → q' x ∈ band w.A w.T.l w.T.u) →
        ∃ x : w.s.P.space, x.val ∈ W.disks.lower \ w.J ∧
          ρ ≤ dist (e (w.D.q x)) (e (q' x))) ∧
      ((∀ x : w.s.P.space, x.val ∈ W.disks.upper → q' x ∈ band w.A w.T.l w.T.u) →
        ∃ x : w.s.P.space, x.val ∈ W.disks.upper \ w.J ∧
          ρ ≤ dist (e (w.D.q x)) (e (q' x))) := by
  obtain ⟨ρ, hρ, hmove⟩ := uniform_pole_movement_gap
  refine ⟨ρ, hρ, ?_⟩
  intro a ε κ η w W q'
  obtain ⟨x, y, hx, hy, hor⟩ := opposite_disks_hit_actual_poles w.T w.essential W.disks
    (BingOriginalLabelDegree.finite_not_nullhomotopic w.s w.D)
  have bound (z : w.s.P.space) (hz : w.D.q z = north w.A ∨ w.D.q z = south w.A)
      (hq : q' z ∈ band w.A w.T.l w.T.u) :
      ρ ≤ dist (e (w.D.q z)) (e (q' z)) := by
    change height w.A (q' z) ∈ Icc w.T.l w.T.u at hq
    rcases hz with hz | hz
    · rw [hz]
      exact (hmove w.A (q' z)).1 (hq.2.trans w.T.upper.le)
    · rw [hz]
      exact (hmove w.A (q' z)).2 (w.T.lower.le.trans hq.1)
  have hpx := hor.elim (fun h => Or.inl h.1) (fun h => Or.inr h.1)
  have hpy := hor.elim (fun h => Or.inr h.2) (fun h => Or.inl h.2)
  exact ⟨fun h => ⟨x, hx, bound x hpx (h x hx.1)⟩,
    fun h => ⟨y, hy, bound y hpy (h y hy.1)⟩⟩

end RauzyN4.BingErasurePhysicalBudget
