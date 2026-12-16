import RauzyN4.BingLocalKernelSeparatingSphere

/-!
Independent local candidate, 2026-11-18. NOT NATIVE VERIFIED.
Written only in shared Linux scratch; no Mac mutation or compilation.

Original-input producer: first fix a uniform local radius d for the
requested spatial filling scale epsilon.  Afterwards, for every arbitrary
approximation precision eta, construct a side push F and an actual finite
PL sphere P separating the entire original sphere from range F.

The same P approximates the original sphere in both set directions to
precision eta, and all its d-local loops at original sphere points are
nullhomotopic in the side, in the eta-tube minus range F, and in the
epsilon-ball.  The radius d does not depend on eta, F, P, or the loop.

The resulting nullhomotopies are ambient, not nullhomotopies on P.  No
terminal compression compatibility, consistent ribbon graph, or ambient
straightening is asserted by this producer.
-/

noncomputable section
open Set Topology Metric
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear
open RauzyN4.BingLocalKernelSeparatingSphere (Space3 SourceSphere)
open scoped ContinuousMap

namespace RauzyN4.BingOriginalUniformLocalKernelSphere

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2400000

/-- From the original sphere and original complement filling, produce
arbitrarily accurate actual side PL spheres with one prior local radius
and with local ambient fillings avoiding the internally produced side map. -/
theorem exists_original_side_sphere_with_uniform_local_kernel
    (e : C(SourceSphere, Space3)) (he : IsEmbedding e)
    (a : Space3) (ha : a ∈ (range e)ᶜ)
    (hfill : BingCircleControl.SmallCircleFilling (range e)ᶜ)
    {epsilon : ℝ} (hepsilon : 0 < epsilon) :
    ∃ (d : ℝ) (hde : d ≤ epsilon), 0 < d ∧
      ∀ eta : ℝ, 0 < eta →
        ∃ (F : C(SourceSphere, Space3))
          (P : Geometry.SimplicialComplex ℝ Space3) (hPfin : P.faces.Finite)
          (hPW : P.space ⊆ connectedComponentIn (range e)ᶜ a ∩
            (thickening eta (range e) \ range F)),
          letI := hPfin.to_subtype
          range F ⊆ connectedComponentIn (range e)ᶜ a ∧
          (∀ q : SourceSphere, dist (F q) (e q) < eta) ∧
          IsCombinatorialManifold 2 P ∧ IsConnected P.space ∧
          IsOrientable 2 P ∧ IsTwoSided P.space ∧ IsPLSphere 2 P.space ∧
          Separates P.space (range e) (range F) ∧
          (∀ x ∈ P.space, ∃ q : SourceSphere, dist x (e q) < eta) ∧
          (∀ q : SourceSphere, ∃ x ∈ P.space, dist (e q) x < eta) ∧
          ∀ p ∈ range e, ∀ gamma : C(loopCircle, ↥(P.space ∩ ball p d)),
            ((⟨Set.inclusion (fun _ hx =>
                  ⟨hPW hx.1, ball_subset_ball hde hx.2⟩),
                continuous_inclusion _⟩ :
              C(↥(P.space ∩ ball p d),
                ↥(connectedComponentIn (range e)ᶜ a ∩
                  (thickening eta (range e) \ range F) ∩ ball p epsilon))).comp
              gamma).Nullhomotopic := by
  obtain ⟨d, hde, hd, hproducer⟩ :=
    BingLocalKernelSeparatingSphere.exists_uniform_local_kernel_separating_PL_sphere
      e he a ha hfill hepsilon
  refine ⟨d, hde, hd, ?_⟩
  intro eta heta
  letI : SimplyConnectedSpace SourceSphere := sphereTwoSimplyConnectedSpace
  obtain ⟨F, hFU, hFclose⟩ :=
    BingSphereSidePush.exists_sphere_map_into_component e he a ha hfill heta
  have hFc : IsCompact (range F) := isCompact_range F.continuous
  have hFconn : IsConnected (range F) := isConnected_range F.continuous
  obtain ⟨P, hPfin, hPW, hP, hPc, hPo, hPt, hPsphere, hsep, hloops⟩ :=
    hproducer (range F) hFc hFconn hFU (thickening eta (range e))
      isOpen_thickening (self_subset_thickening heta (range e))
  letI := hPfin.to_subtype
  refine ⟨F, P, hPfin, hPW, hFU, hFclose, hP, hPc, hPo, hPt, hPsphere,
    hsep, ?_, ?_, hloops⟩
  · intro x hx
    obtain ⟨y, hy, hdist⟩ := mem_thickening_iff.mp (hPW hx).2.1
    obtain ⟨q, rfl⟩ := hy
    exact ⟨q, hdist⟩
  · intro q
    obtain ⟨x, hxP, hxseg⟩ := hsep.inter_nonempty_of_isPreconnected
      (convex_segment (𝕜 := ℝ) (e q) (F q)).isPreconnected
      ⟨e q, ⟨q, rfl⟩, left_mem_segment ℝ (e q) (F q)⟩
      ⟨F q, ⟨q, rfl⟩, right_mem_segment ℝ (e q) (F q)⟩
    refine ⟨x, hxP, ?_⟩
    calc
      dist (e q) x = dist x (e q) := dist_comm _ _
      _ ≤ dist (e q) (F q) :=
        mem_closedBall.mp (segment_subset_closedBall_left (e q) (F q) hxseg)
      _ < eta := by simpa only [dist_comm] using hFclose q

end RauzyN4.BingOriginalUniformLocalKernelSphere
