import RauzyN4.BingForwardMarkedIteration
import RauzyN4.TetranacciDenseMarkBallReduction
import Mathlib.Topology.Maps.Proper.CompactlyGenerated
import Mathlib.Topology.UniformSpace.HeineCantor

/-! The point inverses of the forward uniform limit have neighborhood bases of
ambient closed three-balls. All these balls are pulled back by the original
approximating homeomorphisms. -/

noncomputable section

open Set Filter Topology Metric
namespace RauzyN4.BingForwardLimitFibers

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1200000

abbrev E := EuclideanSpace ℝ (Fin 3)

/-- One stage is uniformly within distance one of the limit. The inverse
image of any target compactum is closed and lies in the compact pullback
of a larger closed ball under this one homeomorphism. -/
theorem proper_surjective_of_forward_limit (H : ℕ → E ≃ₜ E) (f : E → E)
    (hu : TendstoUniformly (fun n => (H n : E → E)) f atTop) :
    IsProperMap f ∧ Function.Surjective f := by
  have hc : Continuous f := hu.continuous
    (Eventually.of_forall (fun n => (H n).continuous)).frequently
  have hp : IsProperMap f := by
    apply isProperMap_iff_isCompact_preimage.mpr
    refine ⟨hc, ?_⟩
    intro K hK
    obtain ⟨N, hN⟩ := (Metric.tendstoUniformly_iff.mp hu 1 zero_lt_one).exists
    obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall (0 : E)
    apply ((H N).isProperMap.isCompact_preimage (isCompact_closedBall (0 : E) (R+1))).of_isClosed_subset
      (hK.isClosed.preimage hc)
    intro x hx
    change dist (H N x) 0 ≤ R+1
    have hxR : dist (f x) 0 ≤ R := hR hx
    calc
      dist (H N x) 0 ≤ dist (H N x) (f x) + dist (f x) 0 := dist_triangle _ _ _
      _ ≤ R+1 := by linarith [(dist_comm _ _).trans_lt (hN x)]
  refine ⟨hp, ?_⟩
  intro y
  change y ∈ range f
  rw [← hp.isClosed_range.closure_eq]
  apply Metric.mem_closure_range_iff.mpr
  intro ε hε
  obtain ⟨n, hn⟩ := (Metric.tendstoUniformly_iff.mp hu ε hε).exists
  refine ⟨(H n).symm y, ?_⟩
  simpa only [Homeomorph.apply_symm_apply, dist_comm] using hn ((H n).symm y)

/-- All sufficiently late stages give three-balls inside the prescribed fiber
neighborhood, with arbitrarily small target radius. The open ball contains
the entire fiber. -/
def CellularFiberBasis (H : ℕ → E ≃ₜ E) (f : E → E) (y : E) : Prop :=
  ∀ U : Set E, IsOpen U → f ⁻¹' {y} ⊆ U → ∀ ε : ℝ, 0 < ε →
    ∃ r : ℝ, 0 < r ∧ r < ε ∧ ∀ᶠ n in atTop,
      f ⁻¹' {y} ⊆ H n ⁻¹' ball y r ∧ H n ⁻¹' closedBall y r ⊆ U

theorem cellularFiberBasis_of_forward_limit (H : ℕ → E ≃ₜ E) (f : E → E)
    (hu : TendstoUniformly (fun n => (H n : E → E)) f atTop) (y : E) :
    CellularFiberBasis H f y := by
  intro U hU hFU ε hε
  have hp := (proper_surjective_of_forward_limit H f hu).1
  have hopen := (hp.isClosedMap _ hU.isClosed_compl).isOpen_compl
  have hy : y ∈ (f '' Uᶜ)ᶜ := by
    rintro ⟨x, hx, he⟩
    exact hx (hFU (show f x ∈ ({y} : Set E) from he))
  obtain ⟨δ, hδ, hδsub⟩ := Metric.isOpen_iff.mp hopen y hy
  let r := min δ ε / 3
  have hr : 0 < r := div_pos (lt_min hδ hε) (by norm_num)
  have hrε : r < ε := by dsimp [r]; linarith [min_le_right δ ε]
  have hrδ : r + r < δ := by dsimp [r]; linarith [min_le_left δ ε]
  refine ⟨r, hr, hrε, ?_⟩
  filter_upwards [Metric.tendstoUniformly_iff.mp hu r hr] with n hn
  constructor
  · intro x hx
    have he : f x = y := hx
    change dist (H n x) y < r
    rw [← he, dist_comm]
    exact hn x
  · intro x hx
    by_contra hbad
    have hxy : dist (H n x) y ≤ r := hx
    have hin : f x ∈ ball y δ := by
      change dist (f x) y < δ
      exact (dist_triangle (f x) (H n x) y).trans_lt (by linarith [hn x])
    exact hδsub hin ⟨x, hbad, rfl⟩

/-- Compactness and connectedness of each point inverse, with the ambient
three-ball description retained in the last conjunct. -/
theorem compact_connected_cellular_fibers (H : ℕ → E ≃ₜ E) (f : E → E)
    (hu : TendstoUniformly (fun n => (H n : E → E)) f atTop) (y : E) :
    IsCompact (f ⁻¹' {y}) ∧ IsConnected (f ⁻¹' {y}) ∧ CellularFiberBasis H f y := by
  obtain ⟨hp, hsurj⟩ := proper_surjective_of_forward_limit H f hu
  have hK : IsCompact (f ⁻¹' {y}) := hp.isCompact_preimage isCompact_singleton
  have hcell := cellularFiberBasis_of_forward_limit H f hu y
  refine ⟨hK, ⟨?_, ?_⟩, hcell⟩
  · obtain ⟨x, hx⟩ := hsurj y
    exact ⟨x, hx⟩
  · apply (isPreconnected_iff_subset_of_fully_disjoint_closed hK.isClosed).mpr
    intro u v hu' hv hcover hd
    obtain ⟨U, V, hU, hV, huU, hvV, hdis⟩ := normal_separation hu' hv hd
    obtain ⟨r, hr, _, hevent⟩ := hcell (U ∪ V) (hU.union hV)
      (hcover.trans (union_subset_union huU hvV)) 1 zero_lt_one
    obtain ⟨n, hsmall, hbig⟩ := hevent.exists
    let C := H n ⁻¹' closedBall y r
    have hFC : f ⁻¹' {y} ⊆ C := hsmall.trans (preimage_mono ball_subset_closedBall)
    have hconn : IsConnected C := by
      change IsConnected (H n ⁻¹' closedBall y r)
      rw [← (H n).image_symm]
      exact (isConnected_closedBall hr.le).image _ (H n).symm.continuous.continuousOn
    have hCsplit := (isPreconnected_iff_subset_of_disjoint.mp hconn.isPreconnected)
      U V hU hV hbig (by rw [hdis.inter_eq, inter_empty])
    rcases hCsplit with h | h
    · left
      intro x hx
      exact (hcover hx).resolve_right (fun hxv =>
        Set.disjoint_left.mp hdis (h (hFC hx)) (hvV hxv))
    · right
      intro x hx
      exact (hcover hx).resolve_left (fun hxu =>
        Set.disjoint_left.mp hdis (huU hxu) (h (hFC hx)))

/-- Once the uniform limit is injective, properness makes it a homeomorphism.
The original inverses converge to its inverse uniformly on every compact set. -/
theorem homeomorph_and_inverse_on_compacts_of_injective (H : ℕ → E ≃ₜ E) (f : E → E)
    (hu : TendstoUniformly (fun n => (H n : E → E)) f atTop) (hi : Function.Injective f) :
    ∃ h : E ≃ₜ E, (h : E → E) = f ∧
      ∀ K : Set E, IsCompact K →
        TendstoUniformlyOn (fun n => ((H n).symm : E → E)) h.symm atTop K := by
  obtain ⟨hp, hs⟩ := proper_surjective_of_forward_limit H f hu
  have home := isHomeomorph_iff_continuous_isClosedMap_bijective.mpr
    ⟨hp.continuous, hp.isClosedMap, hi, hs⟩
  obtain ⟨h, he⟩ := isHomeomorph_iff_exists_homeomorph.mp home
  refine ⟨h, he, ?_⟩
  intro K hK
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε hε
  obtain ⟨δ, hδ, hmod⟩ := Metric.mem_uniformity_dist.mp
    (hK.uniformContinuousAt_of_continuousAt h.symm
      (fun _ _ => h.symm.continuous.continuousAt) (Metric.dist_mem_uniformity hε))
  filter_upwards [Metric.tendstoUniformly_iff.mp hu δ hδ] with n hn y hy
  let x := (H n).symm y
  have hnear : dist y (h x) < δ := by
    have hh := hn x
    change dist (f ((H n).symm y)) (H n ((H n).symm y)) < δ at hh
    rw [Homeomorph.apply_symm_apply] at hh
    change dist y ((h : E → E) ((H n).symm y)) < δ
    rw [he, dist_comm]
    exact hh
  have hh : dist (h.symm y) (h.symm (h x)) < ε := hmod hnear hy
  rw [Homeomorph.symm_apply_apply] at hh
  exact hh

open BingForwardMarkedIteration BingActualFixedWordThreeColor

/-- The genuine fixed-word construction gives a proper surjection with
cellular fibers for every positive summable prescribed forward budget. -/
theorem exists_fixed_word_cellular_forward_limit (b : ℕ → ℝ)
    (hb : ∀ n, 0 < b n) (hs : Summable b) :
    ∃ (H : ℕ → E ≃ₜ E) (f : E → E) (s : ℕ → ↥(sphere (0 : E) 1)),
      ForwardMarkedLimit b H f s ∧ IsProperMap f ∧ Function.Surjective f ∧
      ∀ y, IsCompact (f ⁻¹' {y}) ∧ IsConnected (f ⁻¹' {y}) ∧ CellularFiberBasis H f y := by
  obtain ⟨H, f, s, h⟩ := exists_fixed_word_forward_marked_limit b hb hs
  obtain ⟨hp, hsurj⟩ := proper_surjective_of_forward_limit H f h.uniform
  exact ⟨H, f, s, h, hp, hsurj, compact_connected_cellular_fibers H f h.uniform⟩

open R148ActualSphereCompactification R148ActualEuclideanBoundarySphere OriginalBallSide
open TetranacciFixedWord

/-- If a fixed-word forward limit has singleton point inverses, its mark
coverage yields the four projected-prefix image equalities for the same map. -/
theorem projected_prefix_pair_of_injective_forward_limit
    {b : ℕ → ℝ} {H : ℕ → E ≃ₜ E} {f : E → E} {s : ℕ → ↥(sphere (0 : E) 1)}
    (hF : ForwardMarkedLimit b H f s) (hi : Function.Injective f) :
    ∃ h : stablePlane ≃ₜ E,
      h '' closure (range projectedPrefix) = closedBall (0 : E) 1 ∧
      h '' frontier (closure (range projectedPrefix)) = sphere (0 : E) 1 ∧
      h '' interior (closure (range projectedPrefix)) = ball (0 : E) 1 ∧
      h '' (closure (range projectedPrefix))ᶜ = (closedBall (0 : E) 1)ᶜ := by
  obtain ⟨h, he, _⟩ := homeomorph_and_inverse_on_compacts_of_injective H f hF.uniform hi
  apply (projected_prefix_pair_iff_dense_mark_hits fixedWordBoundary Subset.rfl subset_closure).mpr
  refine ⟨fun _ => h, fun _ => 0, summable_zero, ?_, ?_, ?_⟩
  · simp
  · simp
  · intro y hy ε hε
    obtain ⟨x, hx, hxy⟩ := hF.covers_boundary hy
    apply (Eventually.of_forall (fun _ : ℕ => ?_)).frequently
    refine ⟨x, hx, ?_⟩
    change dist ((h : E → E) x) y < ε
    simpa only [he, hxy, dist_self] using hε

end RauzyN4.BingForwardLimitFibers
