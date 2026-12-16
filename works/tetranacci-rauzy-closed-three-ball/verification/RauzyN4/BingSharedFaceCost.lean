import RauzyN4.BingFiniteGeometricHistory

noncomputable section
open Set Metric Filter Topology
open scoped ContinuousMap

namespace RauzyN4.BingSharedFaceCost
open BingRadialSuccessor (E A S2)
open BingTerminalHistory (Frame)
open BingOriginalDenseMarks BingActualFixedWordThreeColor R148ActualEuclideanBoundarySphere
set_option autoImplicit false
set_option Elab.async false

def pairCost (H : E ≃ₜ E) (φ : E → E) (x : E) : ℝ :=
  max (dist (φ x) x) (dist (H.symm x) (H.symm (φ x)))

/-- Both Hausdorff distances use the two traces on this particular face.
Any onto pairing of those traces must pay both distances. -/
theorem rim_hausdorff_lower_bounds (H : E ≃ₜ E) {J L : Set E} (f : E → E)
    (him : f '' J = L) {d : ℝ} (hd : 0 ≤ d) (hf : ∀ x ∈ J, pairCost H f x ≤ d) :
    hausdorffDist J L ≤ d ∧ hausdorffDist (H.symm '' J) (H.symm '' L) ≤ d := by
  have near {x} (hx : x ∈ J) : dist (f x) x ≤ d ∧ dist (H.symm x) (H.symm (f x)) ≤ d :=
    max_le_iff.mp (hf x hx)
  constructor
  · apply hausdorffDist_le_of_mem_dist hd
    · intro x hx
      exact ⟨f x,him.subset (mem_image_of_mem _ hx),(dist_comm _ _).trans_le (near hx).1⟩
    · intro y hy
      obtain ⟨x,hx,rfl⟩ := him.symm.subset hy
      exact ⟨x,hx,(near hx).1⟩
  · apply hausdorffDist_le_of_mem_dist hd
    · rintro _ ⟨x,hx,rfl⟩
      exact ⟨_,mem_image_of_mem H.symm (him.subset (mem_image_of_mem _ hx)),(near hx).2⟩
    · rintro _ ⟨y,hy,rfl⟩
      obtain ⟨x,hx,rfl⟩ := him.symm.subset hy
      exact ⟨_,mem_image_of_mem H.symm hx,(dist_comm _ _).trans_le (near hx).2⟩

private theorem compact_trace_gap {J L : Set E} (hJ : IsCompact J) (hL : IsCompact L)
    (hdis : Disjoint J L) :
    ∃ r > (0 : ℝ), ∀ x ∈ J, ∀ y ∈ L, r ≤ dist y x := by
  obtain ⟨r,hr,miss⟩ := hJ.exists_thickening_subset_open hL.isClosed.isOpen_compl
    (show J ⊆ Lᶜ from fun _ hx hy => Set.disjoint_left.mp hdis hx hy)
  refine ⟨r,hr,?_⟩
  intro x hx y hy
  exact le_of_not_gt (fun h => miss (mem_thickening_iff.mpr ⟨x,hx,h⟩) hy)

/-- The separating threshold applies to every possible pairing of the two
fixed compact rims. It need not be uniform as the rims themselves vary. -/
theorem physical_and_inverse_gap (H : E ≃ₜ E) {J L : Set E}
    (hJ : IsCompact J) (hL : IsCompact L) (hdis : Disjoint J L) :
    ∃ r > (0 : ℝ), ∀ x ∈ J, ∀ y ∈ L, r ≤ dist y x ∧ r ≤ dist (H.symm x) (H.symm y) := by
  obtain ⟨a,ha,hA⟩ := compact_trace_gap hJ hL hdis
  have pull : Disjoint (H.symm '' J) (H.symm '' L) := by
    apply Set.disjoint_left.mpr
    rintro _ ⟨x,hx,rfl⟩ ⟨y,hy,he⟩
    exact Set.disjoint_left.mp hdis hx (H.symm.injective he ▸ hy)
  obtain ⟨b,hb,hB⟩ := compact_trace_gap (hJ.image H.symm.continuous) (hL.image H.symm.continuous) pull
  exact ⟨min a b,lt_min ha hb,fun x hx y hy => ⟨(min_le_left _ _).trans (hA x hx y hy),
    (min_le_right _ _).trans ((hB _ (mem_image_of_mem _ hx) _ (mem_image_of_mem _ hy)).trans_eq (dist_comm _ _))⟩⟩

/-- The maximum on the complete face is attained. It is a sharp test for
the proposed map, and bounds both face-restricted trace distances. -/
theorem attained_face_cost (H : E ≃ₜ E) {W J L : Set E} (φ : E → E)
    (hW : IsCompact W) (hw : W.Nonempty) (hφ : ContinuousOn φ W)
    (hJW : J ⊆ W) (him : φ '' J = L) :
    ∃ z ∈ W, (∀ x ∈ W, pairCost H φ x ≤ pairCost H φ z) ∧
      (∀ ε : ℝ, (∀ x ∈ W, pairCost H φ x < ε) ↔ pairCost H φ z < ε) ∧
      hausdorffDist J L ≤ pairCost H φ z ∧
      hausdorffDist (H.symm '' J) (H.symm '' L) ≤ pairCost H φ z := by
  have fwd : ContinuousOn (fun x => dist (φ x) x) W :=
    continuous_dist.comp_continuousOn (hφ.prodMk continuousOn_id)
  have back : ContinuousOn (fun x => dist (H.symm x) (H.symm (φ x))) W :=
    continuous_dist.comp_continuousOn (H.symm.continuous.continuousOn.prodMk
      (H.symm.continuous.comp_continuousOn hφ))
  have hcost : ContinuousOn (pairCost H φ) W :=
    continuous_max.comp_continuousOn (fwd.prodMk back)
  obtain ⟨z,hz,hmax⟩ := hW.exists_isMaxOn hw hcost
  have bound := isMaxOn_iff.mp hmax
  obtain ⟨fw,iv⟩ := rim_hausdorff_lower_bounds H φ him
    (show 0 ≤ pairCost H φ z from dist_nonneg.trans (le_max_left _ _))
    (fun x hx => bound x (hJW hx))
  exact ⟨z,hz,bound,fun _ => ⟨fun h => h z hz,fun h x hx => (bound x hx).trans_lt h⟩,fw,iv⟩

def markGap : ℝ := dist (mark 0 : E) (mark 1 : E) / 8

theorem markGap_pos : 0 < markGap :=
  div_pos (dist_pos.mpr (coe_mark_injective.ne (by decide : (0 : ℕ) ≠ 1))) (by norm_num)

/-- Two meeting cells that cover a sufficiently late whole terminal pay a
macroscopic physical mesh cost, independently of how the two cells are
chosen. This estimate concerns two cells, with no restriction on finer
families. -/
theorem two_cell_mesh_floor {a : E} {C : C(unitInterval × S2,E)} {b : ℕ → ℝ} {F : ℕ → Frame a}
    (s : ∀ n, BingLateCrossingMotion.Step a C b n (F n) (F (n+1)))
    (k : ℕ) (hk : b k < markGap) (D : Bool → Set E) (hD : ∀ i, IsCompact (D i))
    (hcover : (s k).selected.chosen.stage.terminal ⊆ D false ∪ D true)
    (hmeet : (D false ∩ D true).Nonempty) : 3 * markGap < max (diam (D false)) (diam (D true)) := by
  let G := (F (k+1)).chart
  obtain ⟨x,hx,hxp⟩ := BingFiniteGeometricHistory.meets_every_boundary_point s k G
    (s k).sphere_image (mark 0) (mark 0).property
  obtain ⟨y,hy,hyq⟩ := BingFiniteGeometricHistory.meets_every_boundary_point s k G
    (s k).sphere_image (mark 1) (mark 1).property
  obtain ⟨z,hz₀,hz₁⟩ := hmeet
  have radius {v : E} (hv : v ∈ (s k).selected.chosen.stage.terminal) :
      dist v z ≤ max (diam (D false)) (diam (D true)) := by
    rcases hcover hv with h | h
    · exact (dist_le_diam_of_mem (hD false).isBounded h hz₀).trans (le_max_left _ _)
    · exact (dist_le_diam_of_mem (hD true).isBounded h hz₁).trans (le_max_right _ _)
  have rx := radius ((s k).sphere_image.subset (mem_image_of_mem G hx))
  have ry := radius ((s k).sphere_image.subset (mem_image_of_mem G hy))
  have old := dist_triangle (mark 0 : E) (G x) (mark 1 : E)
  rw [dist_comm (mark 0 : E) (G x)] at old
  have other := dist_triangle (G x) (G y) (mark 1 : E)
  have across := dist_triangle_right (G x) (G y) z
  dsimp only [markGap] at hk ⊢
  linarith

end RauzyN4.BingSharedFaceCost
