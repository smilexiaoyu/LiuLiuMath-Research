import RauzyN4.ReturningArcCrossGlue

/-!
Exact original-boundary readings for all three actual charts of a
cross-reglued source disk.  A point is on the new outer boundary if
and only if its original source point is on the old outer boundary.
The pointwise seam data and the actual arc endpoint sets determine
this property internally.
-/

noncomputable section
open Set Topology Classical
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear

namespace RauzyN4.ReturningArcBoundary

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2800000

open RauzyN4.ReturningArcCrossGlue
local notation "Plane" => EuclideanSpace ℝ (Fin 2)

/-- A PL homeomorphism of the actual arcs carries their unordered
endpoint pairs to one another; no endpoint choice is supplied. -/
theorem image_endpoints_of_arc_homeomorph
    {A C : Set Plane} (hA : IsPLBall 1 A) (hC : IsPLBall 1 C)
    {p q r s : Plane} (hArcA : Schoenflies.IsArcBetween A p q)
    (hArcC : Schoenflies.IsArcBetween C r s)
    {g : Plane → Plane} (hg : IsPLHomeomorphOn g A C) :
    g '' ({p, q} : Set Plane) = {r, s} := by
  obtain ⟨α, hα, hα0, hα1⟩ := exists_isPLHomeomorphOn_Icc_of_isArcBetween hA hArcA
  obtain ⟨β, hβ, hβ0, hβ1⟩ := exists_isPLHomeomorphOn_Icc_of_isArcBetween hC hArcC
  let τ := Function.invFunOn β (Icc 0 1) ∘ g ∘ α
  have hτ : IsPLHomeomorphOn τ (Icc 0 1) (Icc 0 1) := (hα.trans hg).trans hβ.symm
  have hτends : τ '' ({0, 1} : Set ℝ) = {0, 1} := by
    have h := hτ.image_frontier rfl isClosed_Icc isClosed_Icc
    rwa [frontier_Icc (zero_le_one : (0 : ℝ) ≤ 1)] at h
  have hcomp : EqOn (g ∘ α) (β ∘ τ) ({0, 1} : Set ℝ) := by
    intro t ht
    have htI : t ∈ Icc (0 : ℝ) 1 := by
      rcases ht with rfl | rfl <;> exact ⟨by norm_num, by norm_num⟩
    exact (hβ.bijOn.invOn_invFunOn.2 (hg.bijOn.mapsTo (hα.bijOn.mapsTo htI))).symm
  calc
    g '' ({p, q} : Set Plane) = (g ∘ α) '' ({0, 1} : Set ℝ) := by
      simp only [image_pair, Function.comp_apply, hα0, hα1]
    _ = (β ∘ τ) '' ({0, 1} : Set ℝ) := Set.image_congr hcomp
    _ = β '' ({0, 1} : Set ℝ) := by rw [image_comp, hτends]
    _ = {r, s} := by rw [image_pair, hβ0, hβ1]

private theorem frontier_small_of_mem
    {U V : Set Plane} (hUV : U ⊆ V) {x : Plane}
    (hxU : x ∈ U) (hxF : x ∈ frontier V) : x ∈ frontier U :=
  ⟨subset_closure hxU, fun hx => hxF.2 (interior_mono hUV hx)⟩

private theorem frontier_union_left_of_not_mem
    {P Q : Set Plane} (hP : IsClosed P) (hQ : IsClosed Q) {x : Plane}
    (hxF : x ∈ frontier P) (hxQ : x ∉ Q) : x ∈ frontier (P ∪ Q) := by
  refine ⟨subset_closure (Or.inl (hP.frontier_subset hxF)), ?_⟩
  intro hxInt
  have hsub : interior (P ∪ Q) ∩ Qᶜ ⊆ P := fun _ hx =>
    (interior_subset hx.1).resolve_right hx.2
  exact hxF.2 (interior_maximal hsub (isOpen_interior.inter hQ.isOpen_compl) ⟨hxInt, hxQ⟩)

private theorem frontier_subset_outer_or_overlap
    {U V D : Set Plane} (hU : IsClosed U) (hV : IsClosed V) (hcover : U ∪ V = D) :
    frontier U ⊆ frontier D ∪ (U ∩ V) := by
  intro x hx
  have hxU := hU.frontier_subset hx
  by_cases hxV : x ∈ V
  · exact Or.inr ⟨hxU, hxV⟩
  by_cases hxD : x ∈ frontier D
  · exact Or.inl hxD
  have hxInt : x ∈ interior D :=
    (mem_interior_iff_notMem_frontier (hcover.subset (Or.inl hxU))).mpr hxD
  have hsub : interior D ∩ Vᶜ ⊆ U := fun _ hz =>
    (hcover.symm.subset (interior_subset hz.1)).resolve_right hz.2
  exact (hx.2 (interior_maximal hsub (isOpen_interior.inter hV.isOpen_compl) ⟨hxInt, hxV⟩)).elim

private theorem chart_frontier_iff
    {P U : Set Plane} {a : Plane → Plane} (hP : IsClosed P) (hU : IsClosed U)
    (ha : IsPLHomeomorphOn a P U) {x : Plane} (hx : x ∈ P) :
    x ∈ frontier P ↔ a x ∈ frontier U := by
  have heq := ha.image_frontier rfl hP hU
  constructor
  · intro hxf
    exact heq.subset ⟨x, hxf, rfl⟩
  · intro haxf
    obtain ⟨y, hy, hya⟩ := heq.symm.subset haxf
    exact ha.bijOn.injOn (hP.frontier_subset hy) hx hya ▸ hy

private theorem mem_of_chart_image
    {P U S T : Set Plane} {a : Plane → Plane} (ha : IsPLHomeomorphOn a P U)
    (hSP : S ⊆ P) (himage : a '' S = T) {x : Plane} (hx : x ∈ P) (hax : a x ∈ T) :
    x ∈ S := by
  obtain ⟨y, hy, hya⟩ := himage.symm.subset hax
  exact ha.bijOn.injOn (hSP hy) hx hya ▸ hy

/-- The exact outer-boundary criterion in the three actual source
charts.  It is produced from the two actual crosscuts and their
pairing, not supplied as a property of the new annulus. -/
theorem source_boundary_reading
    {D U₁ U₂ U₃ A C : Set Plane} {g : Plane → Plane}
    (R : SourceData U₁ U₂ U₃ A C g)
    (hU₁ : IsPLBall 2 U₁) (hU₂ : IsPLBall 2 U₂) (hU₃ : IsPLBall 2 U₃)
    (hcover : U₁ ∪ U₂ ∪ U₃ = D) (h₁₂ : U₁ ∩ U₂ = A)
    (h₂₃ : U₂ ∩ U₃ = C) (h₁₃ : Disjoint U₁ U₃)
    (hA : IsPLBall 1 A) (hC : IsPLBall 1 C) (hAC : Disjoint A C)
    {a₀ a₁ c₀ c₁ : Plane}
    (hcutA : Schoenflies.IsCrosscut (frontier D) A a₀ a₁)
    (hcutC : Schoenflies.IsCrosscut (frontier D) C c₀ c₁)
    (hg : IsPLHomeomorphOn g A C) :
    (∀ x ∈ R.P', R.h x ∈ R.P →
      (x ∈ frontier (R.P' ∪ R.Q') ↔ R.f₁ (R.h x) ∈ frontier D)) ∧
    (∀ x ∈ R.P', R.h x ∈ R.Q →
      (x ∈ frontier (R.P' ∪ R.Q') ↔ R.f₂ (R.h x) ∈ frontier D)) ∧
    (∀ x ∈ R.Q',
      (x ∈ frontier (R.P' ∪ R.Q') ↔ R.f₃ x ∈ frontier D)) := by
  let E := ({R.left_endpoint, R.right_endpoint} : Set Plane)
  have hE : A ∩ frontier D = E := by
    have h := image_endpoints_of_arc_homeomorph hA hA R.source_arc hcutA.arc
      hA.isPolyhedron.isPLHomeomorphOn_id
    rw [image_id] at h
    exact hcutA.inter_eq.trans h.symm
  have hCE : C ∩ frontier D = g '' E :=
    hcutC.inter_eq.trans
      (image_endpoints_of_arc_homeomorph hA hC R.source_arc hcutC.arc hg).symm
  have hEA : E ⊆ A := fun _ hx => (hE.symm.subset hx).1
  have hEF : E ⊆ frontier D := fun _ hx => (hE.symm.subset hx).2
  have hgE (y : Plane) (hy : y ∈ A) : g y ∈ frontier D ↔ y ∈ E := by
    constructor
    · intro hyF
      obtain ⟨z, hzE, hzy⟩ := hCE.subset ⟨hg.bijOn.mapsTo hy, hyF⟩
      exact hg.bijOn.injOn (hEA hzE) hy hzy ▸ hzE
    · intro hyE
      exact (hCE.symm.subset ⟨y, hyE, rfl⟩).2
  have hU₁D : U₁ ⊆ D := subset_union_left.trans (subset_union_left.trans hcover.subset)
  have hU₂D : U₂ ⊆ D := subset_union_right.trans (subset_union_left.trans hcover.subset)
  have hU₃D : U₃ ⊆ D := subset_union_right.trans hcover.subset
  have hfront₁ : frontier U₁ ⊆ frontier D ∪ A := by
    intro x hx
    rcases frontier_subset_outer_or_overlap (D := D) hU₁.isPolyhedron.isClosed
      (hU₂.isPolyhedron.isClosed.union hU₃.isPolyhedron.isClosed)
      (by rw [← union_assoc]; exact hcover) hx with hxD | ⟨hx₁, hx₂ | hx₃⟩
    · exact Or.inl hxD
    · exact Or.inr (h₁₂.subset ⟨hx₁, hx₂⟩)
    · exact (disjoint_left.mp h₁₃ hx₁ hx₃).elim
  have hfront₂ : frontier U₂ ⊆ frontier D ∪ (A ∪ C) := by
    have hcover' : U₂ ∪ (U₁ ∪ U₃) = D := by rw [union_left_comm, ← union_assoc]; exact hcover
    intro x hx
    rcases frontier_subset_outer_or_overlap hU₂.isPolyhedron.isClosed
      (hU₁.isPolyhedron.isClosed.union hU₃.isPolyhedron.isClosed) hcover' hx with
        hxD | ⟨hx₂, hx₁ | hx₃⟩
    · exact Or.inl hxD
    · exact Or.inr (Or.inl (h₁₂.subset ⟨hx₁, hx₂⟩))
    · exact Or.inr (Or.inr (h₂₃.subset ⟨hx₂, hx₃⟩))
  have hfront₃ : frontier U₃ ⊆ frontier D ∪ C := by
    intro x hx
    rcases frontier_subset_outer_or_overlap (D := D) hU₃.isPolyhedron.isClosed
      (hU₁.isPolyhedron.isClosed.union hU₂.isPolyhedron.isClosed)
      (by rw [union_comm]; exact hcover) hx with hxD | ⟨hx₃, hx₁ | hx₂⟩
    · exact Or.inl hxD
    · exact (disjoint_left.mp h₁₃ hx₁ hx₃).elim
    · exact Or.inr (h₂₃.subset ⟨hx₂, hx₃⟩)
  have firstLeft (x : Plane) (hx : x ∈ R.P) :
      x ∈ frontier (R.P ∪ R.Q) ↔ R.f₁ x ∈ frontier D := by
    constructor
    · intro hxF
      have hxP := frontier_small_of_mem subset_union_left hx hxF
      have hax := (chart_frontier_iff R.left_ball.isPolyhedron.isClosed
        hU₁.isPolyhedron.isClosed R.map_left hx).mp hxP
      rcases hfront₁ hax with haxD | haxA
      · exact haxD
      · have hxs := mem_of_chart_image R.map_left inter_subset_left R.first_left_image hx haxA
        exact hEF ((R.first_boundary_seam x hxs).mp hxF)
    · intro haxD
      have haxU := frontier_small_of_mem hU₁D (R.map_left.bijOn.mapsTo hx) haxD
      have hxP := (chart_frontier_iff R.left_ball.isPolyhedron.isClosed
        hU₁.isPolyhedron.isClosed R.map_left hx).mpr haxU
      by_cases hxQ : x ∈ R.Q
      · exact (R.first_boundary_seam x ⟨hx, hxQ⟩).mpr
          (hE.subset ⟨R.first_left_image.subset ⟨x, ⟨hx, hxQ⟩, rfl⟩, haxD⟩)
      · exact frontier_union_left_of_not_mem R.left_ball.isPolyhedron.isClosed
          R.middle_ball.isPolyhedron.isClosed hxP hxQ
  have firstMiddle (x : Plane) (hx : x ∈ R.Q) :
      x ∈ frontier (R.P ∪ R.Q) ↔ R.f₂ x ∈ frontier D ∪ A := by
    constructor
    · intro hxF
      have hxQ := frontier_small_of_mem subset_union_right hx hxF
      have hax := (chart_frontier_iff R.middle_ball.isPolyhedron.isClosed
        hU₂.isPolyhedron.isClosed R.map_middle hx).mp hxQ
      rcases hfront₂ hax with haxD | haxA | haxC
      · exact Or.inl haxD
      · exact Or.inr haxA
      · have hxs := mem_of_chart_image R.map_middle inter_subset_right R.first_right_image hx haxC
        have haxA := R.first_left_image.subset ⟨x, hxs, rfl⟩
        have haxE := (R.first_boundary_seam x hxs).mp hxF
        refine Or.inl ?_
        rw [R.first_seam hxs]
        exact (hgE (R.f₁ x) haxA).mpr haxE
    · intro hax
      have haxU : R.f₂ x ∈ frontier U₂ := by
        rcases hax with haxD | haxA
        · exact frontier_small_of_mem hU₂D (R.map_middle.bijOn.mapsTo hx) haxD
        · exact R.source_middle_left_frontier haxA
      have hxQ := (chart_frontier_iff R.middle_ball.isPolyhedron.isClosed
        hU₂.isPolyhedron.isClosed R.map_middle hx).mpr haxU
      by_cases hxP : x ∈ R.P
      · have hxs : x ∈ R.P ∩ R.Q := ⟨hxP, hx⟩
        have haxC := R.first_right_image.subset ⟨x, hxs, rfl⟩
        rcases hax with haxD | haxA
        · apply (R.first_boundary_seam x hxs).mpr
          apply (hgE (R.f₁ x) (R.first_left_image.subset ⟨x, hxs, rfl⟩)).mp
          change (g ∘ R.f₁) x ∈ frontier D
          rw [← R.first_seam hxs]
          exact haxD
        · exact (disjoint_left.mp hAC haxA haxC).elim
      · rw [union_comm R.P R.Q]
        exact frontier_union_left_of_not_mem R.middle_ball.isPolyhedron.isClosed
          R.left_ball.isPolyhedron.isClosed hxQ hxP
  refine ⟨?_, ?_, ?_⟩
  · intro x hxP' hhxP
    constructor
    · intro hxF
      have hxP := frontier_small_of_mem subset_union_left hxP' hxF
      have hhF := (chart_frontier_iff R.outer_left_ball.isPolyhedron.isClosed
        R.first_ball.isPolyhedron.isClosed R.map_first hxP').mp hxP
      exact (firstLeft (R.h x) hhxP).mp hhF
    · intro hfxD
      have hhF := (firstLeft (R.h x) hhxP).mpr hfxD
      have hxP := (chart_frontier_iff R.outer_left_ball.isPolyhedron.isClosed
        R.first_ball.isPolyhedron.isClosed R.map_first hxP').mpr hhF
      have hxQ' : x ∉ R.Q' := by
        intro hxQ
        have hhA' := R.final_left_image.subset ⟨x, ⟨hxP', hxQ⟩, rfl⟩
        exact disjoint_left.mp R.remaining_disjoint hhA' ⟨hhxP, R.remaining_subset hhA'⟩
      exact frontier_union_left_of_not_mem R.outer_left_ball.isPolyhedron.isClosed
        R.outer_right_ball.isPolyhedron.isClosed hxP hxQ'
  · intro x hxP' hhxQ
    constructor
    · intro hxF
      have hxP := frontier_small_of_mem subset_union_left hxP' hxF
      have hhF := (chart_frontier_iff R.outer_left_ball.isPolyhedron.isClosed
        R.first_ball.isPolyhedron.isClosed R.map_first hxP').mp hxP
      rcases (firstMiddle (R.h x) hhxQ).mp hhF with hfxD | hfxA
      · exact hfxD
      · have hhA' := mem_of_chart_image R.map_middle R.remaining_subset
          R.remaining_map.image_eq hhxQ hfxA
        have hxs := mem_of_chart_image R.map_first inter_subset_left
          R.final_left_image hxP' hhA'
        exact hEF ((R.final_boundary_seam x hxs).mp hxF)
    · intro hfxD
      have hhF := (firstMiddle (R.h x) hhxQ).mpr (Or.inl hfxD)
      have hxP := (chart_frontier_iff R.outer_left_ball.isPolyhedron.isClosed
        R.first_ball.isPolyhedron.isClosed R.map_first hxP').mpr hhF
      by_cases hxQ' : x ∈ R.Q'
      · have hxs : x ∈ R.P' ∩ R.Q' := ⟨hxP', hxQ'⟩
        have hhA' := R.final_left_image.subset ⟨x, hxs, rfl⟩
        exact (R.final_boundary_seam x hxs).mpr
          (hE.subset ⟨R.remaining_map.bijOn.mapsTo hhA', hfxD⟩)
      · exact frontier_union_left_of_not_mem R.outer_left_ball.isPolyhedron.isClosed
          R.outer_right_ball.isPolyhedron.isClosed hxP hxQ'
  · intro x hxQ'
    constructor
    · intro hxF
      have hxQ := frontier_small_of_mem subset_union_right hxQ' hxF
      have hfF := (chart_frontier_iff R.outer_right_ball.isPolyhedron.isClosed
        hU₃.isPolyhedron.isClosed R.map_right hxQ').mp hxQ
      rcases hfront₃ hfF with hfxD | hfxC
      · exact hfxD
      · have hxs := mem_of_chart_image R.map_right inter_subset_right
          R.final_right_image hxQ' hfxC
        have hhA' := R.final_left_image.subset ⟨x, hxs, rfl⟩
        have hhA := R.remaining_map.bijOn.mapsTo hhA'
        have hhE := (R.final_boundary_seam x hxs).mp hxF
        rw [R.final_seam hxs]
        exact (hgE (R.f₂ (R.h x)) hhA).mpr hhE
    · intro hfxD
      have hfF := frontier_small_of_mem hU₃D (R.map_right.bijOn.mapsTo hxQ') hfxD
      have hxQ := (chart_frontier_iff R.outer_right_ball.isPolyhedron.isClosed
        hU₃.isPolyhedron.isClosed R.map_right hxQ').mpr hfF
      by_cases hxP' : x ∈ R.P'
      · have hxs : x ∈ R.P' ∩ R.Q' := ⟨hxP', hxQ'⟩
        have hhA' := R.final_left_image.subset ⟨x, hxs, rfl⟩
        apply (R.final_boundary_seam x hxs).mpr
        apply (hgE (R.f₂ (R.h x)) (R.remaining_map.bijOn.mapsTo hhA')).mp
        change ((g ∘ R.f₂) ∘ R.h) x ∈ frontier D
        rw [← R.final_seam hxs]
        exact hfxD
      · rw [union_comm R.P' R.Q']
        exact frontier_union_left_of_not_mem R.outer_right_ball.isPolyhedron.isClosed
          R.outer_left_ball.isPolyhedron.isClosed hxQ hxP'

end RauzyN4.ReturningArcBoundary
