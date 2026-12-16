import RauzyN4.ReturningArcPLPasting

/-!
Actual cross-regluing of two source crosscuts, with the pointwise
identifications at both seams retained.  Target maps are pasted only
on the preimages of their original domain.  The source disk used to
organize the cuts is never used as an extension of the target map.
-/

noncomputable section
open Set Topology Classical
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear

namespace RauzyN4.ReturningArcCrossGlue

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2800000

open RauzyN4.ReturningArcPLPasting
local notation "Plane" => EuclideanSpace ℝ (Fin 2)

/-- The two actual source gluings, including both pointwise seams.
The actual source charts and all new source sets are constructed by
`exists_cross_glue_source`; none are additional inputs there. -/
structure SourceData (U₁ U₂ U₃ A C : Set Plane) (g : Plane → Plane) where
  P : Set Plane
  Q : Set Plane
  P' : Set Plane
  Q' : Set Plane
  f₁ : Plane → Plane
  f₂ : Plane → Plane
  h : Plane → Plane
  f₃ : Plane → Plane
  A' : Set Plane
  left_ball : IsPLBall 2 P
  middle_ball : IsPLBall 2 Q
  first_ball : IsPLBall 2 (P ∪ Q)
  outer_left_ball : IsPLBall 2 P'
  outer_right_ball : IsPLBall 2 Q'
  final_ball : IsPLBall 2 (P' ∪ Q')
  first_seam_left_frontier : P ∩ Q ⊆ frontier P
  first_seam_right_frontier : P ∩ Q ⊆ frontier Q
  final_seam_left_frontier : P' ∩ Q' ⊆ frontier P'
  final_seam_right_frontier : P' ∩ Q' ⊆ frontier Q'
  source_left_frontier : A ⊆ frontier U₁
  source_middle_left_frontier : A ⊆ frontier U₂
  source_middle_right_frontier : C ⊆ frontier U₂
  source_right_frontier : C ⊆ frontier U₃
  map_left : IsPLHomeomorphOn f₁ P U₁
  map_middle : IsPLHomeomorphOn f₂ Q U₂
  map_first : IsPLHomeomorphOn h P' (P ∪ Q)
  map_right : IsPLHomeomorphOn f₃ Q' U₃
  first_seam : EqOn f₂ (g ∘ f₁) (P ∩ Q)
  first_left_image : f₁ '' (P ∩ Q) = A
  first_right_image : f₂ '' (P ∩ Q) = C
  remaining_arc : A' = Function.invFunOn f₂ Q '' A
  remaining_ball : IsPLBall 1 A'
  remaining_subset : A' ⊆ Q
  remaining_disjoint : Disjoint A' (P ∩ Q)
  remaining_frontier : A' ⊆ frontier (P ∪ Q)
  remaining_map : IsPLHomeomorphOn f₂ A' A
  final_seam : EqOn f₃ ((g ∘ f₂) ∘ h) (P' ∩ Q')
  final_left_image : h '' (P' ∩ Q') = A'
  final_right_image : f₃ '' (P' ∩ Q') = C
  left_endpoint : Plane
  right_endpoint : Plane
  source_arc : Schoenflies.IsArcBetween A left_endpoint right_endpoint
  first_boundary_seam : ∀ x ∈ P ∩ Q,
    x ∈ frontier (P ∪ Q) ↔ f₁ x ∈ ({left_endpoint, right_endpoint} : Set Plane)
  final_boundary_seam : ∀ x ∈ P' ∩ Q',
    x ∈ frontier (P' ∪ Q') ↔ f₂ (h x) ∈ ({left_endpoint, right_endpoint} : Set Plane)

/-- The specified cross-pairing of two disjoint arcs determines two
actual disk gluings.  This is pure source geometry. -/
theorem exists_cross_glue_source
    {U₁ U₂ U₃ A C : Set Plane}
    (hU₁ : IsPLBall 2 U₁) (hU₂ : IsPLBall 2 U₂) (hU₃ : IsPLBall 2 U₃)
    (hA : IsPLBall 1 A) (hAC : Disjoint A C) {a₀ a₁ : Plane}
    (hAarc : Schoenflies.IsArcBetween A a₀ a₁)
    (hAfront₁ : A ⊆ frontier U₁) (hAfront₂ : A ⊆ frontier U₂)
    (hCfront₂ : C ⊆ frontier U₂) (hCfront₃ : C ⊆ frontier U₃)
    {g : Plane → Plane} (hg : IsPLHomeomorphOn g A C) :
    Nonempty (SourceData U₁ U₂ U₃ A C g) := by
  obtain ⟨P, Q, f₁, f₂, hP, hQ, hPQ, hmeet, hPfront, hQfront,
      hf₁, hf₂, hseam, hf₁seam, hf₂seam,
      pH, qH, R₀, T₀, hcutP, hcutQ, hR₀, hT₀, hfrontH,
      hf₁p, hf₁q, hf₂p, hf₂q⟩ :=
    exists_source_glue hU₁ hU₂ hA hAarc hAfront₁ hg hCfront₂
  let j := Function.invFunOn f₂ Q
  let A' := j '' A
  have hAU₂ : A ⊆ U₂ := hAfront₂.trans hU₂.isPolyhedron.isClosed.frontier_subset
  have hjA : IsPLHomeomorphOn j A A' := hf₂.symm.restrict hA.isPolyhedron hAU₂
  have hA' : IsPLBall 1 A' := hA.of_isPLHomeomorphOn hjA
  have hA'arc : Schoenflies.IsArcBetween A' (j a₀) (j a₁) := by
    obtain ⟨α, hαc, hαi, hαimage, hα0, hα1⟩ := hAarc
    have hαA : ∀ t ∈ unitInterval, α t ∈ A := by
      intro t ht
      exact hαimage.subset ⟨t, ht, rfl⟩
    refine ⟨j ∘ α, hjA.isPiecewiseAffineOn.continuousOn.comp hαc hαA, ?_, ?_, ?_, ?_⟩
    · intro s hs t ht hst
      exact hαi hs ht (hjA.bijOn.injOn (hαA s hs) (hαA t ht) hst)
    · exact (image_comp j α unitInterval).trans (congrArg (j '' ·) hαimage)
    · exact congrArg j hα0
    · exact congrArg j hα1
  have hjfront : j '' frontier U₂ = frontier Q :=
    hf₂.symm.image_frontier (by simp) hU₂.isPolyhedron.isClosed hQ.isPolyhedron.isClosed
  have hA'frontQ : A' ⊆ frontier Q := by
    rw [← hjfront]
    exact image_mono hAfront₂
  have hA'seam : Disjoint A' (P ∩ Q) := by
    apply disjoint_left.mpr
    rintro x ⟨y, hyA, rfl⟩ hxseam
    have hf₂j : f₂ (j y) = y := hf₂.bijOn.invOn_invFunOn.2 (hAU₂ hyA)
    have hyC : f₂ (j y) ∈ C := hf₂seam.subset ⟨j y, hxseam, rfl⟩
    exact disjoint_left.mp hAC hyA (hf₂j ▸ hyC)
  have hA'T : A' ⊆ T₀ := by
    intro x hx
    have hfront := hA'frontQ hx
    rw [← hcutQ.union_eq] at hfront
    exact hfront.resolve_left (disjoint_left.mp hA'seam hx)
  have hA'frontH : A' ⊆ frontier (P ∪ Q) := by
    rw [hfrontH]
    exact hA'T.trans subset_union_right
  have hA'Q : A' ⊆ Q := by
    rintro x ⟨y, hy, rfl⟩
    exact hf₂.bijOn.surjOn.mapsTo_invFunOn (hAU₂ hy)
  have hf₂A'image : f₂ '' A' = A := by
    rw [show A' = j '' A from rfl, ← image_comp]
    exact (show EqOn (f₂ ∘ j) id A from fun y hy =>
      hf₂.bijOn.invOn_invFunOn.2 (hAU₂ hy)).image_eq.trans (image_id A)
  have hf₂A' : IsPLHomeomorphOn f₂ A' A := by
    have h := hf₂.restrict hA'.isPolyhedron hA'Q
    rwa [hf₂A'image] at h
  obtain ⟨P', Q', h, f₃, hP', hQ', hP'Q', _, hP'front, hQ'front, hh, hf₃,
      hseam', hhseam, hf₃seam,
      pG, qG, RG, TG, hcutP', hcutQ', hRG, hTG, hfrontG,
      hhp, hhq, hf₃p, hf₃q⟩ :=
    exists_source_glue hPQ hU₃ hA' hA'arc hA'frontH (hf₂A'.trans hg) hCfront₃
  have hfirstBoundary : ∀ x ∈ P ∩ Q,
      x ∈ frontier (P ∪ Q) ↔ f₁ x ∈ ({a₀, a₁} : Set Plane) := by
    intro x hx
    constructor
    · intro hxF
      have hxp : x ∈ ({pH, qH} : Set Plane) := by
        rw [hfrontH] at hxF
        rcases hxF with hxR | hxT
        · exact hcutP.inter_eq.subset ⟨hx, hxR⟩
        · exact hcutQ.inter_eq.subset ⟨hx, hxT⟩
      rcases hxp with rfl | rfl
      · exact Or.inl hf₁p
      · exact Or.inr hf₁q
    · rintro (hx0 | hx1)
      · have heq : x = pH := hf₁.bijOn.injOn hx.1 hcutP.fst.left_mem.1
          (hx0.trans hf₁p.symm)
        rw [heq, hfrontH]
        exact Or.inl hcutP.snd.left_mem
      · have heq : x = qH := hf₁.bijOn.injOn hx.1 hcutP.fst.right_mem.1
          (hx1.trans hf₁q.symm)
        rw [heq, hfrontH]
        exact Or.inl hcutP.snd.right_mem
  have hf₂hp : f₂ (h pG) = a₀ := by
    rw [hhp]
    exact hf₂.bijOn.invOn_invFunOn.2 (hAU₂ hAarc.left_mem)
  have hf₂hq : f₂ (h qG) = a₁ := by
    rw [hhq]
    exact hf₂.bijOn.invOn_invFunOn.2 (hAU₂ hAarc.right_mem)
  have hfinalInj : InjOn (f₂ ∘ h) (P' ∩ Q') := by
    intro x hx y hy hxy
    apply hh.bijOn.injOn hx.1 hy.1
    exact hf₂.bijOn.injOn
      (hA'Q (hhseam.subset ⟨x, hx, rfl⟩))
      (hA'Q (hhseam.subset ⟨y, hy, rfl⟩)) hxy
  have hfinalBoundary : ∀ x ∈ P' ∩ Q',
      x ∈ frontier (P' ∪ Q') ↔ f₂ (h x) ∈ ({a₀, a₁} : Set Plane) := by
    intro x hx
    constructor
    · intro hxF
      have hxp : x ∈ ({pG, qG} : Set Plane) := by
        rw [hfrontG] at hxF
        rcases hxF with hxR | hxT
        · exact hcutP'.inter_eq.subset ⟨hx, hxR⟩
        · exact hcutQ'.inter_eq.subset ⟨hx, hxT⟩
      rcases hxp with rfl | rfl
      · exact Or.inl hf₂hp
      · exact Or.inr hf₂hq
    · rintro (hx0 | hx1)
      · have heq : x = pG := hfinalInj hx hcutP'.fst.left_mem (hx0.trans hf₂hp.symm)
        rw [heq, hfrontG]
        exact Or.inl hcutP'.snd.left_mem
      · have heq : x = qG := hfinalInj hx hcutP'.fst.right_mem (hx1.trans hf₂hq.symm)
        rw [heq, hfrontG]
        exact Or.inl hcutP'.snd.right_mem
  exact ⟨{
    P := P, Q := Q, P' := P', Q' := Q', f₁ := f₁, f₂ := f₂, h := h, f₃ := f₃, A' := A'
    left_ball := hP, middle_ball := hQ, first_ball := hPQ
    outer_left_ball := hP', outer_right_ball := hQ', final_ball := hP'Q'
    first_seam_left_frontier := hPfront, first_seam_right_frontier := hQfront
    final_seam_left_frontier := hP'front, final_seam_right_frontier := hQ'front
    source_left_frontier := hAfront₁, source_middle_left_frontier := hAfront₂
    source_middle_right_frontier := hCfront₂, source_right_frontier := hCfront₃
    map_left := hf₁, map_middle := hf₂, map_first := hh, map_right := hf₃
    first_seam := hseam, first_left_image := hf₁seam, first_right_image := hf₂seam
    remaining_arc := rfl, remaining_ball := hA', remaining_subset := hA'Q
    remaining_disjoint := hA'seam, remaining_frontier := hA'frontH, remaining_map := hf₂A'
    final_seam := hseam', final_left_image := hhseam, final_right_image := hf₃seam
    left_endpoint := a₀, right_endpoint := a₁, source_arc := hAarc
    first_boundary_seam := hfirstBoundary, final_boundary_seam := hfinalBoundary }⟩

private def sourceCell {D : Set Plane} (hD : IsPLBall 2 D) :
    SingularTwoCell (EuclideanSpace ℝ (Fin 3)) := by
  have hpa : IsPiecewiseAffineOn (fun _ : Plane => (0 : EuclideanSpace ℝ (Fin 3))) D :=
    (isPiecewiseAffineOn_of_affine (AffineMap.const ℝ Plane (0 : EuclideanSpace ℝ (Fin 3)))
      isOpen_univ).mono_of_isPolyhedron hD.isPolyhedron (subset_univ D)
  have hpl : IsPLOn 2 3 (fun _ : Plane => (0 : EuclideanSpace ℝ (Fin 3))) D := by
    intro x hx
    refine ⟨hpa.continuousOn x hx, ?_⟩
    change IsPiecewiseAffineWithinAt (fun _ : Plane => (0 : EuclideanSpace ℝ (Fin 3))) D x
    exact hpa x hx
  exact ⟨D, hD, fun _ => 0, hpl⟩

/-- The three source disks and the two exact gluings are produced
from the two actual disjoint crosscuts.  The constant auxiliary cell
is used only by the paid source decomposition theorem. -/
theorem exists_source_data_of_crosscuts
    {D A C : Set Plane} (hD : IsPLBall 2 D)
    (hA : IsPLBall 1 A) (hC : IsPLBall 1 C) (hAC : Disjoint A C)
    {a₀ a₁ c₀ c₁ : Plane}
    (hcutA : Schoenflies.IsCrosscut (frontier D) A a₀ a₁)
    (hcutC : Schoenflies.IsCrosscut (frontier D) C c₀ c₁)
    {g : Plane → Plane} (hg : IsPLHomeomorphOn g A C) :
    ∃ U₁ U₂ U₃ : Set Plane,
      IsPLBall 2 U₁ ∧ IsPLBall 2 U₂ ∧ IsPLBall 2 U₃ ∧
      U₁ ∪ U₂ ∪ U₃ = D ∧ U₁ ∩ U₂ = A ∧ U₂ ∩ U₃ = C ∧ Disjoint U₁ U₃ ∧
      Nonempty (SourceData U₁ U₂ U₃ A C g) := by
  let S := sourceCell hD
  obtain ⟨D₁, D₂, D₃, hcover, hinter₁₂, hinter₂₃,
      hA₁, hA₂, hC₂, hC₃, hdis, _, _, _, _, _, hpair₁, _⟩ :=
    S.exists_three_cells_of_two_disjoint_crosscuts hA hC hAC hcutA hcutC
  refine ⟨D₁.domain, D₂.domain, D₃.domain,
    D₁.isPLBall_domain, D₂.isPLBall_domain, D₃.isPLBall_domain,
    hcover, hinter₁₂, hinter₂₃, hdis, ?_⟩
  exact exists_cross_glue_source D₁.isPLBall_domain D₂.isPLBall_domain D₃.isPLBall_domain
    hA hAC hpair₁.fst hA₁ hA₂ hC₂ hC₃ hg

private theorem chart_image_inter_preimage
    {P U Z : Set Plane} {a : Plane → Plane} (ha : IsPLHomeomorphOn a P U) :
    a '' (P ∩ a ⁻¹' Z) = U ∩ Z := by
  apply Subset.antisymm
  · rintro _ ⟨x, hx, rfl⟩
    exact ⟨ha.bijOn.mapsTo hx.1, hx.2⟩
  · rintro y ⟨hyU, hyZ⟩
    obtain ⟨x, hx, hxy⟩ := ha.bijOn.surjOn hyU
    refine ⟨x, ⟨hx, ?_⟩, hxy⟩
    change a x ∈ Z
    rw [hxy]
    exact hyZ

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Use both actual source gluings to paste the original target map
on its actual preimage domain.  Both seams and the complete image
are preserved, without any target-map value on the missing cap. -/
theorem SourceData.exists_actual_target_map
    {U₁ U₂ U₃ A C Z : Set Plane} {g : Plane → Plane}
    (R : SourceData U₁ U₂ U₃ A C g)
    (hU₁ : IsPolyhedron U₁) (hU₂ : IsPolyhedron U₂) (hU₃ : IsPolyhedron U₃)
    (hZ : IsPolyhedron Z) (hAZ : A ⊆ Z) (hCZ : C ⊆ Z)
    {f : Plane → F} (hf : IsPiecewiseAffineOn f Z) (hmatch : EqOn f (f ∘ g) A) :
    ∃ (X Y : Set Plane) (H G : Plane → F),
      X = (R.P ∩ R.f₁ ⁻¹' Z) ∪ (R.Q ∩ R.f₂ ⁻¹' Z) ∧
      Y = (R.P' ∩ R.h ⁻¹' X) ∪ (R.Q' ∩ R.f₃ ⁻¹' Z) ∧
      IsPolyhedron X ∧ IsPolyhedron Y ∧
      IsPiecewiseAffineOn H X ∧ IsPiecewiseAffineOn G Y ∧
      EqOn H (f ∘ R.f₁) (R.P ∩ R.f₁ ⁻¹' Z) ∧
      EqOn H (f ∘ R.f₂) (R.Q ∩ R.f₂ ⁻¹' Z) ∧
      EqOn G (H ∘ R.h) (R.P' ∩ R.h ⁻¹' X) ∧
      EqOn G (f ∘ R.f₃) (R.Q' ∩ R.f₃ ⁻¹' Z) ∧
      G '' Y = f '' ((U₁ ∪ U₂ ∪ U₃) ∩ Z) := by
  obtain ⟨H, hP₀, hQ₀, hmeet, hH, hH₁, hH₂, hHimage⟩ :=
    exists_partial_target_pasting hU₁ hU₂ hZ R.map_left R.map_middle
      R.first_seam R.first_left_image R.first_right_image hAZ hCZ hf hmatch
  let X := (R.P ∩ R.f₁ ⁻¹' Z) ∪ (R.Q ∩ R.f₂ ⁻¹' Z)
  have hX : IsPolyhedron X := hP₀.union hQ₀
  have hXsub : X ⊆ R.P ∪ R.Q :=
    union_subset (inter_subset_left.trans subset_union_left)
      (inter_subset_left.trans subset_union_right)
  let Y₁ := R.P' ∩ R.h ⁻¹' X
  let Y₂ := R.Q' ∩ R.f₃ ⁻¹' Z
  have hY₁ : IsPolyhedron Y₁ :=
    isPolyhedron_chart_domain R.map_first R.first_ball.isPolyhedron hX
  have hY₂ : IsPolyhedron Y₂ := isPolyhedron_chart_domain R.map_right hU₃ hZ
  have hcompat : EqOn (H ∘ R.h) (f ∘ R.f₃) (Y₁ ∩ Y₂) := by
    intro x hx
    have hxseam : x ∈ R.P' ∩ R.Q' := ⟨hx.1.1, hx.2.1⟩
    have hxA' : R.h x ∈ R.A' := R.final_left_image.subset ⟨x, hxseam, rfl⟩
    have hfxA : R.f₂ (R.h x) ∈ A := R.remaining_map.bijOn.mapsTo hxA'
    change H (R.h x) = f (R.f₃ x)
    rw [R.final_seam hxseam]
    exact (hH₂ ⟨R.remaining_subset hxA', hAZ hfxA⟩).trans (hmatch hfxA)
  let G := Y₁.piecewise (H ∘ R.h) (f ∘ R.f₃)
  have hG₁ : EqOn G (H ∘ R.h) Y₁ := Y₁.piecewise_eqOn _ _
  have hG₂ : EqOn G (f ∘ R.f₃) Y₂ := by
    intro x hx
    by_cases hx₁ : x ∈ Y₁
    · exact (hG₁ hx₁).trans (hcompat ⟨hx₁, hx⟩)
    · exact Y₁.piecewise_eq_of_notMem _ _ hx₁
  have hhX : R.h '' Y₁ = X :=
    (chart_image_inter_preimage R.map_first).trans (inter_eq_right.mpr hXsub)
  have hf₃Z : R.f₃ '' Y₂ = U₃ ∩ Z := chart_image_inter_preimage R.map_right
  have hGleft : IsPiecewiseAffineOn G Y₁ :=
    (hH.comp R.map_first.isPiecewiseAffineOn).congr hG₁
  have hGright : IsPiecewiseAffineOn G Y₂ :=
    (hf.comp R.map_right.isPiecewiseAffineOn).congr hG₂
  refine ⟨X, Y₁ ∪ Y₂, H, G, rfl, rfl, hX, hY₁.union hY₂, hH,
    hGleft.union_of_isClosed hGright hY₁.isClosed hY₂.isClosed,
    hH₁, hH₂, hG₁, hG₂, ?_⟩
  calc
    G '' (Y₁ ∪ Y₂) = G '' Y₁ ∪ G '' Y₂ := image_union G Y₁ Y₂
    _ = (H ∘ R.h) '' Y₁ ∪ (f ∘ R.f₃) '' Y₂ :=
      congrArg₂ (· ∪ ·) (Set.image_congr hG₁) (Set.image_congr hG₂)
    _ = H '' X ∪ f '' (U₃ ∩ Z) := by rw [image_comp, image_comp, hhX, hf₃Z]
    _ = f '' ((U₁ ∪ U₂) ∩ Z) ∪ f '' (U₃ ∩ Z) := by rw [hHimage]
    _ = f '' (((U₁ ∪ U₂) ∩ Z) ∪ (U₃ ∩ Z)) := (image_union f _ _).symm
    _ = f '' ((U₁ ∪ U₂ ∪ U₃) ∩ Z) := congrArg (f '' ·) (union_inter_distrib_right _ _ _).symm

/-- From the actual two source crosscuts and the actual target map,
produce both actual disk gluings and the actual partially defined
cross-reglued map.  The original target image is retained exactly. -/
theorem exists_actual_crosscut_target_map
    {D A C Z : Set Plane} (hD : IsPLBall 2 D)
    (hA : IsPLBall 1 A) (hC : IsPLBall 1 C) (hAC : Disjoint A C)
    {a₀ a₁ c₀ c₁ : Plane}
    (hcutA : Schoenflies.IsCrosscut (frontier D) A a₀ a₁)
    (hcutC : Schoenflies.IsCrosscut (frontier D) C c₀ c₁)
    {g : Plane → Plane} (hg : IsPLHomeomorphOn g A C)
    (hZ : IsPolyhedron Z) (hZD : Z ⊆ D) (hAZ : A ⊆ Z) (hCZ : C ⊆ Z)
    {f : Plane → F} (hf : IsPiecewiseAffineOn f Z) (hmatch : EqOn f (f ∘ g) A) :
    ∃ (U₁ U₂ U₃ : Set Plane) (R : SourceData U₁ U₂ U₃ A C g)
      (X Y : Set Plane) (H G : Plane → F),
      IsPLBall 2 U₁ ∧ IsPLBall 2 U₂ ∧ IsPLBall 2 U₃ ∧
      U₁ ∪ U₂ ∪ U₃ = D ∧ U₁ ∩ U₂ = A ∧ U₂ ∩ U₃ = C ∧ Disjoint U₁ U₃ ∧
      X = (R.P ∩ R.f₁ ⁻¹' Z) ∪ (R.Q ∩ R.f₂ ⁻¹' Z) ∧
      Y = (R.P' ∩ R.h ⁻¹' X) ∪ (R.Q' ∩ R.f₃ ⁻¹' Z) ∧
      IsPolyhedron X ∧ IsPolyhedron Y ∧
      IsPiecewiseAffineOn H X ∧ IsPiecewiseAffineOn G Y ∧
      EqOn H (f ∘ R.f₁) (R.P ∩ R.f₁ ⁻¹' Z) ∧
      EqOn H (f ∘ R.f₂) (R.Q ∩ R.f₂ ⁻¹' Z) ∧
      EqOn G (H ∘ R.h) (R.P' ∩ R.h ⁻¹' X) ∧
      EqOn G (f ∘ R.f₃) (R.Q' ∩ R.f₃ ⁻¹' Z) ∧ G '' Y = f '' Z := by
  obtain ⟨U₁, U₂, U₃, hU₁, hU₂, hU₃, hcover, h₁₂, h₂₃, h₁₃, ⟨R⟩⟩ :=
    exists_source_data_of_crosscuts hD hA hC hAC hcutA hcutC hg
  obtain ⟨X, Y, H, G, hX, hY, hXp, hYp, hH, hG, hH₁, hH₂, hG₁, hG₂, himage⟩ :=
    R.exists_actual_target_map hU₁.isPolyhedron hU₂.isPolyhedron hU₃.isPolyhedron
      hZ hAZ hCZ hf hmatch
  refine ⟨U₁, U₂, U₃, R, X, Y, H, G, hU₁, hU₂, hU₃, hcover, h₁₂, h₂₃, h₁₃,
    hX, hY, hXp, hYp, hH, hG, hH₁, hH₂, hG₁, hG₂, ?_⟩
  rwa [hcover, inter_eq_right.mpr hZD] at himage

end RauzyN4.ReturningArcCrossGlue
