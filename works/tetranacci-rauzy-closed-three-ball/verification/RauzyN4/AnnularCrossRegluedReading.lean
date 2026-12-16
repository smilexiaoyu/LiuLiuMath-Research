import RauzyN4.ReturningArcChartedPasting
import RauzyN4.AnnularCrossSeamReading
import RauzyN4.AnnularArcStraightening

/-!
The four page classes are determined by the actual old map and the
two actual cross-gluings.  Source charts are restricted to the old
punctured domain before they are used.  There is no target cap.
-/

noncomputable section
open Set Topology Classical Metric
open scoped Manifold
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear

namespace RauzyN4.AnnularCrossRegluedReading

open RauzyN4.AnnularNormalization RauzyN4.AnnularCrossSeamReading
open RauzyN4.ReturningArcCrossGlue RauzyN4.ReturningArcHolePreservation
open RauzyN4.ReturningArcFiberReindex RauzyN4.ReturningArcPLPasting
open RauzyN4.ReturningAnnulusSource

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6500000

universe u
local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "Model" => (ℝ × ℝ) × ℝ

private theorem partial_chart {P U Z : Set Plane} {f : Plane → Plane}
    (hf : IsPLHomeomorphOn f P U) (hU : IsPolyhedron U) (hZ : IsPolyhedron Z) :
    IsPLHomeomorphOn f (P ∩ f ⁻¹' Z) (U ∩ Z) := by
  have hP := isPolyhedron_chart_domain hf hU hZ
  apply isPLHomeomorphOn_of_isPiecewiseAffineOn_of_bijOn hP
    (hf.isPiecewiseAffineOn.mono_of_isPolyhedron hP inter_subset_left)
  refine ⟨fun x hx => ⟨hf.bijOn.mapsTo hx.1, hx.2⟩,
    hf.bijOn.injOn.mono inter_subset_left, ?_⟩
  rintro y ⟨hyU, hyZ⟩
  obtain ⟨x, hx, hxy⟩ := hf.bijOn.surjOn hyU
  refine ⟨x, ⟨hx, ?_⟩, hxy⟩
  change f x ∈ Z
  rw [hxy]
  exact hyZ

private theorem first_partial_seam
    {W₁ W₂ W₃ A C Z : Set Plane} {g : Plane → Plane}
    (S : SourceData W₁ W₂ W₃ A C g) (hAZ : A ⊆ Z) (hCZ : C ⊆ Z) :
    (S.P ∩ S.f₁ ⁻¹' Z) ∩ (S.Q ∩ S.f₂ ⁻¹' Z) = S.P ∩ S.Q := by
  apply Subset.antisymm
  · exact fun x hx => ⟨hx.1.1, hx.2.1⟩
  · intro x hx
    exact ⟨⟨hx.1, hAZ (S.first_left_image.subset ⟨x, hx, rfl⟩)⟩,
      hx.2, hCZ (S.first_right_image.subset ⟨x, hx, rfl⟩)⟩

private theorem final_partial_seam
    {W₁ W₂ W₃ A C Z : Set Plane} {g : Plane → Plane}
    (S : SourceData W₁ W₂ W₃ A C g) (hAZ : A ⊆ Z) (hCZ : C ⊆ Z) :
    (S.P' ∩ S.h ⁻¹' firstDomain S Z) ∩ (S.Q' ∩ S.f₃ ⁻¹' Z) = S.P' ∩ S.Q' := by
  apply Subset.antisymm
  · exact fun x hx => ⟨hx.1.1, hx.2.1⟩
  · intro x hx
    have hxA := S.final_left_image.subset ⟨x, hx, rfl⟩
    exact ⟨⟨hx.1, Or.inr ⟨S.remaining_subset hxA,
        hAZ (S.remaining_map.bijOn.mapsTo hxA)⟩⟩,
      hx.2, hCZ (S.final_right_image.subset ⟨x, hx, rfl⟩)⟩

private theorem remaining_partial_arc
    {W₁ W₂ W₃ A C Z : Set Plane} {g : Plane → Plane}
    (S : SourceData W₁ W₂ W₃ A C g) (hAZ : A ⊆ Z) :
    S.A' = Function.invFunOn S.f₂ (S.Q ∩ S.f₂ ⁻¹' Z) '' A := by
  have hA'Q : S.A' ⊆ S.Q ∩ S.f₂ ⁻¹' Z := fun x hx =>
    ⟨S.remaining_subset hx, hAZ (S.remaining_map.bijOn.mapsTo hx)⟩
  have hinj : InjOn S.f₂ (S.Q ∩ S.f₂ ⁻¹' Z) :=
    S.map_middle.bijOn.injOn.mono inter_subset_left
  apply Subset.antisymm
  · intro x hx
    exact ⟨S.f₂ x, S.remaining_map.bijOn.mapsTo hx,
      hinj.leftInvOn_invFunOn (hA'Q hx)⟩
  · rintro x ⟨a, ha, rfl⟩
    obtain ⟨x, hx, hxa⟩ := S.remaining_map.bijOn.surjOn ha
    rw [← hxa, hinj.leftInvOn_invFunOn (hA'Q hx)]
    exact hx

private theorem mem_closure_interior_inter {V Z : Set Plane}
    (hV : IsPLBall 2 V) {x : Plane} (hxV : x ∈ V) (hxZ : x ∈ interior Z) :
    x ∈ closure (interior (V ∩ Z)) := by
  have hxcl : x ∈ closure (interior V) := by
    rw [IsPLBall.closure_interior (n := 1) hV]
    exact hxV
  rw [mem_closure_iff_nhds]
  intro O hO
  obtain ⟨y, hyOZ, hyV⟩ := mem_closure_iff_nhds.mp hxcl (O ∩ interior Z)
    (Filter.inter_mem hO (isOpen_interior.mem_nhds hxZ))
  refine ⟨y, hyOZ.1, ?_⟩
  rw [interior_inter]
  exact ⟨hyV, hyOZ.2⟩

private theorem false_of_open_inter_subset
    {O W V K : Set Plane} {x : Plane} (hO : IsOpen O) (hxO : x ∈ O)
    (hxcl : x ∈ closure (interior V))
    (hOW : O ∩ V ⊆ W) (hWV : W ∩ V ⊆ K) (hK : interior K = ∅) : False := by
  obtain ⟨z, hzO, hzV⟩ := mem_closure_iff.mp hxcl O hO hxO
  have hsub : O ∩ interior V ⊆ K := fun w hw =>
    hWV ⟨hOW ⟨hw.1, interior_subset hw.2⟩, interior_subset hw.2⟩
  have hzK : z ∈ interior K :=
    interior_maximal hsub (hO.inter isOpen_interior) ⟨hzO, hzV⟩
  rw [hK] at hzK
  exact hzK

private theorem two_sided_of_proper
    {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    (D : FiniteSurfaceMap M) {Bd : Set M}
    (hproper : D.domain ∩ (⇑D) ⁻¹' Bd = frontier D.domain)
    (hnormal : ∀ y ∈ doublePointSet D D.domain,
      ∃ e ∈ atlas (EuclideanSpace ℝ (Fin 3)) M, y ∈ e.source ∧
        HasPLNormalDoubleCrossingAt (e ∘ D) (D.domain ∩ (⇑D) ⁻¹' e.source)
          (e '' (e.source ∩ Bd)) (e y))
    {y : M} (hy : y ∈ doublePointSet D D.domain) (hyBd : y ∉ Bd) :
    ∃ e ∈ atlas (EuclideanSpace ℝ (Fin 3)) M, y ∈ e.source ∧
      HasPLTwoSidedDoubleCrossingAt (e ∘ D) (D.domain ∩ (⇑D) ⁻¹' e.source) (e y) := by
  obtain ⟨e, he, hye, hcross⟩ := hnormal y hy
  refine ⟨e, he, hye, ?_⟩
  rcases hcross with ⟨hmem, _⟩ | ⟨_, hdouble⟩
  · obtain ⟨z, ⟨hzsrc, hzBd⟩, hze⟩ := hmem
    exact (hyBd ((e.injOn hzsrc hye hze) ▸ hzBd)).elim
  · apply hdouble.hasPLTwoSidedDoubleCrossingAt (by simp)
    rintro x ⟨⟨hxdom, hxsrc⟩, hxy⟩
    have hxDy : D x = y := e.injOn hxsrc hye hxy
    have hxint : x ∈ interior D.domain := by
      by_contra hxnot
      have hxf : x ∈ frontier D.domain :=
        (mem_frontier_iff_notMem_interior hxdom).mpr hxnot
      exact hyBd (hxDy ▸ (hproper.symm.subset hxf).2)
    have hdomnhds : D.domain ∈ 𝓝 x := mem_interior_iff_mem_nhds.mp hxint
    have hcont : ContinuousAt D x := (D.continuousOn x hxdom).continuousAt hdomnhds
    exact mem_interior_iff_mem_nhds.mpr
      (Filter.inter_mem hdomnhds (hcont (e.open_source.mem_nhds hxsrc)))


private theorem exists_reading_quarter {M : Type u} [TopologicalSpace M]
    [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {chart : (ℝ × ℝ) × ℝ → M}
    (hPL : PLSeamTubeChart M chart) (hchart : ContinuousOn chart spliceCylinder)
    (hinjc : InjOn chart spliceCylinder) {G : Plane → M} {Dom : Set Plane}
    (hDompoly : IsPolyhedron Dom) (hGpl : IsPLOn 2 3 G Dom)
    {J₁ J₂ : Set (EuclideanSpace ℝ (Fin 2))}
    (hJ : Dom ∩ G ⁻¹' (chart '' spliceCore) = J₁ ∪ J₂) (hJ₁ : IsClosed J₁)
    (hJ₂ : IsClosed J₂) (hJJ : Disjoint J₁ J₂) (hinj₁ : InjOn (G) J₁) (hinj₂ : InjOn (G) J₂)
    (hsurj₁ : chart '' spliceCore ⊆ G '' J₁) (hsurj₂ : chart '' spliceCore ⊆ G '' J₂)
    (huniq : ∀ x ∈ Dom, ∀ y ∈ Dom, G x = G y →
      G x ∈ chart '' (crossingFigure \ spliceCore) → x = y)
    (himage : ∀ x ∈ Dom, G x ∈ chart '' spliceCylinder → G x ∈ chart '' crossingFigure)
    (hsurj : chart '' crossingFigure ⊆ G '' Dom) {BdM : Set M}
    (htube : chart '' spliceCylinder ∩ BdM = chart '' spliceEndDisks)
    (hfront : ∀ x ∈ frontier Dom, G x ∈ BdM)
    (hbd : ∀ x ∈ Dom, G x ∈ BdM → G x ∈ chart '' (crossingFigure \ spliceCore) →
      x ∈ frontier Dom)
    (h1 : J₁ ⊆ crossSeamPage chart G Dom 1) (h0 : J₁ ⊆ crossSeamPage chart G Dom 0)
    (h2 : J₂ ⊆ crossSeamPage chart G Dom 2) (h3 : J₂ ⊆ crossSeamPage chart G Dom 3)
    {D : Set Plane} (hD : IsPLBall 2 D) {χ : Source → Plane}
    (hχcap : IsPLHomeomorphOn χ capped D) (hχ : IsPLHomeomorphOn χ annulus Dom)
    (havoid : Disjoint (G '' (χ '' late)) (chart '' spliceCylinder)) :
    Nonempty (ChartedReading Dom G (chart ∘ crossQuarterTurn)) := by
  obtain ⟨hPL'⟩ := nonempty_plSeamTubeChart_comp_crossQuarterTurn hPL
  have hcore : (chart ∘ crossQuarterTurn) '' spliceCore = chart '' spliceCore := by
    rw [image_comp, image_crossQuarterTurn_spliceCore]
  have hfig : (chart ∘ crossQuarterTurn) '' crossingFigure = chart '' crossingFigure := by
    rw [image_comp, image_crossQuarterTurn_crossingFigure]
  have hcyl : (chart ∘ crossQuarterTurn) '' spliceCylinder = chart '' spliceCylinder := by
    rw [image_comp, image_crossQuarterTurn_spliceCylinder]
  have hend : (chart ∘ crossQuarterTurn) '' spliceEndDisks = chart '' spliceEndDisks := by
    rw [image_comp, image_crossQuarterTurn_spliceEndDisks]
  have hfc : (chart ∘ crossQuarterTurn) '' (crossingFigure \ spliceCore) =
      chart '' (crossingFigure \ spliceCore) := by
    rw [image_comp, image_sdiff injective_crossQuarterTurn, image_crossQuarterTurn_crossingFigure,
      image_crossQuarterTurn_spliceCore]
  refine exists_reading_of_crossSeamPage hPL'
    (hchart.comp continuous_crossQuarterTurn.continuousOn mapsTo_crossQuarterTurn_spliceCylinder)
    (hinjc.comp injective_crossQuarterTurn.injOn mapsTo_crossQuarterTurn_spliceCylinder)
    hDompoly hGpl (by rw [hcore]; exact hJ) hJ₁ hJ₂ hJJ hinj₁ hinj₂ (by rw [hcore]; exact hsurj₁)
    (by rw [hcore]; exact hsurj₂) (by rw [hfc]; exact huniq)
    (by rw [hcyl, hfig]; exact himage) (by rw [hfig]; exact hsurj) (by rw [hcyl, hend]; exact htube)
    hfront (by rw [hfc]; exact hbd) ?_ ?_ ?_ ?_ hD hχcap hχ (by rw [hcyl]; exact havoid)
  · rw [crossSeamPage_comp_crossQuarterTurn]
    exact h1
  · rw [crossSeamPage_comp_crossQuarterTurn]
    exact h0
  · rw [crossSeamPage_comp_crossQuarterTurn]
    exact h2
  · rw [crossSeamPage_comp_crossQuarterTurn]
    exact h3


/-- The actual old branch and exact two cross-gluings determine the
new adjacent page pairing.  All source charts below are restrictions
of the already constructed source charts to the actual punctured source. -/
theorem exists_reading_of_actual_cross_gluing
    {M : Type u} [TopologicalSpace M] [T2Space M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    (D : FiniteSurfaceMap M) {W₁ W₂ W₃ A C : Set Plane} {g : Plane → Plane}
    (S : SourceData W₁ W₂ W₃ A C g)
    (hcover : D.domain ⊆ W₁ ∪ W₂ ∪ W₃)
    (h₁₂ : W₁ ∩ W₂ = A) (h₂₃ : W₂ ∩ W₃ = C) (h₁₃ : Disjoint W₁ W₃)
    (hA : IsPLBall 1 A) (hC : IsPLBall 1 C) (hAC : Disjoint A C)
    (hg : IsPLHomeomorphOn g A C) (hcompat : EqOn (⇑D) (⇑D ∘ g) A)
    {BdM Γ U : Set M} {chart : Model → M}
    (hpre : D.domain ∩ (⇑D) ⁻¹' Γ = A ∪ C)
    (hcard : ∀ y, (D.domain ∩ (⇑D) ⁻¹' {y}).encard ≤ 2)
    (hproper : D.domain ∩ (⇑D) ⁻¹' BdM = frontier D.domain)
    (hnormal : ∀ y ∈ doublePointSet D D.domain,
      ∃ e ∈ atlas (EuclideanSpace ℝ (Fin 3)) M, y ∈ e.source ∧
        HasPLNormalDoubleCrossingAt (e ∘ D) (D.domain ∩ (⇑D) ⁻¹' e.source)
          (e '' (e.source ∩ BdM)) (e y))
    (T : CrossSeamTubeCore chart (D '' D.domain) (doublePointSet D D.domain) Γ U)
    (hchart : PLSeamTubeChart M chart)
    (htubeBdM : chart '' spliceCylinder ∩ BdM = chart '' spliceEndDisks)
    {H G : Plane → M}
    (hHleft : EqOn H (⇑D ∘ S.f₁) (S.P ∩ S.f₁ ⁻¹' D.domain))
    (hHright : EqOn H (⇑D ∘ S.f₂) (S.Q ∩ S.f₂ ⁻¹' D.domain))
    (hGleft : EqOn G (H ∘ S.h) (S.P' ∩ S.h ⁻¹' firstDomain S D.domain))
    (hGright : EqOn G (⇑D ∘ S.f₃) (S.Q' ∩ S.f₃ ⁻¹' D.domain))
    (hGpl : IsPLOn 2 3 G (finalDomain S D.domain))
    (hGproper : finalDomain S D.domain ∩ G ⁻¹' BdM = frontier (finalDomain S D.domain))
    {χ : Source → Plane}
    (hχcap : IsPLHomeomorphOn χ capped (S.P' ∪ S.Q'))
    (hχ : IsPLHomeomorphOn χ annulus (finalDomain S D.domain))
    (havoid : Disjoint (G '' (χ '' late)) (chart '' spliceCylinder)) :
    Nonempty (ChartedReading (finalDomain S D.domain) G chart) ∨
      Nonempty (ChartedReading (finalDomain S D.domain) G (chart ∘ crossQuarterTurn)) := by
  have hAZ : A ⊆ D.domain := fun x hx => (hpre.symm.subset (Or.inl hx)).1
  have hCZ : C ⊆ D.domain := fun x hx => (hpre.symm.subset (Or.inr hx)).1
  let U₁ := W₁ ∩ D.domain
  let U₂ := W₂ ∩ D.domain
  let U₃ := W₃ ∩ D.domain
  let P := S.P ∩ S.f₁ ⁻¹' D.domain
  let Q := S.Q ∩ S.f₂ ⁻¹' D.domain
  let X := firstDomain S D.domain
  let P' := S.P' ∩ S.h ⁻¹' X
  let Q' := S.Q' ∩ S.f₃ ⁻¹' D.domain
  let Y := finalDomain S D.domain
  let A' := S.A'
  let f₁ := S.f₁
  let f₂ := S.f₂
  let f₃ := S.f₃
  let h := S.h
  have hW₁ : IsPLBall 2 W₁ := S.left_ball.of_isPLHomeomorphOn S.map_left
  have hW₂ : IsPLBall 2 W₂ := S.middle_ball.of_isPLHomeomorphOn S.map_middle
  have hW₃ : IsPLBall 2 W₃ := S.outer_right_ball.of_isPLHomeomorphOn S.map_right
  have hPpoly : IsPolyhedron P :=
    isPolyhedron_chart_domain S.map_left hW₁.isPolyhedron D.domainData.isPolyhedron
  have hQpoly : IsPolyhedron Q :=
    isPolyhedron_chart_domain S.map_middle hW₂.isPolyhedron D.domainData.isPolyhedron
  have hXpoly : IsPolyhedron X := hPpoly.union hQpoly
  have hP'poly : IsPolyhedron P' :=
    isPolyhedron_chart_domain S.map_first S.first_ball.isPolyhedron hXpoly
  have hQ'poly : IsPolyhedron Q' :=
    isPolyhedron_chart_domain S.map_right hW₃.isPolyhedron D.domainData.isPolyhedron
  have hYpoly : IsPolyhedron Y := hP'poly.union hQ'poly
  have hf₁ : IsPLHomeomorphOn f₁ P U₁ :=
    partial_chart S.map_left hW₁.isPolyhedron D.domainData.isPolyhedron
  have hf₂ : IsPLHomeomorphOn f₂ Q U₂ :=
    partial_chart S.map_middle hW₂.isPolyhedron D.domainData.isPolyhedron
  have hf₃ : IsPLHomeomorphOn f₃ Q' U₃ :=
    partial_chart S.map_right hW₃.isPolyhedron D.domainData.isPolyhedron
  have hXsub : X ⊆ S.P ∪ S.Q :=
    union_subset (inter_subset_left.trans subset_union_left)
      (inter_subset_left.trans subset_union_right)
  have hh : IsPLHomeomorphOn h P' X := by
    have hh' := partial_chart S.map_first S.first_ball.isPolyhedron hXpoly
    rw [inter_eq_right.mpr hXsub] at hh'
    exact hh'
  have hHdomain : X = P ∪ Q := rfl
  have hGdomain : Y = P' ∪ Q' := rfl
  have hfirst : P ∩ Q = S.P ∩ S.Q := first_partial_seam S hAZ hCZ
  have hfinal : P' ∩ Q' = S.P' ∩ S.Q' := final_partial_seam S hAZ hCZ
  have hf₁seam : f₁ '' (P ∩ Q) = A := by
    rw [hfirst]
    exact S.first_left_image
  have hf₂seam : f₂ '' (P ∩ Q) = C := by
    rw [hfirst]
    exact S.first_right_image
  have hhseam : h '' (P' ∩ Q') = A' := by
    rw [hfinal]
    exact S.final_left_image
  have hf₃seam : f₃ '' (P' ∩ Q') = C := by
    rw [hfinal]
    exact S.final_right_image
  have hA'def : A' = Function.invFunOn f₂ Q '' A := remaining_partial_arc S hAZ
  have hA'seam : Disjoint A' (P ∩ Q) := by
    rw [hfirst]
    exact S.remaining_disjoint
  have hH₁ : EqOn H (⇑D ∘ f₁) P := hHleft
  have hH₂ : EqOn H (⇑D ∘ f₂) Q := hHright
  have hGH : EqOn G (H ∘ h) P' := hGleft
  have hG₃ : EqOn G (⇑D ∘ f₃) Q' := hGright
  have hdomains : U₁ ∪ U₂ ∪ U₃ = D.domain := by
    apply Subset.antisymm
    · rintro x ((hx | hx) | hx) <;> exact hx.2
    · intro x hx
      rcases hcover hx with (hx₁ | hx₂) | hx₃
      · exact Or.inl (Or.inl ⟨hx₁, hx⟩)
      · exact Or.inl (Or.inr ⟨hx₂, hx⟩)
      · exact Or.inr ⟨hx₃, hx⟩
  have hinter₁₂ : U₁ ∩ U₂ = A := by
    apply Subset.antisymm
    · exact fun x hx => h₁₂.subset ⟨hx.1.1, hx.2.1⟩
    · intro x hx
      have hxW := h₁₂.symm.subset hx
      exact ⟨⟨hxW.1, hAZ hx⟩, hxW.2, hAZ hx⟩
  have hinter₂₃ : U₂ ∩ U₃ = C := by
    apply Subset.antisymm
    · exact fun x hx => h₂₃.subset ⟨hx.1.1, hx.2.1⟩
    · intro x hx
      have hxW := h₂₃.symm.subset hx
      exact ⟨⟨hxW.1, hCZ hx⟩, hxW.2, hCZ hx⟩
  have hdisj₁₃ : Disjoint U₁ U₃ := h₁₃.mono inter_subset_left inter_subset_left
  have hU₁c : IsClosed U₁ := hW₁.isPolyhedron.isClosed.inter D.domainData.isPolyhedron.isClosed
  have hU₂c : IsClosed U₂ := hW₂.isPolyhedron.isClosed.inter D.domainData.isPolyhedron.isClosed
  have hU₃c : IsClosed U₃ := hW₃.isPolyhedron.isClosed.inter D.domainData.isPolyhedron.isClosed
  have hPc : IsClosed P := hPpoly.isClosed
  have hQc : IsClosed Q := hQpoly.isClosed
  have hP'c : IsClosed P' := hP'poly.isClosed
  have hQ'c : IsClosed Q' := hQ'poly.isClosed
  have hU₁cl : ∀ x ∈ U₁, x ∈ interior D.domain → x ∈ closure (interior U₁) :=
    fun x hx hxi => mem_closure_interior_inter hW₁ hx.1 hxi
  have hU₂cl : ∀ x ∈ U₂, x ∈ interior D.domain → x ∈ closure (interior U₂) :=
    fun x hx hxi => mem_closure_interior_inter hW₂ hx.1 hxi
  have hU₃cl : ∀ x ∈ U₃, x ∈ interior D.domain → x ∈ closure (interior U₃) :=
    fun x hx hxi => mem_closure_interior_inter hW₃ hx.1 hxi
  have hcc := T.continuousOn_chart
  have hci := T.injOn_chart
  have hcore : chart '' spliceCore = Γ := T.image_spliceCore
  have hfig : chart '' crossingFigure = D '' D.domain ∩ chart '' spliceCylinder :=
    T.image_crossingFigure
  have hΓdouble : Γ ⊆ doublePointSet D D.domain :=
    fun y hy => (T.double_inter_tube.symm.subset hy).1
  have hdps : doublePointSet D D.domain ∩ chart '' spliceCylinder = Γ := by
    apply Subset.antisymm
    · exact fun y hy => T.double_inter_tube.subset ⟨hy.1, T.image_subset_tube hy.2⟩
    · intro y hy
      refine ⟨hΓdouble hy, ?_⟩
      rw [← hcore] at hy
      exact image_mono spliceCore_subset_spliceCylinder hy
  have hopen := isOpen_image_crossSeamBox hcc hci
  have hDdom := D.domainData.isPolyhedron.isCompact
  have hDc := D.continuousOn
  have hGdom := hYpoly.isCompact
  have hGc : ContinuousOn G Y := fun x hx => (hGpl x hx).continuousWithinAt
  have hAcl := hA.isPolyhedron.isClosed
  have hCcl := hC.isPolyhedron.isClosed
  have hr := reindex_bijOn S h₁₂ h₂₃ h₁₃ hcover hAZ hCZ
  have hGeq := target_eq_reindex S hAZ hCZ hHleft hHright hGleft hGright
  have hGimage : G '' Y = D '' D.domain := by
    calc
      G '' Y = (⇑D ∘ reindex S) '' Y := image_congr fun x hx => hGeq hx
      _ = D '' D.domain := by rw [image_comp, hr.image_eq]
  have hGim : G '' Y ⊆ D '' D.domain := hGimage.subset
  have hGdps : doublePointSet G Y = doublePointSet D D.domain :=
    (doublePointSet_congr hGeq).trans (doublePointSet_comp_of_bijOn hr)
  have hU₁D : U₁ ⊆ D.domain := by
    rw [← hdomains]
    exact subset_union_left.trans subset_union_left
  have hU₂D : U₂ ⊆ D.domain := by
    rw [← hdomains]
    exact subset_union_right.trans subset_union_left
  have hU₃D : U₃ ⊆ D.domain := by
    rw [← hdomains]
    exact subset_union_right
  have hAU₁ : A ⊆ U₁ := by
    rw [← hinter₁₂]
    exact inter_subset_left
  have hAU₂ : A ⊆ U₂ := by
    rw [← hinter₁₂]
    exact inter_subset_right
  have hCU₂ : C ⊆ U₂ := by
    rw [← hinter₂₃]
    exact inter_subset_left
  have hCU₃ : C ⊆ U₃ := by
    rw [← hinter₂₃]
    exact inter_subset_right
  have hAD : A ⊆ D.domain := hAU₁.trans hU₁D
  have hCD : C ⊆ D.domain := hCU₃.trans hU₃D
  have hAint : interior A = ∅ := hA.interior_eq_empty_of_lt_finrank (by simp)
  have hCint : interior C = ∅ := hC.interior_eq_empty_of_lt_finrank (by simp)
  have hinjA : InjOn (⇑D) A := by
    intro x hx y hy hxy
    by_contra hne
    have hgx := hg.bijOn.mapsTo hx
    refine false_of_three_mem_fiber hcard (hAD hx) (hAD hy) (hCD hgx) hne
      (fun he => disjoint_left.mp hAC hx (by rw [he]; exact hgx))
      (fun he => disjoint_left.mp hAC hy (by rw [he]; exact hgx)) hxy.symm (hcompat hx).symm
  have hinjC : InjOn (⇑D) C := by
    intro x hx y hy hxy
    by_contra hne
    obtain ⟨x', hx', rfl⟩ := hg.bijOn.surjOn hx
    refine false_of_three_mem_fiber hcard (hCD hx) (hCD hy) (hAD hx') hne
      (fun he => disjoint_left.mp hAC hx' (by rw [← he]; exact hx))
      (fun he => disjoint_left.mp hAC hx' (by rw [← he]; exact hy)) hxy.symm (hcompat hx')
  have hAcar : ∀ y ∈ A, D y ∈ Γ := by
    intro y hy
    have hm : y ∈ (D.domain ∩ (⇑D) ⁻¹' Γ) := by
      rw [hpre]
      exact Or.inl hy
    exact hm.2
  have hCcar : ∀ y ∈ C, D y ∈ Γ := by
    intro y hy
    have hm : y ∈ (D.domain ∩ (⇑D) ⁻¹' Γ) := by
      rw [hpre]
      exact Or.inr hy
    exact hm.2
  have hJD : D.domain ∩ ⇑D ⁻¹' (chart '' spliceCore) = A ∪ C := by
    rw [hcore]
    exact hpre
  have hsurjA : chart '' spliceCore ⊆ ⇑D '' A := by
    rw [hcore]
    intro y hy
    obtain ⟨x, hx, -, -, -, hxy, -⟩ := hΓdouble hy
    have hxAC : x ∈ A ∪ C := by
      rw [← hpre]
      exact ⟨hx, by rw [mem_preimage, hxy]; exact hy⟩
    rcases hxAC with hxA | hxC
    · exact ⟨x, hxA, hxy⟩
    · obtain ⟨x', hx', rfl⟩ := hg.bijOn.surjOn hxC
      exact ⟨x', hx', (hcompat hx').trans hxy⟩
  have hsurjC : chart '' spliceCore ⊆ ⇑D '' C := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := hsurjA hy
    exact ⟨g x, hg.bijOn.mapsTo hx, (hcompat hx).symm⟩
  have hnotcore : ∀ y ∈ chart '' (crossingFigure \ spliceCore),
      y ∉ Γ := by
    rintro y ⟨q, hq, rfl⟩ hy
    rw [← hcore] at hy
    exact hq.2 (mem_of_apply_mem_image_of_injOn hci spliceCore_subset_spliceCylinder
      (crossingFigure_subset_spliceCylinder hq.1) hy)
  have hfigcyl : chart '' (crossingFigure \ spliceCore) ⊆ chart '' spliceCylinder :=
    image_mono (sdiff_subset.trans crossingFigure_subset_spliceCylinder)
  have huniqD : ∀ x ∈ D.domain, ∀ y ∈ D.domain, D x = D y →
      D x ∈ chart '' (crossingFigure \ spliceCore) → x = y := by
    intro x hx y hy hxy hm
    by_contra hne
    apply hnotcore _ hm
    rw [← hdps]
    exact ⟨⟨x, hx, y, hy, hne, rfl, hxy.symm⟩, hfigcyl hm⟩
  have himageD : ∀ x ∈ D.domain, D x ∈ chart '' spliceCylinder →
      D x ∈ chart '' crossingFigure := fun x hx hfx => by
    rw [hfig]
    exact ⟨⟨x, hx, rfl⟩, hfx⟩
  have hsurjD : chart '' crossingFigure ⊆ ⇑D '' D.domain := by
    rw [hfig]
    exact inter_subset_left
  have hmidcore : (((0 : ℝ), (0 : ℝ)), (1 / 2 : ℝ)) ∈ spliceCore :=
    ⟨mem_singleton _, by norm_num, by norm_num⟩
  have hmid : chart (((0 : ℝ), (0 : ℝ)), 1 / 2) ∈ Γ := by
    rw [← hcore]
    exact ⟨_, hmidcore, rfl⟩
  have hmidBd : chart (((0 : ℝ), (0 : ℝ)), 1 / 2) ∉ BdM := by
    intro hB
    have hm : chart (((0 : ℝ), (0 : ℝ)), 1 / 2) ∈ chart '' spliceEndDisks := by
      rw [← htubeBdM]
      exact ⟨⟨_, spliceCore_subset_spliceCylinder hmidcore, rfl⟩, hB⟩
    have hq := (mem_of_apply_mem_image_of_injOn hci spliceEndDisks_subset_spliceCylinder
      (spliceCore_subset_spliceCylinder hmidcore) hm).2
    rcases hq with hq | hq <;> norm_num at hq
  obtain ⟨e, -, hze, hcross⟩ := two_sided_of_proper D hproper hnormal
    (hΓdouble hmid) hmidBd
  obtain ⟨k, hAk, hAk2, hCk1, hCk3⟩ := exists_opposite_crossSeamPage hcc hci hDdom hDc hJD hAcl
    hCcl hAC hinjA hinjC hsurjA hsurjC huniqD himageD hsurjD hopen hze hcross
  have hhuD : ∀ i, ∀ x ∈ D.domain, ∀ y ∈ D.domain, D x = D y →
      D x ∈ chart '' crossOpenSheetOf i → x = y := fun i x hx y hy hxy hm =>
    huniqD x hx y hy hxy (image_mono (crossOpenSheetOf_subset_sdiff i) hm)
  have hsuD : ∀ i, chart '' crossOpenSheetOf i ⊆ ⇑D '' D.domain := fun i =>
    (image_mono ((crossOpenSheetOf_subset_sdiff i).trans sdiff_subset)).trans hsurjD
  have hclassD := fun i => crossSeamPage_class hcc hci hDdom hDc hJD hAcl hCcl hAC hinjA hinjC
    hsurjA hsurjC (hhuD i) (hsuD i)
  have hplaceD : ∀ i, crossSeamPage chart D D.domain i ⊆ U₁ ∨
      crossSeamPage chart D D.domain i ⊆ U₂ ∨ crossSeamPage chart D D.domain i ⊆ U₃ :=
    fun i => crossSeamPage_subset_of_three_closed hcc hci hDdom hDc hJD (hhuD i) (hsuD i) hU₁c
      hU₂c hU₃c hdomains.symm.subset (by rw [hinter₁₂]; exact subset_union_left)
      (by rw [hinter₂₃]; exact subset_union_right) hdisj₁₃
  have hpick : ∀ i, ∀ y ∈ D.domain ∩ ⇑D ⁻¹' (chart '' crossOpenSheetOf i),
      (y ∈ U₁ → crossSeamPage chart D D.domain i ⊆ U₁) ∧
      (y ∈ U₂ → crossSeamPage chart D D.domain i ⊆ U₂) ∧
      (y ∈ U₃ → crossSeamPage chart D D.domain i ⊆ U₃) := by
    intro i y hy
    have hyZ : y ∈ crossSeamPage chart D D.domain i := subset_closure hy
    have hyAC : y ∉ A ∪ C :=
      disjoint_left.mp (disjoint_inter_preimage_crossOpenSheetOf hci hJD i) hy
    refine ⟨fun hy1 => ?_, fun hy2 => ?_, fun hy3 => ?_⟩
    · rcases hplaceD i with h1 | h2 | h3
      · exact h1
      · exact absurd (Or.inl (hinter₁₂.subset ⟨hy1, h2 hyZ⟩)) hyAC
      · exact absurd (h3 hyZ) (disjoint_left.mp hdisj₁₃ hy1)
    · rcases hplaceD i with h1 | h2 | h3
      · exact absurd (Or.inl (hinter₁₂.subset ⟨h1 hyZ, hy2⟩)) hyAC
      · exact h2
      · exact absurd (Or.inr (hinter₂₃.subset ⟨hy2, h3 hyZ⟩)) hyAC
    · rcases hplaceD i with h1 | h2 | h3
      · exact absurd hy3 (disjoint_left.mp hdisj₁₃ (h1 hyZ))
      · exact absurd (Or.inr (hinter₂₃.subset ⟨h2 hyZ, hy3⟩)) hyAC
      · exact h3
  have hAone : ∀ i, A ⊆ crossSeamPage chart D D.domain i →
      crossSeamPage chart D D.domain i ⊆ U₁ ∨ crossSeamPage chart D D.domain i ⊆ U₂ := by
    intro i hi
    rcases hplaceD i with h1 | h2 | h3
    · exact Or.inl h1
    · exact Or.inr h2
    · obtain ⟨x, hx⟩ := hA.nonempty
      exact absurd (h3 (hi hx)) (disjoint_left.mp hdisj₁₃ (hAU₁ hx))
  have hCone : ∀ i, C ⊆ crossSeamPage chart D D.domain i →
      crossSeamPage chart D D.domain i ⊆ U₂ ∨ crossSeamPage chart D D.domain i ⊆ U₃ := by
    intro i hi
    rcases hplaceD i with h1 | h2 | h3
    · obtain ⟨x, hx⟩ := hC.nonempty
      exact absurd (hCU₃ hx) (disjoint_left.mp hdisj₁₃ (h1 (hi hx)))
    · exact Or.inl h2
    · exact Or.inr h3
  have hfour : ∀ i k : Fin 4, i = k ∨ i = k + 1 ∨ i = k + 2 ∨ i = k + 3 := by decide
  have hAnC : ∀ i, A ⊆ crossSeamPage chart D D.domain i →
      C ⊆ crossSeamPage chart D D.domain i → False := by
    intro i hAi hCi
    obtain ⟨x, hx⟩ := hA.nonempty
    obtain ⟨y, hy⟩ := hC.nonempty
    rcases hclassD i with ⟨-, hd⟩ | ⟨-, hd⟩
    · exact disjoint_left.mp hd hy (hCi hy)
    · exact disjoint_left.mp hd hx (hAi hx)
  have hAonly : ∀ i, A ⊆ crossSeamPage chart D D.domain i → i = k ∨ i = k + 2 := by
    intro i hi
    rcases hfour i k with rfl | rfl | rfl | rfl
    · exact Or.inl rfl
    · exact (hAnC _ hi hCk1).elim
    · exact Or.inr rfl
    · exact (hAnC _ hi hCk3).elim
  have hConly : ∀ i, C ⊆ crossSeamPage chart D D.domain i → i = k + 1 ∨ i = k + 3 := by
    intro i hi
    rcases hfour i k with rfl | rfl | rfl | rfl
    · exact (hAnC _ hAk hi).elim
    · exact Or.inl rfl
    · exact (hAnC _ hAk2 hi).elim
    · exact Or.inr rfl
  have hBox : ∀ y : M, y = chart (((0 : ℝ), (0 : ℝ)), 1 / 2) →
      y ∈ chart '' ((Ioo (-1 : ℝ) 1 ×ˢ Ioo (-1 : ℝ) 1) ×ˢ Ioo (0 : ℝ) 1) := by
    rintro y rfl
    exact ⟨_, ⟨⟨⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩, ⟨by norm_num,
      by norm_num⟩⟩, rfl⟩
  obtain ⟨a₀, ha₀A, ha₀⟩ := hsurjA ⟨_, hmidcore, rfl⟩
  obtain ⟨c₀, hc₀C, hc₀⟩ := hsurjC ⟨_, hmidcore, rfl⟩
  have hmidInterior : ∀ x ∈ D.domain,
      D x = chart (((0 : ℝ), (0 : ℝ)), 1 / 2) → x ∈ interior D.domain := by
    intro x hx hxm
    by_contra hxint
    have hxfr : x ∈ frontier D.domain :=
      (mem_frontier_iff_notMem_interior hx).mpr hxint
    have hxBd : D x ∈ BdM := (hproper.symm.subset hxfr).2
    rw [hxm] at hxBd
    exact hmidBd hxBd
  have ha₀int := hmidInterior a₀ (hAD ha₀A) ha₀
  have hc₀int := hmidInterior c₀ (hCD hc₀C) hc₀
  have hJD' : D.domain ∩ ⇑D ⁻¹' (chart '' spliceCore) = C ∪ A := by rw [hJD, union_comm]
  obtain ⟨OA, hOA, ha₀OA, hOAsub⟩ := exists_isOpen_forall_mem_crossSeamPage hDc hopen himageD
    hJD ⟨k, hAk⟩ ⟨k + 1, hCk1⟩
    (fun i => (hclassD i).elim (fun hi => Or.inl hi.1) fun hi => Or.inr hi.2) ha₀A (hAD ha₀A)
    (hBox _ ha₀)
  obtain ⟨OC, hOC, hc₀OC, hOCsub⟩ := exists_isOpen_forall_mem_crossSeamPage hDc hopen himageD
    hJD' ⟨k + 1, hCk1⟩ ⟨k, hAk⟩
    (fun i => (hclassD i).elim (fun hi => Or.inr hi.2) fun hi => Or.inl hi.1) hc₀C (hCD hc₀C)
    (hBox _ hc₀)
  have hplA : (crossSeamPage chart D D.domain k ⊆ U₁ ∧
      crossSeamPage chart D D.domain (k + 2) ⊆ U₂) ∨
      (crossSeamPage chart D D.domain k ⊆ U₂ ∧
        crossSeamPage chart D D.domain (k + 2) ⊆ U₁) := by
    have hboth : ∀ V, crossSeamPage chart D D.domain k ⊆ V →
        crossSeamPage chart D D.domain (k + 2) ⊆ V → OA ∩ D.domain ⊆ V := by
      intro V hk hk2 y hy
      obtain ⟨i, hi, hyi⟩ := hOAsub y hy
      rcases hAonly i hi with rfl | rfl
      · exact hk hyi
      · exact hk2 hyi
    rcases hAone k hAk with h1 | h1 <;> rcases hAone (k + 2) hAk2 with h2 | h2
    · exact (false_of_open_inter_subset hOA ha₀OA (hU₂cl a₀ (hAU₂ ha₀A) ha₀int)
        (fun y hy => hboth U₁ h1 h2 ⟨hy.1, hU₂D hy.2⟩) hinter₁₂.subset hAint).elim
    · exact Or.inl ⟨h1, h2⟩
    · exact Or.inr ⟨h1, h2⟩
    · exact (false_of_open_inter_subset hOA ha₀OA (hU₁cl a₀ (hAU₁ ha₀A) ha₀int)
        (fun y hy => hboth U₂ h1 h2 ⟨hy.1, hU₁D hy.2⟩)
        (fun y hy => hinter₁₂.subset ⟨hy.2, hy.1⟩) hAint).elim
  have hplC : (crossSeamPage chart D D.domain (k + 1) ⊆ U₂ ∧
      crossSeamPage chart D D.domain (k + 3) ⊆ U₃) ∨
      (crossSeamPage chart D D.domain (k + 1) ⊆ U₃ ∧
        crossSeamPage chart D D.domain (k + 3) ⊆ U₂) := by
    have hboth : ∀ V, crossSeamPage chart D D.domain (k + 1) ⊆ V →
        crossSeamPage chart D D.domain (k + 3) ⊆ V → OC ∩ D.domain ⊆ V := by
      intro V hk hk2 y hy
      obtain ⟨i, hi, hyi⟩ := hOCsub y hy
      rcases hConly i hi with rfl | rfl
      · exact hk hyi
      · exact hk2 hyi
    rcases hCone (k + 1) hCk1 with h1 | h1 <;> rcases hCone (k + 3) hCk3 with h2 | h2
    · exact (false_of_open_inter_subset hOC hc₀OC (hU₃cl c₀ (hCU₃ hc₀C) hc₀int)
        (fun y hy => hboth U₂ h1 h2 ⟨hy.1, hU₃D hy.2⟩) hinter₂₃.subset hCint).elim
    · exact Or.inl ⟨h1, h2⟩
    · exact Or.inr ⟨h1, h2⟩
    · exact (false_of_open_inter_subset hOC hc₀OC (hU₂cl c₀ (hCU₂ hc₀C) hc₀int)
        (fun y hy => hboth U₃ h1 h2 ⟨hy.1, hU₂D hy.2⟩)
        (fun y hy => hinter₂₃.subset ⟨hy.2, hy.1⟩) hCint).elim
  have hhc : ContinuousOn h P' := hh.isPiecewiseAffineOn.continuousOn
  have hhP' : ∀ x ∈ P', h x ∈ P ∪ Q := fun x hx => by
    rw [← hHdomain]
    exact hh.bijOn.mapsTo hx
  have hA'Q : A' ⊆ Q := by
    rw [hA'def]
    rintro _ ⟨y, hy, rfl⟩
    exact Function.invFunOn_mem (hf₂.bijOn.surjOn (hAU₂ hy))
  have hf₂A' : ∀ x ∈ A', f₂ x ∈ A := by
    rw [hA'def]
    rintro _ ⟨y, hy, rfl⟩
    rw [Function.invFunOn_eq (hf₂.bijOn.surjOn (hAU₂ hy))]
    exact hy
  have hA'P : Disjoint A' P :=
    disjoint_left.mpr fun x hx hxP => disjoint_left.mp hA'seam hx ⟨hxP, hA'Q hx⟩
  have hJSA' : ∀ x ∈ P' ∩ Q', h x ∈ A' := fun x hx => by
    rw [← hhseam]
    exact ⟨x, hx, rfl⟩
  have hGL : ∀ x ∈ P', h x ∈ P → G x = D (f₁ (h x)) := fun x hx hxP =>
    (hGH hx).trans (hH₁ hxP)
  have hGM : ∀ x ∈ P', h x ∈ Q → G x = D (f₂ (h x)) := fun x hx hxQ =>
    (hGH hx).trans (hH₂ hxQ)
  have hGR : ∀ x ∈ Q', G x = D (f₃ x) := fun x hx => hG₃ hx
  have hJG : Y ∩ G ⁻¹' (chart '' spliceCore) = (P' ∩ h ⁻¹' (P ∩ Q)) ∪ (P' ∩ Q') := by
    rw [hcore]
    apply Subset.antisymm
    · rintro x ⟨hxG, hxc⟩
      have hmemAC : ∀ y ∈ D.domain, D y ∈ Γ → y ∈ A ∪ C :=
        fun y hy hyc => by
          rw [← hpre]
          exact ⟨hy, hyc⟩
      rw [hGdomain] at hxG
      rcases hxG with hxP' | hxQ'
      · rcases hhP' x hxP' with hxP | hxQ
        · have hm := hmemAC _ (hU₁D (hf₁.bijOn.mapsTo hxP))
            (by rw [← hGL x hxP' hxP]; exact hxc)
          rcases hm with hmA | hmC
          · rw [← hf₁seam] at hmA
            obtain ⟨u, hu, hue⟩ := hmA
            have hux := hf₁.bijOn.injOn hu.1 hxP hue
            rw [hux] at hu
            exact Or.inl ⟨hxP', hu⟩
          · exact absurd (hCU₃ hmC) (disjoint_left.mp hdisj₁₃ (hf₁.bijOn.mapsTo hxP))
        · have hm := hmemAC _ (hU₂D (hf₂.bijOn.mapsTo hxQ))
            (by rw [← hGM x hxP' hxQ]; exact hxc)
          rcases hm with hmA | hmC
          · have hxA' : h x ∈ A' := by
              rw [hA'def]
              exact ⟨f₂ (h x), hmA, hf₂.bijOn.injOn.leftInvOn_invFunOn hxQ⟩
            rw [← hhseam] at hxA'
            obtain ⟨u, hu, hue⟩ := hxA'
            have hux := hh.bijOn.injOn hu.1 hxP' hue
            rw [hux] at hu
            exact Or.inr hu
          · rw [← hf₂seam] at hmC
            obtain ⟨u, hu, hue⟩ := hmC
            have hux := hf₂.bijOn.injOn hu.2 hxQ hue
            rw [hux] at hu
            exact Or.inl ⟨hxP', hu⟩
      · have hm := hmemAC _ (hU₃D (hf₃.bijOn.mapsTo hxQ')) (by rw [← hGR x hxQ']; exact hxc)
        rcases hm with hmA | hmC
        · exact absurd (hf₃.bijOn.mapsTo hxQ') (disjoint_left.mp hdisj₁₃ (hAU₁ hmA))
        · rw [← hf₃seam] at hmC
          obtain ⟨u, hu, hue⟩ := hmC
          have hux := hf₃.bijOn.injOn hu.2 hxQ' hue
          rw [hux] at hu
          exact Or.inr hu
    · rintro x (⟨hxP', hxPQ⟩ | ⟨hxP', hxQ'⟩)
      · refine ⟨by rw [hGdomain]; exact Or.inl hxP', ?_⟩
        rw [mem_preimage, hGL x hxP' hxPQ.1]
        exact hAcar _ (by rw [← hf₁seam]; exact ⟨h x, hxPQ, rfl⟩)
      · refine ⟨by rw [hGdomain]; exact Or.inr hxQ', ?_⟩
        rw [mem_preimage, hGR x hxQ']
        exact hCcar _ (by rw [← hf₃seam]; exact ⟨x, ⟨hxP', hxQ'⟩, rfl⟩)
  have hJFc : IsClosed (P' ∩ h ⁻¹' (P ∩ Q)) :=
    hhc.preimage_isClosed_of_isClosed hP'c (hPc.inter hQc)
  have hJSc : IsClosed (P' ∩ Q') := hP'c.inter hQ'c
  have hJFS : Disjoint (P' ∩ h ⁻¹' (P ∩ Q)) (P' ∩ Q') :=
    disjoint_left.mpr fun x hxF hxS => disjoint_left.mp hA'seam (hJSA' x hxS) hxF.2
  have hinjF : InjOn (G) (P' ∩ h ⁻¹' (P ∩ Q)) := by
    intro x hx y hy hxy
    rw [hGL x hx.1 hx.2.1, hGL y hy.1 hy.2.1] at hxy
    have hxA : f₁ (h x) ∈ A := by
      rw [← hf₁seam]
      exact ⟨h x, hx.2, rfl⟩
    have hyA : f₁ (h y) ∈ A := by
      rw [← hf₁seam]
      exact ⟨h y, hy.2, rfl⟩
    exact hh.bijOn.injOn hx.1 hy.1 (hf₁.bijOn.injOn hx.2.1 hy.2.1 (hinjA hxA hyA hxy))
  have hinjS : InjOn (G) (P' ∩ Q') := by
    intro x hx y hy hxy
    rw [hGR x hx.2, hGR y hy.2] at hxy
    have hxC : f₃ x ∈ C := by
      rw [← hf₃seam]
      exact ⟨x, hx, rfl⟩
    have hyC : f₃ y ∈ C := by
      rw [← hf₃seam]
      exact ⟨y, hy, rfl⟩
    exact hf₃.bijOn.injOn hx.2 hy.2 (hinjC hxC hyC hxy)
  have hsurjF : chart '' spliceCore ⊆ G '' (P' ∩ h ⁻¹' (P ∩ Q)) := by
    intro y hy
    obtain ⟨a', ha', rfl⟩ := hsurjA hy
    rw [← hf₁seam] at ha'
    obtain ⟨u, hu, rfl⟩ := ha'
    have huH : u ∈ X := by
      rw [hHdomain]
      exact Or.inl hu.1
    obtain ⟨x, hx, rfl⟩ := hh.bijOn.surjOn huH
    exact ⟨x, ⟨hx, hu⟩, hGL x hx hu.1⟩
  have hsurjS : chart '' spliceCore ⊆ G '' (P' ∩ Q') := by
    intro y hy
    obtain ⟨c', hc', rfl⟩ := hsurjC hy
    rw [← hf₃seam] at hc'
    obtain ⟨x, hx, rfl⟩ := hc'
    exact ⟨x, hx, hGR x hx.2⟩
  have huniqG : ∀ x ∈ Y, ∀ y ∈ Y, G x = G y →
      G x ∈ chart '' (crossingFigure \ spliceCore) → x = y := by
    intro x hx y hy hxy hm
    by_contra hne
    apply hnotcore _ hm
    rw [← hdps, ← hGdps]
    exact ⟨⟨x, hx, y, hy, hne, rfl, hxy.symm⟩, hfigcyl hm⟩
  have hDG : ⇑D '' D.domain ⊆ G '' Y := hGimage.symm.subset
  have himageG : ∀ x ∈ Y, G x ∈ chart '' spliceCylinder →
      G x ∈ chart '' crossingFigure := fun x hx hfx => by
    rw [hfig]
    exact ⟨hGim ⟨x, hx, rfl⟩, hfx⟩
  have hsurjG : chart '' crossingFigure ⊆ G '' Y := by
    rw [hfig]
    exact inter_subset_left.trans hDG
  have hfrontG : ∀ x ∈ frontier Y, G x ∈ BdM :=
    fun x hx => (hGproper.symm.subset hx).2
  have hbdG : ∀ x ∈ Y, G x ∈ BdM → G x ∈ chart '' (crossingFigure \ spliceCore) →
      x ∈ frontier Y := fun x hx hxB _ => hGproper.subset ⟨hx, hxB⟩
  have hhuG : ∀ i, ∀ x ∈ Y, ∀ y ∈ Y, G x = G y →
      G x ∈ chart '' crossOpenSheetOf i → x = y := fun i x hx y hy hxy hm =>
    huniqG x hx y hy hxy (image_mono (crossOpenSheetOf_subset_sdiff i) hm)
  have hsuG : ∀ i, chart '' crossOpenSheetOf i ⊆ G '' Y := fun i =>
    (image_mono ((crossOpenSheetOf_subset_sdiff i).trans sdiff_subset)).trans hsurjG
  have hVLc : IsClosed (P' ∩ h ⁻¹' P) := hhc.preimage_isClosed_of_isClosed hP'c hPc
  have hVMc : IsClosed (P' ∩ h ⁻¹' Q) := hhc.preimage_isClosed_of_isClosed hP'c hQc
  have hLR : Disjoint (P' ∩ h ⁻¹' P) Q' :=
    disjoint_left.mpr fun x hxL hxR => disjoint_left.mp hA'P (hJSA' x ⟨hxL.1, hxR⟩) hxL.2
  have hplaceG : ∀ i, crossSeamPage chart G Y i ⊆ P' ∩ h ⁻¹' P ∨
      crossSeamPage chart G Y i ⊆ P' ∩ h ⁻¹' Q ∨
        crossSeamPage chart G Y i ⊆ Q' := fun i =>
    crossSeamPage_subset_of_three_closed hcc hci hGdom hGc hJG (hhuG i) (hsuG i) hVLc hVMc hQ'c
      (by
        rw [hGdomain]
        rintro x (hx | hx)
        · rcases hhP' x hx with h1 | h2
          · exact Or.inl (Or.inl ⟨hx, h1⟩)
          · exact Or.inl (Or.inr ⟨hx, h2⟩)
        · exact Or.inr hx)
      (fun x hx => Or.inl ⟨hx.1.1, hx.1.2, hx.2.2⟩) (fun x hx => Or.inr ⟨hx.1.1, hx.2⟩) hLR
  have hcorr : ∀ i, (crossSeamPage chart G Y i ⊆ P' ∩ h ⁻¹' P →
        crossSeamPage chart D D.domain i ⊆ U₁) ∧
      (crossSeamPage chart G Y i ⊆ P' ∩ h ⁻¹' Q →
        crossSeamPage chart D D.domain i ⊆ U₂) ∧
      (crossSeamPage chart G Y i ⊆ Q' → crossSeamPage chart D D.domain i ⊆ U₃) := by
    intro i
    obtain ⟨z, hzG, hzW⟩ := nonempty_inter_preimage_crossOpenSheetOf (hsuG i)
    have hzZ : z ∈ crossSeamPage chart G Y i := subset_closure ⟨hzG, hzW⟩
    have hPi : ∀ y ∈ D.domain, D y = G z → y ∈ D.domain ∩ ⇑D ⁻¹' (chart '' crossOpenSheetOf i) :=
      fun y hy hyz => ⟨hy, by rw [mem_preimage, hyz]; exact hzW⟩
    refine ⟨fun hsub => ?_, fun hsub => ?_, fun hsub => ?_⟩
    · have hzL := hsub hzZ
      have hy := hf₁.bijOn.mapsTo hzL.2
      exact (hpick i _ (hPi _ (hU₁D hy) (hGL z hzL.1 hzL.2).symm)).1 hy
    · have hzM := hsub hzZ
      have hy := hf₂.bijOn.mapsTo hzM.2
      exact (hpick i _ (hPi _ (hU₂D hy) (hGM z hzM.1 hzM.2).symm)).2.1 hy
    · have hzR := hsub hzZ
      have hy := hf₃.bijOn.mapsTo hzR
      exact (hpick i _ (hPi _ (hU₃D hy) (hGR z hzR).symm)).2.2 hy
  have hclassG := fun i => crossSeamPage_class hcc hci hGdom hGc hJG hJFc hJSc hJFS hinjF hinjS
    hsurjF hsurjS (hhuG i) (hsuG i)
  obtain ⟨zF, hzF, -⟩ := hsurjF ⟨_, hmidcore, rfl⟩
  obtain ⟨zS, hzS, -⟩ := hsurjS ⟨_, hmidcore, rfl⟩
  have hUU : ∀ i {V W : Set (EuclideanSpace ℝ (Fin 2))}, V ∩ W ⊆ A ∪ C →
      crossSeamPage chart D D.domain i ⊆ V → crossSeamPage chart D D.domain i ⊆ W →
      False := by
    intro i V W hVW hV hW
    obtain ⟨x, hx⟩ := nonempty_inter_preimage_crossOpenSheetOf (hsuD i)
    exact disjoint_left.mp (disjoint_inter_preimage_crossOpenSheetOf hci hJD i) hx
      (hVW ⟨hV (subset_closure hx), hW (subset_closure hx)⟩)
  have h12 : U₁ ∩ U₂ ⊆ A ∪ C := hinter₁₂.subset.trans subset_union_left
  have h23 : U₂ ∩ U₃ ⊆ A ∪ C := hinter₂₃.subset.trans subset_union_right
  have h13 : U₁ ∩ U₃ ⊆ A ∪ C := by rw [hdisj₁₃.inter_eq]; exact empty_subset _
  have hFM : ∀ i, crossSeamPage chart G Y i ⊆ P' ∩ h ⁻¹' Q →
      (fun x => f₂ (h x)) '' crossSeamPage chart G Y i ⊆
        crossSeamPage chart D D.domain i := by
    intro i hsub
    have hcont : ContinuousOn (fun x => f₂ (h x)) (crossSeamPage chart G Y i) :=
      (hf₂.isPiecewiseAffineOn.continuousOn.comp (hhc.mono inter_subset_left)
        fun x hx => hx.2).mono hsub
    refine (hcont.image_closure).trans (closure_mono ?_)
    rintro _ ⟨x, hx, rfl⟩
    have hxM := hsub (subset_closure hx)
    refine ⟨hU₂D (hf₂.bijOn.mapsTo hxM.2), ?_⟩
    rw [mem_preimage, ← hGM x hxM.1 hxM.2]
    exact hx.2
  have hG1 : ∀ i, crossSeamPage chart D D.domain i ⊆ U₁ →
      P' ∩ h ⁻¹' (P ∩ Q) ⊆ crossSeamPage chart G Y i := by
    intro i hi
    have hL : crossSeamPage chart G Y i ⊆ P' ∩ h ⁻¹' P := by
      rcases hplaceG i with h1 | h2 | h3
      · exact h1
      · exact (hUU i h12 hi ((hcorr i).2.1 h2)).elim
      · exact (hUU i h13 hi ((hcorr i).2.2 h3)).elim
    rcases hclassG i with ⟨hs, -⟩ | ⟨hs, -⟩
    · exact hs
    · exact (disjoint_left.mp hLR (hL (hs hzS)) hzS.2).elim
  have hG2 : ∀ i, crossSeamPage chart D D.domain i ⊆ U₃ →
      P' ∩ Q' ⊆ crossSeamPage chart G Y i := by
    intro i hi
    have hR : crossSeamPage chart G Y i ⊆ Q' := by
      rcases hplaceG i with h1 | h2 | h3
      · exact (hUU i h13 ((hcorr i).1 h1) hi).elim
      · exact (hUU i h23 ((hcorr i).2.1 h2) hi).elim
      · exact h3
    rcases hclassG i with ⟨hs, -⟩ | ⟨hs, -⟩
    · exact (disjoint_left.mp hLR ⟨hzF.1, hzF.2.1⟩ (hR (hs hzF))).elim
    · exact hs
  have hMid : ∀ i, crossSeamPage chart D D.domain i ⊆ U₂ →
      crossSeamPage chart G Y i ⊆ P' ∩ h ⁻¹' Q := by
    intro i hi
    rcases hplaceG i with h1 | h2 | h3
    · exact (hUU i h12 ((hcorr i).1 h1) hi).elim
    · exact h2
    · exact (hUU i h23 hi ((hcorr i).2.2 h3)).elim
  have hG3 : ∀ i, A ⊆ crossSeamPage chart D D.domain i →
      crossSeamPage chart D D.domain i ⊆ U₂ → P' ∩ Q' ⊆ crossSeamPage chart G Y i := by
    intro i hAi hi
    rcases hclassG i with ⟨hs, -⟩ | ⟨hs, -⟩
    · have hC' : f₂ (h zF) ∈ C := by
        rw [← hf₂seam]
        exact ⟨h zF, hzF.2, rfl⟩
      have hmem := hFM i (hMid i hi) ⟨zF, hs hzF, rfl⟩
      rcases hclassD i with ⟨-, hd⟩ | ⟨-, hd⟩
      · exact absurd hmem (disjoint_left.mp hd hC')
      · obtain ⟨x, hx⟩ := hA.nonempty
        exact absurd (hAi hx) (disjoint_left.mp hd hx)
    · exact hs
  have hG4 : ∀ i, C ⊆ crossSeamPage chart D D.domain i →
      crossSeamPage chart D D.domain i ⊆ U₂ →
        P' ∩ h ⁻¹' (P ∩ Q) ⊆ crossSeamPage chart G Y i := by
    intro i hCi hi
    rcases hclassG i with ⟨hs, -⟩ | ⟨hs, -⟩
    · exact hs
    · have hA'' : f₂ (h zS) ∈ A := hf₂A' _ (hJSA' zS hzS)
      have hmem := hFM i (hMid i hi) ⟨zS, hs hzS, rfl⟩
      rcases hclassD i with ⟨-, hd⟩ | ⟨-, hd⟩
      · obtain ⟨x, hx⟩ := hC.nonempty
        exact absurd (hCi hx) (disjoint_left.mp hd hx)
      · exact absurd hmem (disjoint_left.mp hd hA'')
  obtain ⟨α, γ, hα, hγ, hFα, hFγ, hSα, hSγ⟩ : ∃ α γ : Fin 4, (α = k ∨ α = k + 2) ∧
      (γ = k + 1 ∨ γ = k + 3) ∧
      P' ∩ h ⁻¹' (P ∩ Q) ⊆ crossSeamPage chart G Y α ∧
      P' ∩ h ⁻¹' (P ∩ Q) ⊆ crossSeamPage chart G Y γ ∧
      P' ∩ Q' ⊆ crossSeamPage chart G Y (α + 2) ∧
      P' ∩ Q' ⊆ crossSeamPage chart G Y (γ + 2) := by
    have e22 : k + 2 + 2 = k := by
      have key : ∀ x : Fin 4, x + 2 + 2 = x := by decide
      exact key k
    have e12 : k + 1 + 2 = k + 3 := by
      have key : ∀ x : Fin 4, x + 1 + 2 = x + 3 := by decide
      exact key k
    have e32 : k + 3 + 2 = k + 1 := by
      have key : ∀ x : Fin 4, x + 3 + 2 = x + 1 := by decide
      exact key k
    rcases hplA with ⟨hk, hk2⟩ | ⟨hk, hk2⟩ <;> rcases hplC with ⟨hk1, hk3⟩ | ⟨hk1, hk3⟩
    · exact ⟨k, k + 1, Or.inl rfl, Or.inl rfl, hG1 k hk, hG4 (k + 1) hCk1 hk1,
        hG3 (k + 2) hAk2 hk2, by rw [e12]; exact hG2 (k + 3) hk3⟩
    · exact ⟨k, k + 3, Or.inl rfl, Or.inr rfl, hG1 k hk, hG4 (k + 3) hCk3 hk3,
        hG3 (k + 2) hAk2 hk2, by rw [e32]; exact hG2 (k + 1) hk1⟩
    · exact ⟨k + 2, k + 1, Or.inr rfl, Or.inl rfl, hG1 (k + 2) hk2, hG4 (k + 1) hCk1 hk1,
        by rw [e22]; exact hG3 k hAk hk, by rw [e12]; exact hG2 (k + 3) hk3⟩
    · exact ⟨k + 2, k + 3, Or.inr rfl, Or.inr rfl, hG1 (k + 2) hk2, hG4 (k + 3) hCk3 hk3,
        by rw [e22]; exact hG3 k hAk hk, by rw [e32]; exact hG2 (k + 1) hk1⟩
  have hJG' : Y ∩ G ⁻¹' (chart '' spliceCore) = (P' ∩ Q') ∪ (P' ∩ h ⁻¹' (P ∩ Q)) := by
    rw [hJG, union_comm]
  have hcases : ∀ k α γ : Fin 4, (α = k ∨ α = k + 2) → (γ = k + 1 ∨ γ = k + 3) →
      (α = 0 ∧ γ = 3) ∨ (α = 3 ∧ γ = 0) ∨ (α = 1 ∧ γ = 2) ∨ (α = 2 ∧ γ = 1) ∨
        (α = 0 ∧ γ = 1) ∨ (α = 1 ∧ γ = 0) ∨ (α = 2 ∧ γ = 3) ∨ (α = 3 ∧ γ = 2) := by decide
  rcases hcases k α γ hα hγ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact Or.inl (exists_reading_of_crossSeamPage hchart hcc hci hYpoly hGpl hJG hJFc hJSc hJFS
      hinjF hinjS hsurjF hsurjS huniqG himageG hsurjG htubeBdM hfrontG hbdG hFα hFγ hSγ hSα S.final_ball hχcap hχ havoid)
  · exact Or.inl (exists_reading_of_crossSeamPage hchart hcc hci hYpoly hGpl hJG hJFc hJSc hJFS
      hinjF hinjS hsurjF hsurjS huniqG himageG hsurjG htubeBdM hfrontG hbdG hFγ hFα hSα hSγ S.final_ball hχcap hχ havoid)
  · exact Or.inl (exists_reading_of_crossSeamPage hchart hcc hci hYpoly hGpl hJG' hJSc hJFc
      hJFS.symm hinjS hinjF hsurjS hsurjF huniqG himageG hsurjG htubeBdM hfrontG hbdG hSγ hSα hFα
      hFγ S.final_ball hχcap hχ havoid)
  · exact Or.inl (exists_reading_of_crossSeamPage hchart hcc hci hYpoly hGpl hJG' hJSc hJFc
      hJFS.symm hinjS hinjF hsurjS hsurjF huniqG himageG hsurjG htubeBdM hfrontG hbdG hSα hSγ hFγ
      hFα S.final_ball hχcap hχ havoid)
  · exact Or.inr (exists_reading_quarter hchart hcc hci hYpoly hGpl hJG hJFc hJSc
      hJFS hinjF hinjS hsurjF hsurjS huniqG himageG hsurjG htubeBdM hfrontG hbdG hFγ hFα hSα hSγ S.final_ball hχcap hχ havoid)
  · exact Or.inr (exists_reading_quarter hchart hcc hci hYpoly hGpl hJG hJFc hJSc
      hJFS hinjF hinjS hsurjF hsurjS huniqG himageG hsurjG htubeBdM hfrontG hbdG hFα hFγ hSγ hSα S.final_ball hχcap hχ havoid)
  · exact Or.inr (exists_reading_quarter hchart hcc hci hYpoly hGpl hJG' hJSc
      hJFc hJFS.symm hinjS hinjF hsurjS hsurjF huniqG himageG hsurjG htubeBdM hfrontG hbdG hSγ hSα
      hFα hFγ S.final_ball hχcap hχ havoid)
  · exact Or.inr (exists_reading_quarter hchart hcc hci hYpoly hGpl hJG' hJSc
      hJFc hJFS.symm hinjS hinjF hsurjS hsurjF huniqG himageG hsurjG htubeBdM hfrontG hbdG hSα hSγ
      hFγ hFα S.final_ball hχcap hχ havoid)


end RauzyN4.AnnularCrossRegluedReading




