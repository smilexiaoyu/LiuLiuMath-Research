import RauzyN4.ReturningArcCrossGlue
import RauzyN4.ReturningAnnulusHole

/-!
The actual interior cap survives source cross-regluing as exactly one
interior cap.  These facts concern source geometry only; target maps
continue to be used solely on the punctured source.
-/

noncomputable section
open Set Topology Classical
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear

namespace RauzyN4.ReturningArcHolePreservation

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2800000

open RauzyN4.ReturningArcCrossGlue RauzyN4.ReturningAnnulusSource
local notation "Plane" => EuclideanSpace ℝ (Fin 2)

private theorem connected_subset_left_or_right_of_closed_union
    {X : Type*} [TopologicalSpace X] {S U V A : Set X}
    (hS : IsConnected S) (hU : IsClosed U) (hV : IsClosed V)
    (hcover : S ⊆ U ∪ V) (hinter : U ∩ V = A) (hdisjoint : Disjoint S A) :
    S ⊆ U ∨ S ⊆ V := by
  by_cases hleft : S ⊆ U
  · exact Or.inl hleft
  right
  intro x hxS
  by_contra hxV
  obtain ⟨y, hyS, hyU⟩ := Set.not_subset.mp hleft
  obtain ⟨z, hzS, hzU, hzV⟩ :=
    (isPreconnected_closed_iff.mp hS.isPreconnected)
      U V hU hV hcover
      ⟨x, hxS, (hcover hxS).resolve_right hxV⟩
      ⟨y, hyS, (hcover hyS).resolve_left hyU⟩
  exact Set.disjoint_left.mp hdisjoint hzS (hinter.subset ⟨hzU, hzV⟩)

private theorem interior_of_disjoint_other
    {D U V H : Set Plane} (hcover : U ∪ V = D) (hV : IsClosed V)
    (hH : H ⊆ interior D) (hHV : Disjoint H V) : H ⊆ interior U := by
  have hsub : interior D ∩ Vᶜ ⊆ U := by
    rintro x ⟨hxD, hxV⟩
    have hx : x ∈ U ∪ V := hcover.symm.subset (interior_subset hxD)
    exact hx.resolve_right hxV
  intro x hx
  exact interior_maximal hsub (isOpen_interior.inter hV.isOpen_compl)
    ⟨hH hx, disjoint_left.mp hHV hx⟩

/-- The connected actual cap lies in one of the three actual cut
disks.  Its disjointness from the two cuts places it in that disk's
interior and excludes both other disks. -/
theorem actual_cap_piece
    {D U₁ U₂ U₃ A C H : Set Plane}
    (hU₁ : IsPLBall 2 U₁) (hU₂ : IsPLBall 2 U₂) (hU₃ : IsPLBall 2 U₃)
    (hcover : U₁ ∪ U₂ ∪ U₃ = D) (h₁₂ : U₁ ∩ U₂ = A)
    (h₂₃ : U₂ ∩ U₃ = C) (h₁₃ : Disjoint U₁ U₃)
    (hH : IsPLBall 2 H) (hHint : H ⊆ interior D) (hcuts : Disjoint H (A ∪ C)) :
    (H ⊆ interior U₁ ∧ Disjoint H (U₂ ∪ U₃)) ∨
    (H ⊆ interior U₂ ∧ Disjoint H (U₁ ∪ U₃)) ∨
    (H ⊆ interior U₃ ∧ Disjoint H (U₁ ∪ U₂)) := by
  have hHA : Disjoint H A := hcuts.mono_right subset_union_left
  have hHC : Disjoint H C := hcuts.mono_right subset_union_right
  have hmeet : (U₁ ∪ U₂) ∩ U₃ = C := by
    apply Subset.antisymm
    · rintro x ⟨hx₁ | hx₂, hx₃⟩
      · exact (disjoint_left.mp h₁₃ hx₁ hx₃).elim
      · exact h₂₃.subset ⟨hx₂, hx₃⟩
    · intro x hx
      have hx' := h₂₃.symm.subset hx
      exact ⟨Or.inr hx'.1, hx'.2⟩
  have hHD : H ⊆ D := hHint.trans interior_subset
  have hside : H ⊆ U₁ ∪ U₂ ∨ H ⊆ U₃ :=
    connected_subset_left_or_right_of_closed_union hH.isConnected
      (hU₁.isPolyhedron.isClosed.union hU₂.isPolyhedron.isClosed)
      hU₃.isPolyhedron.isClosed (hHD.trans hcover.symm.subset) hmeet hHC
  rcases hside with hH₁₂ | hH₃
  · have hside' : H ⊆ U₁ ∨ H ⊆ U₂ :=
      connected_subset_left_or_right_of_closed_union hH.isConnected
        hU₁.isPolyhedron.isClosed hU₂.isPolyhedron.isClosed hH₁₂ h₁₂ hHA
    rcases hside' with hH₁ | hH₂
    · have hdis : Disjoint H (U₂ ∪ U₃) := by
        apply disjoint_left.mpr
        rintro x hxH (hx₂ | hx₃)
        · exact disjoint_left.mp hHA hxH (h₁₂.subset ⟨hH₁ hxH, hx₂⟩)
        · exact disjoint_left.mp h₁₃ (hH₁ hxH) hx₃
      exact Or.inl ⟨interior_of_disjoint_other (by rw [← union_assoc]; exact hcover)
        (hU₂.isPolyhedron.isClosed.union hU₃.isPolyhedron.isClosed) hHint hdis, hdis⟩
    · have hdis : Disjoint H (U₁ ∪ U₃) := by
        apply disjoint_left.mpr
        rintro x hxH (hx₁ | hx₃)
        · exact disjoint_left.mp hHA hxH (h₁₂.subset ⟨hx₁, hH₂ hxH⟩)
        · exact disjoint_left.mp hHC hxH (h₂₃.subset ⟨hH₂ hxH, hx₃⟩)
      have hcover' : U₂ ∪ (U₁ ∪ U₃) = D := by
        rw [union_left_comm, ← union_assoc]
        exact hcover
      exact Or.inr (Or.inl ⟨interior_of_disjoint_other hcover'
        (hU₁.isPolyhedron.isClosed.union hU₃.isPolyhedron.isClosed) hHint hdis, hdis⟩)
  · have hdis : Disjoint H (U₁ ∪ U₂) := by
      apply disjoint_left.mpr
      rintro x hxH (hx₁ | hx₂)
      · exact disjoint_left.mp h₁₃ hx₁ (hH₃ hxH)
      · exact disjoint_left.mp hHC hxH (h₂₃.subset ⟨hx₂, hH₃ hxH⟩)
    exact Or.inr (Or.inr ⟨interior_of_disjoint_other (by rw [union_comm]; exact hcover)
      (hU₁.isPolyhedron.isClosed.union hU₂.isPolyhedron.isClosed) hHint hdis, hdis⟩)

private theorem mem_back_image_iff
    {P U S : Set Plane} {a : Plane → Plane} (ha : IsPLHomeomorphOn a P U)
    (hSU : S ⊆ U) {x : Plane} (hx : x ∈ P) :
    x ∈ Function.invFunOn a P '' S ↔ a x ∈ S := by
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact (ha.bijOn.invOn_invFunOn.2 (hSU hy)).symm ▸ hy
  · intro hax
    exact ⟨a x, hax, ha.bijOn.invOn_invFunOn.1 hx⟩

/-- An actual interior cap of the first disk is transported through
an actual disk-gluing chart.  Its complement is exactly the glued
punctured source, and the specified cap parametrization is retained. -/
theorem exists_left_hole_transport
    {P Q U C : Set Plane} {a : Plane → Plane}
    (ha : IsPLHomeomorphOn a P U) (hseam : P ∩ Q ⊆ frontier P)
    {κ : Source → Plane} (hκ : IsPLHomeomorphOn κ top C)
    (hCint : C ⊆ interior U) :
    ∃ (C' : Set Plane) (κ' : Source → Plane),
      IsPLHomeomorphOn κ' top C' ∧ C' ⊆ interior P ∧
      Disjoint C' Q ∧ EqOn (a ∘ κ') κ top ∧
      (P ∩ a ⁻¹' (U \ (C \ κ '' late))) ∪ Q =
        (P ∪ Q) \ (C' \ κ' '' late) := by
  let j := Function.invFunOn a P
  let C' := j '' C
  let κ' := j ∘ κ
  have hCU : C ⊆ U := hCint.trans interior_subset
  have hC : IsPLBall 2 C :=
    ((isPLBall_stdSimplex 2).of_isPLHomeomorphOn
      ((isPLBall_stdSimplex 2).isPolyhedron.isPLHomeomorphOn_prod_const (1 : ℝ))).of_isPLHomeomorphOn hκ
  have hjC : IsPLHomeomorphOn j C C' := ha.symm.restrict hC.isPolyhedron hCU
  have hκ' : IsPLHomeomorphOn κ' top C' := hκ.trans hjC
  have hC'intP : C' ⊆ interior P :=
    (image_mono hCint).trans (ha.symm.image_interior_subset rfl)
  have hC'Q : Disjoint C' Q := by
    apply disjoint_left.mpr
    intro x hxC hxQ
    exact (hseam ⟨interior_subset (hC'intP hxC), hxQ⟩).2 (hC'intP hxC)
  have hLtop : late ⊆ top := fun _ hx => ⟨hx.1.1, hx.2⟩
  have hLC : κ '' late ⊆ C := (image_mono hLtop).trans hκ.image_eq.subset
  have hκ'late : κ' '' late = j '' (κ '' late) := image_comp j κ late
  have hfix : EqOn (a ∘ κ') κ top := fun x hx =>
    ha.bijOn.invOn_invFunOn.2 (hCU (hκ.bijOn.mapsTo hx))
  refine ⟨C', κ', hκ', hC'intP, hC'Q, hfix, ?_⟩
  ext x
  constructor
  · rintro (⟨hxP, hxU, hxnot⟩ | hxQ)
    · refine ⟨Or.inl hxP, ?_⟩
      rintro ⟨hxC, hxL⟩
      have haxC : a x ∈ C := (mem_back_image_iff ha hCU hxP).mp hxC
      apply hxnot ⟨haxC, ?_⟩
      intro haxL
      apply hxL
      rw [hκ'late]
      exact (mem_back_image_iff ha (hLC.trans hCU) hxP).mpr haxL
    · exact ⟨Or.inr hxQ, fun h => disjoint_left.mp hC'Q h.1 hxQ⟩
  · rintro ⟨hxP | hxQ, hxnot⟩
    · refine Or.inl ⟨hxP, ha.bijOn.mapsTo hxP, ?_⟩
      rintro ⟨haxC, haxL⟩
      apply hxnot ⟨(mem_back_image_iff ha hCU hxP).mpr haxC, ?_⟩
      intro hxL
      apply haxL
      rw [hκ'late] at hxL
      exact (mem_back_image_iff ha (hLC.trans hCU) hxP).mp hxL
    · exact Or.inr hxQ

def firstDomain {U₁ U₂ U₃ A C : Set Plane} {g : Plane → Plane}
    (R : SourceData U₁ U₂ U₃ A C g) (Z : Set Plane) : Set Plane :=
  (R.P ∩ R.f₁ ⁻¹' Z) ∪ (R.Q ∩ R.f₂ ⁻¹' Z)

def finalDomain {U₁ U₂ U₃ A C : Set Plane} {g : Plane → Plane}
    (R : SourceData U₁ U₂ U₃ A C g) (Z : Set Plane) : Set Plane :=
  (R.P' ∩ R.h ⁻¹' firstDomain R Z) ∪ (R.Q' ∩ R.f₃ ⁻¹' Z)

/-- The actual cap occupies one actual source chart.  These exact
readings are produced by the source construction and allow target
values on the late circle to be transported pointwise. -/
def CapReading {U₁ U₂ U₃ A C : Set Plane} {g : Plane → Plane}
    (R : SourceData U₁ U₂ U₃ A C g) (κ κ' : Source → Plane) : Prop :=
  (MapsTo κ' top R.P' ∧ MapsTo (R.h ∘ κ') top R.P ∧
    EqOn (R.f₁ ∘ R.h ∘ κ') κ top) ∨
  (MapsTo κ' top R.P' ∧ MapsTo (R.h ∘ κ') top R.Q ∧
    EqOn (R.f₂ ∘ R.h ∘ κ') κ top) ∨
  (MapsTo κ' top R.Q' ∧ EqOn (R.f₃ ∘ κ') κ top)

private theorem chart_domain_cut
    {P U D C L : Set Plane} {a : Plane → Plane} (ha : IsPLHomeomorphOn a P U)
    (hUD : U ⊆ D) :
    P ∩ a ⁻¹' (D \ (C \ L)) = P ∩ a ⁻¹' (U \ (C \ L)) := by
  ext x
  exact ⟨fun hx => ⟨hx.1, ha.bijOn.mapsTo hx.1, hx.2.2⟩,
    fun hx => ⟨hx.1, hUD hx.2.1, hx.2.2⟩⟩

private theorem chart_domain_full
    {P U D C L : Set Plane} {a : Plane → Plane} (ha : IsPLHomeomorphOn a P U)
    (hUD : U ⊆ D) (hCU : Disjoint C U) :
    P ∩ a ⁻¹' (D \ (C \ L)) = P := by
  ext x
  constructor
  · exact fun hx => hx.1
  · intro hx
    exact ⟨hx, hUD (ha.bijOn.mapsTo hx),
      fun h => disjoint_left.mp hCU h.1 (ha.bijOn.mapsTo hx)⟩

private theorem chart_domain_all
    {P U : Set Plane} {a : Plane → Plane} (ha : IsPLHomeomorphOn a P U) :
    P ∩ a ⁻¹' U = P := by
  ext x
  exact ⟨fun hx => hx.1, fun hx => ⟨hx, ha.bijOn.mapsTo hx⟩⟩

/-- The actual punctured source of the two cross-gluings is again a
disk with one actual interior cap removed.  The cap location and its
pointwise chart reading are determined internally from the cuts. -/
theorem SourceData.exists_preserved_hole
    {D U₁ U₂ U₃ A C B : Set Plane} {g : Plane → Plane}
    (R : SourceData U₁ U₂ U₃ A C g)
    (hU₁ : IsPLBall 2 U₁) (hU₂ : IsPLBall 2 U₂) (hU₃ : IsPLBall 2 U₃)
    (hcover : U₁ ∪ U₂ ∪ U₃ = D) (h₁₂ : U₁ ∩ U₂ = A)
    (h₂₃ : U₂ ∩ U₃ = C) (h₁₃ : Disjoint U₁ U₃)
    {κ : Source → Plane} (hκ : IsPLHomeomorphOn κ top B)
    (hBint : B ⊆ interior D) (hcuts : Disjoint B (A ∪ C)) :
    ∃ (B' : Set Plane) (κ' : Source → Plane),
      IsPLHomeomorphOn κ' top B' ∧ B' ⊆ interior (R.P' ∪ R.Q') ∧
      finalDomain R (D \ (B \ κ '' late)) = (R.P' ∪ R.Q') \ (B' \ κ' '' late) ∧
      CapReading R κ κ' := by
  have htop : IsPLBall 2 top := (isPLBall_stdSimplex 2).of_isPLHomeomorphOn
    ((isPLBall_stdSimplex 2).isPolyhedron.isPLHomeomorphOn_prod_const 1)
  have hB : IsPLBall 2 B := htop.of_isPLHomeomorphOn hκ
  have hU₁D : U₁ ⊆ D :=
    subset_union_left.trans (subset_union_left.trans hcover.subset)
  have hU₂D : U₂ ⊆ D :=
    subset_union_right.trans (subset_union_left.trans hcover.subset)
  have hU₃D : U₃ ⊆ D := subset_union_right.trans hcover.subset
  let Z := D \ (B \ κ '' late)
  rcases actual_cap_piece hU₁ hU₂ hU₃ hcover h₁₂ h₂₃ h₁₃ hB hBint hcuts with
      ⟨hB₁, hBother⟩ | ⟨hB₂, hBother⟩ | ⟨hB₃, hBother⟩
  · obtain ⟨B₀, κ₀, hκ₀, hB₀, _, hread₀, hhole₀⟩ :=
      exists_left_hole_transport R.map_left R.first_seam_left_frontier hκ hB₁
    have hX : firstDomain R Z = (R.P ∪ R.Q) \ (B₀ \ κ₀ '' late) := by
      change (R.P ∩ R.f₁ ⁻¹' (D \ (B \ κ '' late))) ∪
        (R.Q ∩ R.f₂ ⁻¹' (D \ (B \ κ '' late))) = _
      rw [chart_domain_cut R.map_left hU₁D,
        chart_domain_full R.map_middle hU₂D (hBother.mono_right subset_union_left)]
      exact hhole₀
    obtain ⟨B', κ', hκ', hB', _, hread', hhole'⟩ :=
      exists_left_hole_transport R.map_first R.final_seam_left_frontier hκ₀
        (hB₀.trans (interior_mono subset_union_left))
    refine ⟨B', κ', hκ', hB'.trans (interior_mono subset_union_left), ?_, Or.inl ?_⟩
    · change (R.P' ∩ R.h ⁻¹' firstDomain R Z) ∪
        (R.Q' ∩ R.f₃ ⁻¹' (D \ (B \ κ '' late))) = _
      rw [hX, chart_domain_full R.map_right hU₃D (hBother.mono_right subset_union_right)]
      exact hhole'
    · refine ⟨fun x hx => interior_subset (hB' (hκ'.bijOn.mapsTo hx)), ?_, ?_⟩
      · intro x hx
        change R.h (κ' x) ∈ R.P
        have hreadx := hread' hx
        change R.h (κ' x) = κ₀ x at hreadx
        rw [hreadx]
        exact interior_subset (hB₀ (hκ₀.bijOn.mapsTo hx))
      · intro x hx
        change R.f₁ (R.h (κ' x)) = κ x
        have hreadx := hread' hx
        change R.h (κ' x) = κ₀ x at hreadx
        rw [hreadx]
        exact hread₀ hx
  · obtain ⟨B₀, κ₀, hκ₀, hB₀, _, hread₀, hhole₀⟩ :=
      exists_left_hole_transport R.map_middle
        (fun x hx => R.first_seam_right_frontier ⟨hx.2, hx.1⟩) hκ hB₂
    have hX : firstDomain R Z = (R.P ∪ R.Q) \ (B₀ \ κ₀ '' late) := by
      change (R.P ∩ R.f₁ ⁻¹' (D \ (B \ κ '' late))) ∪
        (R.Q ∩ R.f₂ ⁻¹' (D \ (B \ κ '' late))) = _
      rw [chart_domain_full R.map_left hU₁D (hBother.mono_right subset_union_left),
        chart_domain_cut R.map_middle hU₂D]
      calc
        R.P ∪ (R.Q ∩ R.f₂ ⁻¹' (U₂ \ (B \ κ '' late))) =
            (R.Q ∩ R.f₂ ⁻¹' (U₂ \ (B \ κ '' late))) ∪ R.P := union_comm _ _
        _ = (R.Q ∪ R.P) \ (B₀ \ κ₀ '' late) := hhole₀
        _ = (R.P ∪ R.Q) \ (B₀ \ κ₀ '' late) := by rw [union_comm R.Q R.P]
    obtain ⟨B', κ', hκ', hB', _, hread', hhole'⟩ :=
      exists_left_hole_transport R.map_first R.final_seam_left_frontier hκ₀
        (hB₀.trans (interior_mono subset_union_right))
    refine ⟨B', κ', hκ', hB'.trans (interior_mono subset_union_left), ?_, Or.inr (Or.inl ?_)⟩
    · change (R.P' ∩ R.h ⁻¹' firstDomain R Z) ∪
        (R.Q' ∩ R.f₃ ⁻¹' (D \ (B \ κ '' late))) = _
      rw [hX, chart_domain_full R.map_right hU₃D (hBother.mono_right subset_union_right)]
      exact hhole'
    · refine ⟨fun x hx => interior_subset (hB' (hκ'.bijOn.mapsTo hx)), ?_, ?_⟩
      · intro x hx
        change R.h (κ' x) ∈ R.Q
        have hreadx := hread' hx
        change R.h (κ' x) = κ₀ x at hreadx
        rw [hreadx]
        exact interior_subset (hB₀ (hκ₀.bijOn.mapsTo hx))
      · intro x hx
        change R.f₂ (R.h (κ' x)) = κ x
        have hreadx := hread' hx
        change R.h (κ' x) = κ₀ x at hreadx
        rw [hreadx]
        exact hread₀ hx
  · have hX : firstDomain R Z = R.P ∪ R.Q := by
      change (R.P ∩ R.f₁ ⁻¹' (D \ (B \ κ '' late))) ∪
        (R.Q ∩ R.f₂ ⁻¹' (D \ (B \ κ '' late))) = _
      rw [chart_domain_full R.map_left hU₁D (hBother.mono_right subset_union_left),
        chart_domain_full R.map_middle hU₂D (hBother.mono_right subset_union_right)]
    obtain ⟨B', κ', hκ', hB', _, hread', hhole'⟩ :=
      exists_left_hole_transport R.map_right
        (fun x hx => R.final_seam_right_frontier ⟨hx.2, hx.1⟩) hκ hB₃
    refine ⟨B', κ', hκ', hB'.trans (interior_mono subset_union_right), ?_, Or.inr (Or.inr ?_)⟩
    · change (R.P' ∩ R.h ⁻¹' firstDomain R Z) ∪
        (R.Q' ∩ R.f₃ ⁻¹' (D \ (B \ κ '' late))) = _
      rw [hX, chart_domain_all R.map_first, chart_domain_cut R.map_right hU₃D]
      calc
        R.P' ∪ (R.Q' ∩ R.f₃ ⁻¹' (U₃ \ (B \ κ '' late))) =
            (R.Q' ∩ R.f₃ ⁻¹' (U₃ \ (B \ κ '' late))) ∪ R.P' := union_comm _ _
        _ = (R.Q' ∪ R.P') \ (B' \ κ' '' late) := hhole'
        _ = (R.P' ∪ R.Q') \ (B' \ κ' '' late) := by rw [union_comm R.Q' R.P']
    · exact ⟨fun x hx => interior_subset (hB' (hκ'.bijOn.mapsTo hx)), hread'⟩

end RauzyN4.ReturningArcHolePreservation
