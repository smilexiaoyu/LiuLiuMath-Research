import RauzyN4.PinnedLoopCompatible

/-!
Pure source geometry for an arc which returns to the same boundary
circle.  A disk containing a specified disjoint disk is cut along the
actual PL arc.  The side avoiding the specified disk and the side
containing it are selected internally.  No target map is extended.
-/

noncomputable section
open Set Topology Classical
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear

namespace RauzyN4.ReturningCrosscutSource

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000

local notation "Plane" => EuclideanSpace ℝ (Fin 2)

/-- The actual crosscut determines two actual PL disks.  The disk
`C`, disjoint from the crosscut, chooses which of the two sides is
retained. -/
theorem exists_planar_disk_pair_with_selected_hole
    {D C A : Set Plane} (hD : IsPLBall 2 D) (hC : IsPLBall 2 C)
    (hCD : C ⊆ D) (hA : IsPLBall 1 A) {p q : Plane}
    (hcut : Schoenflies.IsCrosscut (frontier D) A p q) (hCA : Disjoint C A) :
    ∃ U V : Set Plane,
      IsPLBall 2 U ∧ IsPLBall 2 V ∧ U ∪ V = D ∧ U ∩ V = A ∧
      U ⊆ D ∧ V ⊆ D ∧ Disjoint U C ∧ C ⊆ V ∧
      IsPLBall 1 (U ∩ frontier D) ∧ IsPLBall 1 (V ∩ frontier D) ∧
      frontier U = A ∪ (U ∩ frontier D) ∧
      frontier V = A ∪ (V ∩ frontier D) := by
  obtain ⟨U, V, hU, hV, hcover, hmeet, hUF, hVF, hAU, hAV, hUB, hVB, hside⟩ :=
    exists_isPLBall_pair_with_boundary_arcs_of_isCrosscut hD hA hcut
  have hUD : U ⊆ D := subset_union_left.trans hcover.subset
  have hVD : V ⊆ D := subset_union_right.trans hcover.subset
  have hfront (W : Set Plane) (hW : IsPLBall 2 W) (hWD : W ⊆ D)
      (hWA : frontier W ⊆ frontier D ∪ A) (hAW : A ⊆ frontier W) :
      frontier W = A ∪ (W ∩ frontier D) := by
    apply Subset.antisymm
    · intro x hx
      rcases hWA hx with hxD | hxA
      · exact Or.inr ⟨hW.isPolyhedron.isClosed.frontier_subset hx, hxD⟩
      · exact Or.inl hxA
    · rintro x (hxA | hxD)
      · exact hAW hxA
      · exact ⟨subset_closure hxD.1, fun hx => hxD.2.2 (interior_mono hWD hx)⟩
  have hUfront := hfront U hU hUD hUF hAU
  have hVfront := hfront V hV hVD hVF hAV
  rcases hside C hC hCD (hCA.mono_left interior_subset) with hCU | hCV
  · refine ⟨V, U, hV, hU, ?_, ?_, hVD, hUD, ?_, hCU, hVB, hUB, hVfront, hUfront⟩
    · exact (union_comm V U).trans hcover
    · exact (inter_comm V U).trans hmeet
    · exact disjoint_left.mpr fun x hxV hxC =>
        disjoint_left.mp hCA hxC (hmeet.subset ⟨hCU hxC, hxV⟩)
  · refine ⟨U, V, hU, hV, hcover, hmeet, hUD, hVD, ?_, hCV, hUB, hVB, hUfront, hVfront⟩
    exact disjoint_left.mpr fun x hxU hxC =>
      disjoint_left.mp hCA hxC (hmeet.subset ⟨hxU, hCV hxC⟩)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- The selected disk decomposition is transported back to the
original source disk in its original ambient space.  Both actual
boundary arcs and both actual disk parametrizations are outputs. -/
theorem exists_disk_pair_with_selected_hole
    {D C A : Set E} {r : (Fin 3 → ℝ) → E}
    (hr : IsPLHomeomorphOn r (stdSimplex ℝ (Fin 3)) D)
    (hC : IsPLBall 2 C) (hCD : C ⊆ D) {γ : ℝ → E}
    (hγ : IsPLHomeomorphOn γ (Icc 0 1) A) (hAD : A ⊆ D)
    (hends : A ∩ r '' stdSimplexBoundary 2 = {γ 0, γ 1}) (hCA : Disjoint C A) :
    ∃ (U V B₀ B₁ : Set E) (u v : (Fin 3 → ℝ) → E),
      IsPLHomeomorphOn u (stdSimplex ℝ (Fin 3)) U ∧
      IsPLHomeomorphOn v (stdSimplex ℝ (Fin 3)) V ∧
      U ∪ V = D ∧ U ∩ V = A ∧ U ⊆ D ∧ V ⊆ D ∧
      Disjoint U C ∧ C ⊆ V ∧ IsPLBall 1 B₀ ∧ IsPLBall 1 B₁ ∧
      u '' stdSimplexBoundary 2 = A ∪ B₀ ∧
      v '' stdSimplexBoundary 2 = A ∪ B₁ ∧
      U ∩ r '' stdSimplexBoundary 2 = B₀ ∧
      V ∩ r '' stdSimplexBoundary 2 = B₁ := by
  have hD : IsPLBall 2 D := ⟨r, hr⟩
  have hA : IsPLBall 1 A := (isPLBall_Icc zero_lt_one).of_isPLHomeomorphOn hγ
  obtain ⟨J, σ, hJ, hσ⟩ := exists_planar_coordinates_of_isPLBall_two hD
  let R := closure (Schoenflies.inside J)
  have hR : IsPLBall 2 R := isPLBall_closure_inside_of_isPLSphere_one hJ
  have hrimD : r '' stdSimplexBoundary 2 ⊆ D :=
    (image_mono (fun _ hx => hx.1)).trans hr.image_eq.subset
  have hσrim : σ '' (r '' stdSimplexBoundary 2) = J := by
    rw [← image_comp]
    exact (hr.trans hσ).image_stdSimplexBoundary.trans
      (frontier_closure_inside_of_isPLSphere_one hJ)
  have hσC := hσ.restrict hC.isPolyhedron hCD
  have hσA := hσ.restrict hA.isPolyhedron hAD
  have hC' : IsPLBall 2 (σ '' C) := hC.of_isPLHomeomorphOn hσC
  have hA' : IsPLBall 1 (σ '' A) := hA.of_isPLHomeomorphOn hσA
  have hC'R : σ '' C ⊆ R := image_subset_iff.mpr (hσ.bijOn.mapsTo.mono_left hCD)
  have hdis : Disjoint (σ '' C) (σ '' A) := by
    apply disjoint_left.mpr
    rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, hyx⟩
    have hxy := hσ.bijOn.injOn (hAD hy) (hCD hx) hyx
    exact disjoint_left.mp hCA hx (hxy ▸ hy)
  have hcut := isCrosscut_image_of_disk_arc hJ hσ hσrim hrimD hγ hAD hends
  rw [← frontier_closure_inside_of_isPLSphere_one hJ] at hcut
  obtain ⟨U, V, hU, hV, hcover, hmeet, hUR, hVR, hUC, hCV,
      hB₀, hB₁, hUfront, hVfront⟩ :=
    exists_planar_disk_pair_with_selected_hole hR hC' hC'R hA' hcut hdis
  let τ := Function.invFunOn σ D
  have hτ : IsPLHomeomorphOn τ R D := hσ.symm
  have hτU := hτ.restrict hU.isPolyhedron hUR
  have hτV := hτ.restrict hV.isPolyhedron hVR
  have hτB₀ := hτ.restrict hB₀.isPolyhedron (inter_subset_left.trans hUR)
  have hτB₁ := hτ.restrict hB₁.isPolyhedron (inter_subset_left.trans hVR)
  have hτimage (S : Set E) (hSD : S ⊆ D) : τ '' (σ '' S) = S := by
    rw [← image_comp]
    exact (show EqOn (τ ∘ σ) id S from fun _ hx =>
      hσ.bijOn.invOn_invFunOn.1 (hSD hx)).image_eq.trans (image_id S)
  have hτrim : τ '' frontier R = r '' stdSimplexBoundary 2 := by
    rw [frontier_closure_inside_of_isPLSphere_one hJ, ← hσrim]
    exact hτimage _ hrimD
  obtain ⟨u, hu⟩ := hU
  obtain ⟨v, hv⟩ := hV
  refine ⟨τ '' U, τ '' V, τ '' (U ∩ frontier R), τ '' (V ∩ frontier R),
    τ ∘ u, τ ∘ v, hu.trans hτU, hv.trans hτV, ?_, ?_,
    image_subset_iff.mpr (hτ.bijOn.mapsTo.mono_left hUR),
    image_subset_iff.mpr (hτ.bijOn.mapsTo.mono_left hVR), ?_, ?_,
    hB₀.of_isPLHomeomorphOn hτB₀, hB₁.of_isPLHomeomorphOn hτB₁, ?_, ?_, ?_, ?_⟩
  · rw [← image_union, hcover]
    exact hτ.image_eq
  · rw [← hτ.bijOn.injOn.image_inter hUR hVR, hmeet]
    exact hτimage A hAD
  · apply disjoint_left.mpr
    rintro _ ⟨x, hxU, rfl⟩ hxC
    have hστ : σ (τ x) = x := hσ.bijOn.invOn_invFunOn.2 (hUR hxU)
    exact disjoint_left.mp hUC hxU ⟨τ x, hxC, hστ⟩
  · intro x hxC
    exact ⟨σ x, hCV ⟨x, hxC, rfl⟩, hσ.bijOn.invOn_invFunOn.1 (hCD hxC)⟩
  · rw [image_comp, hu.image_stdSimplexBoundary, hUfront, image_union, hτimage A hAD]
  · rw [image_comp, hv.image_stdSimplexBoundary, hVfront, image_union, hτimage A hAD]
  · rw [← hτrim, ← hτ.bijOn.injOn.image_inter hUR hR.isPolyhedron.isClosed.frontier_subset]
  · rw [← hτrim, ← hτ.bijOn.injOn.image_inter hVR hR.isPolyhedron.isClosed.frontier_subset]

end RauzyN4.ReturningCrosscutSource
