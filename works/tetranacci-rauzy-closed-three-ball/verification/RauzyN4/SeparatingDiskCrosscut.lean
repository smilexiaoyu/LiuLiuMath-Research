import RauzyN4.RectangleTransverseArc

/-!
An internally chosen proper crosscut meeting an actual separating
crosscut exactly once.  Opposite sides are derived from the two actual
closed carriers; no orientation or rectangle-side conclusion is an
input.  This supplies the new link arc for boundary endpoint repair.
-/
noncomputable section

open Set Topology Classical
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear

namespace RauzyN4.SeparatingDiskCrosscut

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3400000

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]

private theorem no_bridge
    {D F X Y C : Set E} (hX : IsClosed X) (hY : IsClosed Y)
    (hcover : D ⊆ X ∪ Y) (hmeet : D ∩ (X ∩ Y) = F)
    (hC : IsPreconnected C) (hCD : C ⊆ D) (hCF : Disjoint C F)
    {p q : E} (hpC : p ∈ C) (hpX : p ∈ X) (hpF : p ∉ F)
    (hqC : q ∈ C) (hqY : q ∈ Y) (hqF : q ∉ F) : False := by
  have hdis : C ∩ (X ∩ Y) = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    rintro z ⟨hzC, hzXY⟩
    exact disjoint_left.mp hCF hzC (hmeet.subset ⟨hCD hzC, hzXY⟩)
  rcases isPreconnected_iff_subset_of_disjoint_closed.mp hC X Y hX hY
      (hCD.trans hcover) hdis with hCX | hCY
  · exact hqF (hmeet.subset ⟨hCD hqC, hCX hqC, hqY⟩)
  · exact hpF (hmeet.subset ⟨hCD hpC, hpX, hCY hpC⟩)

/-- The actual two closed sides force the endpoints to opposite sides
of an internally produced rectangle coordinate.  The resulting proper
PL arc has the exact endpoint values and a single interior crossing. -/
theorem exists_transverse_crosscut_of_actual_closed_separation_with_midpoint
    {D F X Y : Set E} {r : (Fin 3 → ℝ) → E}
    (hr : IsPLHomeomorphOn r (stdSimplex ℝ (Fin 3)) D)
    {η : ℝ → E} (hη : IsPLHomeomorphOn η (Icc (0 : ℝ) 1) F)
    (hFD : F ⊆ D) (hFbd : F ∩ (r '' stdSimplexBoundary 2) = {η 0, η 1})
    (hX : IsClosed X) (hY : IsClosed Y)
    (hcover : D ⊆ X ∪ Y) (hmeet : D ∩ (X ∩ Y) = F)
    {p q : E} (hpBd : p ∈ r '' stdSimplexBoundary 2)
    (hqBd : q ∈ r '' stdSimplexBoundary 2)
    (hpX : p ∈ X) (hpF : p ∉ F) (hqY : q ∈ Y) (hqF : q ∉ F) :
    ∃ (A : Set E) (β : ℝ → E) (c : E),
      IsPLHomeomorphOn β (Icc (0 : ℝ) 1) A ∧ A ⊆ D ∧
      β 0 = p ∧ β 1 = q ∧ β (1 / 2) = c ∧
      A ∩ (r '' stdSimplexBoundary 2) = {p, q} ∧
      A ∩ F = {c} ∧ c ∈ D ∧ c ∉ r '' stdSimplexBoundary 2 ∧ c = η (1 / 2) := by
  obtain ⟨φ, hφ, hφmid, hφBd⟩ :=
    ProperArcRectangleCoordinates.exists_rectangle_fixing_arc hr hη hFD hFbd
  let P := ProperArcRectangleCoordinates.rectangle
  let R := ProperArcRectangleCoordinates.rim
  let M := RectangleTransverseArc.middle
  let invφ := Function.invFunOn φ P
  let p' := invφ p
  let q' := invφ q
  have hBdD : r '' stdSimplexBoundary 2 ⊆ D :=
    image_subset_iff.mpr fun _ hz => hr.bijOn.mapsTo hz.1
  have hpP : p' ∈ P := hφ.symm.bijOn.mapsTo (hBdD hpBd)
  have hqP : q' ∈ P := hφ.symm.bijOn.mapsTo (hBdD hqBd)
  have hφp : φ p' = p := hφ.bijOn.invOn_invFunOn.2 (hBdD hpBd)
  have hφq : φ q' = q := hφ.bijOn.invOn_invFunOn.2 (hBdD hqBd)
  have hRP : R ⊆ P := ProperArcRectangleCoordinates.rim_subset_rectangle
  have hpR : p' ∈ R := by
    obtain ⟨z, hz, hzp⟩ := hφBd.symm.subset hpBd
    have heq : p' = z := by
      change Function.invFunOn φ P p = z
      rw [← hzp]
      exact hφ.bijOn.invOn_invFunOn.1 (hRP hz)
    exact heq.symm ▸ hz
  have hqR : q' ∈ R := by
    obtain ⟨z, hz, hzq⟩ := hφBd.symm.subset hqBd
    have heq : q' = z := by
      change Function.invFunOn φ P q = z
      rw [← hzq]
      exact hφ.bijOn.invOn_invFunOn.1 (hRP hz)
    exact heq.symm ▸ hz
  have hMP : M ⊆ P := by
    rintro z ⟨hz, hz0⟩
    exact ⟨hz, (show z.2 = 0 from hz0).symm ▸ (by norm_num)⟩
  have hzero (z : ℝ × ℝ) (hz : z ∈ P) : φ z ∈ F ↔ z.2 = 0 := by
    constructor
    · intro hzF
      obtain ⟨t, ht, hηt⟩ := hη.bijOn.surjOn hzF
      have hEq : (t, (0 : ℝ)) = z := hφ.bijOn.injOn
        ⟨ht, by norm_num⟩ hz ((hφmid t ht).trans hηt)
      exact (congrArg Prod.snd hEq).symm
    · intro hz0
      have hEq : z = (z.1, 0) := Prod.ext rfl hz0
      rw [hEq, hφmid z.1 hz.1]
      exact hη.bijOn.mapsTo hz.1
  have hpne : p'.2 ≠ 0 := by
    intro h
    exact hpF (hφp ▸ (hzero p' hpP).mpr h)
  have hqne : q'.2 ≠ 0 := by
    intro h
    exact hqF (hφq ▸ (hzero q' hqP).mpr h)
  have hnoSame (J : Set (ℝ × ℝ)) (hJ : Convex ℝ J)
      (hJzero : ∀ z ∈ J, z.2 ≠ 0) (hpJ : p' ∈ J) (hqJ : q' ∈ J) : False := by
    let C := φ '' segment ℝ p' q'
    have hsegP : segment ℝ p' q' ⊆ P :=
      ((convex_Icc (0 : ℝ) 1).prod (convex_Icc (-1 : ℝ) 1)).segment_subset hpP hqP
    have hsegJ : segment ℝ p' q' ⊆ J := hJ.segment_subset hpJ hqJ
    have hC : IsPreconnected C := (convex_segment p' q').isPreconnected.image φ
      (hφ.isPiecewiseAffineOn.continuousOn.mono hsegP)
    have hCD : C ⊆ D := (image_mono hsegP).trans hφ.image_eq.subset
    have hCF : Disjoint C F := by
      apply disjoint_left.mpr
      rintro z ⟨w, hw, rfl⟩ hwF
      exact hJzero w (hsegJ hw) ((hzero w (hsegP hw)).mp hwF)
    have hpC : p ∈ C := ⟨p', left_mem_segment ℝ p' q', hφp⟩
    have hqC : q ∈ C := ⟨q', right_mem_segment ℝ p' q', hφq⟩
    exact no_bridge hX hY hcover hmeet hC hCD hCF hpC hpX hpF hqC hqY hqF
  have hopp : (p'.2 < 0 ∧ 0 < q'.2) ∨ (q'.2 < 0 ∧ 0 < p'.2) := by
    rcases lt_or_gt_of_ne hpne with hpneg | hppos
    · rcases lt_or_gt_of_ne hqne with hqneg | hqpos
      · exact (hnoSame (univ ×ˢ Iio (0 : ℝ)) (convex_univ.prod (convex_Iio (0 : ℝ)))
          (fun z hz => hz.2.ne) ⟨mem_univ _, hpneg⟩ ⟨mem_univ _, hqneg⟩).elim
      · exact Or.inl ⟨hpneg, hqpos⟩
    · rcases lt_or_gt_of_ne hqne with hqneg | hqpos
      · exact Or.inr ⟨hqneg, hppos⟩
      · exact (hnoSame (univ ×ˢ Ioi (0 : ℝ)) (convex_univ.prod (convex_Ioi (0 : ℝ)))
          (fun z hz => hz.2.ne') ⟨mem_univ _, hppos⟩ ⟨mem_univ _, hqpos⟩).elim
  obtain ⟨A₀, β₀, hβ₀, hA₀P, hβ₀0, hβ₀1, hβ₀half, hA₀R, hA₀M⟩ :=
    RectangleTransverseArc.exists_of_opposite_heights hpR hqR hopp
  have hA₀poly : IsPolyhedron A₀ := by
    rw [← hβ₀.image_eq]
    exact hβ₀.isPiecewiseAffineOn.isPolyhedron_image isHPolytope_Icc.isPolyhedron
  let A := φ '' A₀
  let β := φ ∘ β₀
  let c := φ RectangleTransverseArc.centre
  have hβ : IsPLHomeomorphOn β (Icc (0 : ℝ) 1) A :=
    hβ₀.trans (hφ.restrict hA₀poly hA₀P)
  have hφM : φ '' M = F := by
    apply Subset.antisymm
    · rintro z ⟨w, hw, rfl⟩
      exact (hzero w (hMP hw)).mpr hw.2
    · intro z hz
      obtain ⟨t, ht, rfl⟩ := hη.bijOn.surjOn hz
      exact ⟨(t, 0), ⟨ht, rfl⟩, hφmid t ht⟩
  have hAR : A ∩ (r '' stdSimplexBoundary 2) = {p, q} := by
    change φ '' A₀ ∩ (r '' stdSimplexBoundary 2) = {p, q}
    rw [← hφBd, ← hφ.bijOn.injOn.image_inter hA₀P hRP,
      hA₀R, image_pair, hφp, hφq]
  have hAF : A ∩ F = {c} := by
    change φ '' A₀ ∩ F = {φ RectangleTransverseArc.centre}
    rw [← hφM, ← hφ.bijOn.injOn.image_inter hA₀P hMP, hA₀M, image_singleton]
  have hcP : RectangleTransverseArc.centre ∈ P := by norm_num [P]
  have hcNotR : RectangleTransverseArc.centre ∉ R := by
    intro h
    have hInt : RectangleTransverseArc.centre ∈ interior P := by
      change (1 / 2, (0 : ℝ)) ∈ interior (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1)
      rw [interior_prod_eq, interior_Icc, interior_Icc]
      norm_num
    exact (ProperArcRectangleCoordinates.rim_eq_frontier.subset h).2 hInt
  have hcNotBd : c ∉ r '' stdSimplexBoundary 2 := by
    intro hcBd
    obtain ⟨z, hz, hzc⟩ := hφBd.symm.subset hcBd
    have heq : z = RectangleTransverseArc.centre := hφ.bijOn.injOn (hRP hz) hcP hzc
    exact hcNotR (heq ▸ hz)
  refine ⟨A, β, c, hβ, (image_mono hA₀P).trans hφ.image_eq.subset,
    ?_, ?_, ?_, hAR, hAF, hφ.bijOn.mapsTo hcP, hcNotBd, ?_⟩
  · change φ (β₀ 0) = p
    rw [hβ₀0, hφp]
  · change φ (β₀ 1) = q
    rw [hβ₀1, hφq]
  · change φ (β₀ (1 / 2)) = φ RectangleTransverseArc.centre
    rw [hβ₀half]
  · exact hφmid (1 / 2) (by norm_num)

/-- The original interface, retaining the same exact endpoints. -/
theorem exists_transverse_crosscut_of_actual_closed_separation
    {D F X Y : Set E} {r : (Fin 3 → ℝ) → E}
    (hr : IsPLHomeomorphOn r (stdSimplex ℝ (Fin 3)) D)
    {η : ℝ → E} (hη : IsPLHomeomorphOn η (Icc (0 : ℝ) 1) F)
    (hFD : F ⊆ D) (hFbd : F ∩ (r '' stdSimplexBoundary 2) = {η 0, η 1})
    (hX : IsClosed X) (hY : IsClosed Y)
    (hcover : D ⊆ X ∪ Y) (hmeet : D ∩ (X ∩ Y) = F)
    {p q : E} (hpBd : p ∈ r '' stdSimplexBoundary 2)
    (hqBd : q ∈ r '' stdSimplexBoundary 2)
    (hpX : p ∈ X) (hpF : p ∉ F) (hqY : q ∈ Y) (hqF : q ∉ F) :
    ∃ (A : Set E) (β : ℝ → E) (c : E),
      IsPLHomeomorphOn β (Icc (0 : ℝ) 1) A ∧ A ⊆ D ∧
      β 0 = p ∧ β 1 = q ∧ β (1 / 2) = c ∧
      A ∩ (r '' stdSimplexBoundary 2) = {p, q} ∧
      A ∩ F = {c} ∧ c ∈ D ∧ c ∉ r '' stdSimplexBoundary 2 := by
  obtain ⟨A, β, c, hβ, hAD, h0, h1, hm, hBd, hF, hc, hcBd, -⟩ :=
    exists_transverse_crosscut_of_actual_closed_separation_with_midpoint
      hr hη hFD hFbd hX hY hcover hmeet hpBd hqBd hpX hpF hqY hqF
  exact ⟨A, β, c, hβ, hAD, h0, h1, hm, hBd, hF, hc, hcBd⟩

end RauzyN4.SeparatingDiskCrosscut
