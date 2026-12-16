import RauzyN4.ProperArcRectangleCoordinates

/-!
An actual proper crosscut divides an actual PL disk into the two
original closed sides.  Rectangle coordinates fixing the crosscut are
constructed internally.  Connected open halves and their actual closures
determine the side assignment; both exclusive-side witnesses rule out
putting both halves on the same side.  The selected disk's whole boundary
is exactly its old boundary trace together with the original crosscut.
-/

noncomputable section
open Set Topology Classical
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear

namespace RauzyN4.DiskCrosscutSides

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3500000

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]

private abbrev Rect : Set (ℝ × ℝ) := ProperArcRectangleCoordinates.rectangle
private abbrev Rim : Set (ℝ × ℝ) := ProperArcRectangleCoordinates.rim
private abbrev Mid : Set (ℝ × ℝ) := Icc (0 : ℝ) 1 ×ˢ ({0} : Set ℝ)
private abbrev Neg : Set (ℝ × ℝ) := Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 0
private abbrev Pos : Set (ℝ × ℝ) := Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1
private abbrev NegOpen : Set (ℝ × ℝ) := Icc (0 : ℝ) 1 ×ˢ Ico (-1 : ℝ) 0
private abbrev PosOpen : Set (ℝ × ℝ) := Icc (0 : ℝ) 1 ×ˢ Ioc (0 : ℝ) 1

private theorem neg_subset : Neg ⊆ Rect :=
  fun _ h => ⟨h.1, h.2.1, h.2.2.trans zero_le_one⟩

private theorem pos_subset : Pos ⊆ Rect :=
  fun _ h => ⟨h.1, (by norm_num : (-1 : ℝ) ≤ 0).trans h.2.1, h.2.2⟩

private theorem mid_subset_neg : Mid ⊆ Neg := by
  intro z hz
  exact ⟨hz.1, (show z.2 = 0 from hz.2).symm ▸ (by norm_num)⟩

private theorem mid_subset_pos : Mid ⊆ Pos := by
  intro z hz
  exact ⟨hz.1, (show z.2 = 0 from hz.2).symm ▸ (by norm_num)⟩

private theorem halves_cover : Neg ∪ Pos = Rect := by
  apply Subset.antisymm
  · exact union_subset neg_subset pos_subset
  · intro z hz
    by_cases h : z.2 ≤ 0
    · exact Or.inl ⟨hz.1, hz.2.1, h⟩
    · exact Or.inr ⟨hz.1, le_of_not_ge h, hz.2.2⟩

private theorem neg_closure : closure NegOpen = Neg := by
  change closure (Icc (0 : ℝ) 1 ×ˢ Ico (-1 : ℝ) 0) =
    Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 0
  rw [closure_prod_eq, isClosed_Icc.closure_eq, closure_Ico (by norm_num : (-1 : ℝ) ≠ 0)]

private theorem pos_closure : closure PosOpen = Pos := by
  change closure (Icc (0 : ℝ) 1 ×ˢ Ioc (0 : ℝ) 1) =
    Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1
  rw [closure_prod_eq, isClosed_Icc.closure_eq, closure_Ioc (by norm_num : (0 : ℝ) ≠ 1)]

private theorem neg_frontier : frontier Neg = (Neg ∩ Rim) ∪ Mid := by
  change frontier (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 0) = _
  simp only [frontier_prod_eq, isClosed_Icc.closure_eq,
    frontier_Icc (by norm_num : (-1 : ℝ) ≤ 0),
    frontier_Icc (by norm_num : (0 : ℝ) ≤ 1)]
  ext z
  constructor
  · rintro (⟨hs, ht | ht⟩ | ⟨hs, ht⟩)
    · refine Or.inl ⟨⟨hs, ?_⟩, Or.inl ⟨hs, Or.inl ht⟩⟩
      exact (show z.2 = -1 from ht).symm ▸ (by norm_num)
    · exact Or.inr ⟨hs, ht⟩
    · have hsI : z.1 ∈ Icc (0 : ℝ) 1 := by
        rcases hs with h | h
        · exact (show z.1 = 0 from h).symm ▸ (by norm_num)
        · exact (show z.1 = 1 from h).symm ▸ (by norm_num)
      exact Or.inl ⟨⟨hsI, ht⟩, Or.inr ⟨hs, ht.1, ht.2.trans zero_le_one⟩⟩
  · rintro (⟨hN, hR⟩ | hM)
    · rcases hR with ⟨_, ht | ht⟩ | ⟨hs, _⟩
      · exact Or.inl ⟨hN.1, Or.inl ht⟩
      · have he : z.2 = 1 := ht
        have hle := hN.2.2
        rw [he] at hle
        norm_num at hle
      · exact Or.inr ⟨hs, hN.2⟩
    · exact Or.inl ⟨hM.1, Or.inr hM.2⟩

private theorem pos_frontier : frontier Pos = (Pos ∩ Rim) ∪ Mid := by
  change frontier (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) = _
  simp only [frontier_prod_eq, isClosed_Icc.closure_eq,
    frontier_Icc (by norm_num : (0 : ℝ) ≤ 1)]
  ext z
  constructor
  · rintro (⟨hs, ht | ht⟩ | ⟨hs, ht⟩)
    · exact Or.inr ⟨hs, ht⟩
    · refine Or.inl ⟨⟨hs, ?_⟩, Or.inl ⟨hs, Or.inr ht⟩⟩
      exact (show z.2 = 1 from ht).symm ▸ (by norm_num)
    · have hsI : z.1 ∈ Icc (0 : ℝ) 1 := by
        rcases hs with h | h
        · exact (show z.1 = 0 from h).symm ▸ (by norm_num)
        · exact (show z.1 = 1 from h).symm ▸ (by norm_num)
      exact Or.inl ⟨⟨hsI, ht⟩,
        Or.inr ⟨hs, (by norm_num : (-1 : ℝ) ≤ 0).trans ht.1, ht.2⟩⟩
  · rintro (⟨hP, hR⟩ | hM)
    · rcases hR with ⟨_, ht | ht⟩ | ⟨hs, _⟩
      · have he : z.2 = -1 := ht
        have hle := hP.2.1
        rw [he] at hle
        norm_num at hle
      · exact Or.inl ⟨hP.1, Or.inr ht⟩
      · exact Or.inr ⟨hs, hP.2⟩
    · exact Or.inl ⟨hM.1, Or.inl hM.2⟩

/-- The first actual closed side is an actual PL disk, with the exact
old-rim-plus-crosscut boundary.  No side parameterization is input. -/
theorem exists_first_disk
    {Q Γ X Y : Set E} {r : (Fin 3 → ℝ) → E}
    (hr : IsPLHomeomorphOn r (stdSimplex ℝ (Fin 3)) Q)
    {γ : ℝ → E} (hγ : IsPLHomeomorphOn γ (Icc (0 : ℝ) 1) Γ)
    (hΓQ : Γ ⊆ Q)
    (hmeet : Γ ∩ (r '' stdSimplexBoundary 2) = {γ 0, γ 1})
    (hXclosed : IsClosed X) (hYclosed : IsClosed Y)
    (hQcover : Q ⊆ X ∪ Y) (hQmeet : Q ∩ (X ∩ Y) = Γ)
    (hXne : (Q ∩ (X \ Y)).Nonempty) (hYne : (Q ∩ (Y \ X)).Nonempty) :
    ∃ s : (Fin 3 → ℝ) → E,
      IsPLHomeomorphOn s (stdSimplex ℝ (Fin 3)) (Q ∩ X) ∧
      s '' stdSimplexBoundary 2 = ((Q ∩ X) ∩ (r '' stdSimplexBoundary 2)) ∪ Γ := by
  obtain ⟨G, hG, hGmid, hGBd⟩ :=
    ProperArcRectangleCoordinates.exists_rectangle_fixing_arc hr hγ hΓQ hmeet
  have hzero (z : ℝ × ℝ) (hz : z ∈ Rect) : G z ∈ Γ ↔ z.2 = 0 := by
    constructor
    · intro hzΓ
      obtain ⟨t, ht, hγt⟩ := hγ.bijOn.surjOn hzΓ
      have he : (t, (0 : ℝ)) = z := hG.bijOn.injOn
        ⟨ht, by norm_num⟩ hz ((hGmid t ht).trans hγt)
      exact (congrArg Prod.snd he).symm
    · intro hz0
      have he : z = (z.1, 0) := Prod.ext rfl hz0
      rw [he, hGmid z.1 hz.1]
      exact hγ.bijOn.mapsTo hz.1
  have hGM : G '' Mid = Γ := by
    apply Subset.antisymm
    · rintro z ⟨w, hw, rfl⟩
      exact (hzero w (neg_subset (mid_subset_neg hw))).mpr hw.2
    · intro z hz
      obtain ⟨t, ht, rfl⟩ := hγ.bijOn.surjOn hz
      exact ⟨(t, 0), ⟨ht, rfl⟩, hGmid t ht⟩
  have hGcover : G '' Neg ∪ G '' Pos = Q := by
    rw [← image_union, halves_cover, hG.image_eq]
  have hΓN : Γ ⊆ G '' Neg := hGM.symm.subset.trans (image_mono mid_subset_neg)
  have hΓP : Γ ⊆ G '' Pos := hGM.symm.subset.trans (image_mono mid_subset_pos)
  have choose_side (H O : Set (ℝ × ℝ)) (hHR : H ⊆ Rect) (hOR : O ⊆ Rect)
      (hclosure : closure O = H) (hO : IsPreconnected O)
      (hOzero : ∀ z ∈ O, z.2 ≠ 0) : G '' H ⊆ X ∨ G '' H ⊆ Y := by
    have hImage : IsPreconnected (G '' O) :=
      hO.image G (hG.isPiecewiseAffineOn.continuousOn.mono hOR)
    have hImageQ : G '' O ⊆ Q := (image_mono hOR).trans hG.image_eq.subset
    have hdisjoint : (G '' O) ∩ (X ∩ Y) = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      rintro z ⟨⟨w, hw, rfl⟩, hx, hy⟩
      exact hOzero w hw ((hzero w (hOR hw)).mp
        (hQmeet.subset ⟨hG.bijOn.mapsTo (hOR hw), hx, hy⟩))
    have hDense : G '' H ⊆ closure (G '' O) := by
      rintro z ⟨w, hw, rfl⟩
      exact ((hG.isPiecewiseAffineOn.continuousOn w (hHR hw)).mono hOR).mem_closure_image
        (hclosure.symm.subset hw)
    rcases isPreconnected_iff_subset_of_disjoint_closed.mp hImage X Y hXclosed hYclosed
        (hImageQ.trans hQcover) hdisjoint with hOX | hOY
    · exact Or.inl (hDense.trans (closure_minimal hOX hXclosed))
    · exact Or.inr (hDense.trans (closure_minimal hOY hYclosed))
  have hNO : NegOpen ⊆ Rect :=
    fun _ h => neg_subset ⟨h.1, h.2.1, h.2.2.le⟩
  have hPO : PosOpen ⊆ Rect :=
    fun _ h => pos_subset ⟨h.1, h.2.1.le, h.2.2⟩
  have hNchoice := choose_side Neg NegOpen neg_subset hNO neg_closure
    ((convex_Icc (0 : ℝ) 1).prod (convex_Ico (-1 : ℝ) 0)).isPreconnected
      (fun _ h => h.2.2.ne)
  have hPchoice := choose_side Pos PosOpen pos_subset hPO pos_closure
    ((convex_Icc (0 : ℝ) 1).prod (convex_Ioc (0 : ℝ) 1)).isPreconnected
      (fun _ h => h.2.1.ne')
  have side_eq {A B : Set E} (hAB : A ∪ B = Q) (hAX : A ⊆ X)
      (hBY : B ⊆ Y) (hΓA : Γ ⊆ A) : A = Q ∩ X := by
    apply Subset.antisymm
    · intro z hz
      exact ⟨hAB.subset (Or.inl hz), hAX hz⟩
    · rintro z ⟨hzQ, hzX⟩
      rcases hAB.symm.subset hzQ with hzA | hzB
      · exact hzA
      · exact hΓA (hQmeet.subset ⟨hzQ, hzX, hBY hzB⟩)
  have hNegBall : IsPLBall 2 Neg :=
    isPLBall_two_prod (isPLBall_Icc zero_lt_one) (isPLBall_Icc (by norm_num))
  have hPosBall : IsPLBall 2 Pos :=
    isPLBall_two_prod (isPLBall_Icc zero_lt_one) (isPLBall_Icc zero_lt_one)
  have hex : ∃ H : Set (ℝ × ℝ), IsPLBall 2 H ∧ H ⊆ Rect ∧
      frontier H = (H ∩ Rim) ∪ Mid ∧ G '' H = Q ∩ X := by
    rcases hNchoice with hNX | hNY <;> rcases hPchoice with hPX | hPY
    · obtain ⟨z, hzQ, _, hzX⟩ := hYne
      rcases hGcover.symm.subset hzQ with hzN | hzP
      · exact (hzX (hNX hzN)).elim
      · exact (hzX (hPX hzP)).elim
    · exact ⟨Neg, hNegBall, neg_subset, neg_frontier, side_eq hGcover hNX hPY hΓN⟩
    · exact ⟨Pos, hPosBall, pos_subset, pos_frontier,
        side_eq ((union_comm _ _).trans hGcover) hPX hNY hΓP⟩
    · obtain ⟨z, hzQ, _, hzY⟩ := hXne
      rcases hGcover.symm.subset hzQ with hzN | hzP
      · exact (hzY (hNY hzN)).elim
      · exact (hzY (hPY hzP)).elim
  obtain ⟨H, hHball, hHR, hHfront, hHX⟩ := hex
  have hGH := hG.restrict hHball.isPolyhedron hHR
  obtain ⟨k, hk⟩ := hHball
  have hs : IsPLHomeomorphOn (G ∘ k) (stdSimplex ℝ (Fin 3)) (Q ∩ X) := by
    rw [← hHX]
    exact hk.trans hGH
  have hkBd : k '' stdSimplexBoundary 2 = frontier H :=
    MarkedDiskRectangle.image_boundary_eq_frontier hk
  refine ⟨G ∘ k, hs, ?_⟩
  calc
    (G ∘ k) '' stdSimplexBoundary 2 = G '' (k '' stdSimplexBoundary 2) := image_comp G k _
    _ = G '' frontier H := by rw [hkBd]
    _ = G '' ((H ∩ Rim) ∪ Mid) := by rw [hHfront]
    _ = (G '' H ∩ G '' Rim) ∪ G '' Mid := by
      rw [image_union, hG.bijOn.injOn.image_inter hHR
        ProperArcRectangleCoordinates.rim_subset_rectangle]
    _ = ((Q ∩ X) ∩ (r '' stdSimplexBoundary 2)) ∪ Γ := by rw [hHX, hGBd, hGM]

end RauzyN4.DiskCrosscutSides
