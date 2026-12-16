import RauzyN4.AnnularStripComplement
import RauzyN4.SurfaceProperArcStrip
import RauzyN4.SurfaceBoundaryArcChoice

/-!
An actual proper arc joining different boundary components cuts a finite
surface to one connected finite surface and increases its Euler
characteristic by exactly one.  The removed rectangle and the literal
closed complement are constructed; the new seam and retained original
boundary carriers are identified in the same ambient space.
-/

noncomputable section
open Set Topology Classical
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear

namespace RauzyN4.SurfaceProperArcCut

open AnnularStripComplement

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000000

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]

private abbrev I : Set ℝ := Icc (0 : ℝ) 1
private abbrev J : Set ℝ := Icc (-1 : ℝ) 1
private abbrev Rect := ProperArcRectangleCoordinates.rectangle
private abbrev Rim := ProperArcRectangleCoordinates.rim

/-- The whole finite cut is obtained from the actual proper rectangle.
Only one end component is needed for the connected bridge: its
complementary boundary arc joins both new seam arcs. -/
theorem exists_actual_connected_cut_of_strip
    (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces]
    (hK : IsCombinatorialManifoldWithBoundary 2 K) (hKc : IsConnected K.space)
    {C₀ W : Set E} (hC₀ : IsPLSphere 1 C₀)
    (hC₀Bd : C₀ ⊆ (boundaryComplex 2 K).space)
    {ρ : ℝ × ℝ → E} (hρ : IsPLHomeomorphOn ρ Rect W) (hWK : W ⊆ K.space)
    (hproper : ∀ p ∈ Rect, ρ p ∈ (boundaryComplex 2 K).space ↔ p.1 = 0 ∨ p.1 = 1)
    (h₀ : ∀ s ∈ J, ρ (0, s) ∈ C₀) (h₁ : ∀ s ∈ J, ρ (1, s) ∉ C₀) :
    ∃ (R : Geometry.SimplicialComplex ℝ E) (hRfin : R.faces.Finite),
      letI := hRfin.to_subtype
      IsCombinatorialManifoldWithBoundary 2 R ∧ IsConnected R.space ∧
      eulerChar R = eulerChar K + 1 ∧
      R.space = closure (K.space \ W) ∧ R.space ⊆ K.space ∧
      W ∪ R.space = K.space ∧ W ∩ R.space = sideArc ρ (-1) ∪ sideArc ρ 1 ∧
      R.space ∩ (boundaryComplex 2 K).space =
        closure ((boundaryComplex 2 K).space \ (endArc ρ 0 ∪ endArc ρ 1)) ∧
      (boundaryComplex 2 R).space = closure ((boundaryComplex 2 K).space \ W) ∪
        (sideArc ρ (-1) ∪ sideArc ρ 1) := by
  classical
  have hm : (-1 : ℝ) ∈ J := by norm_num
  have hp : (1 : ℝ) ∈ J := by norm_num
  have h0 : (0 : ℝ) ∈ I := by norm_num
  have h1 : (1 : ℝ) ∈ I := by norm_num
  have he₀ := end_product hρ h0
  have he₁ := end_product hρ h1
  have hsMinus := side_product hρ hm
  have hsPlus := side_product hρ hp
  have he₀ball : IsPLBall 1 (endArc ρ 0) := (isPLBall_Icc (by norm_num)).of_isPLHomeomorphOn he₀
  have he₁ball : IsPLBall 1 (endArc ρ 1) := (isPLBall_Icc (by norm_num)).of_isPLHomeomorphOn he₁
  have hsMinusBall : IsPLBall 1 (sideArc ρ (-1)) := (isPLBall_Icc zero_lt_one).of_isPLHomeomorphOn hsMinus
  have hsPlusBall : IsPLBall 1 (sideArc ρ 1) := (isPLBall_Icc zero_lt_one).of_isPLHomeomorphOn hsPlus
  have he₀C : endArc ρ 0 ⊆ C₀ := by rintro x ⟨s, hs, rfl⟩; exact h₀ s hs
  have he₁notC : Disjoint C₀ (endArc ρ 1) := by
    apply disjoint_left.mpr
    rintro x hxC ⟨s, hs, rfl⟩
    exact h₁ s hs hxC
  have hedis : Disjoint (endArc ρ 0) (endArc ρ 1) := he₁notC.mono_left he₀C
  have hsdis : Disjoint (sideArc ρ (-1)) (sideArc ρ 1) := by
    apply disjoint_left.mpr
    rintro x ⟨t, ht, htx⟩ ⟨u, hu, hux⟩
    have he := congrArg Prod.snd (hρ.bijOn.injOn ⟨ht, hm⟩ ⟨hu, hp⟩ (htx.trans hux.symm))
    norm_num at he
  have hWbd : W ∩ (boundaryComplex 2 K).space = endArc ρ 0 ∪ endArc ρ 1 := by
    apply Subset.antisymm
    · rintro x ⟨hxW, hxBd⟩
      obtain ⟨⟨t, s⟩, hts, rfl⟩ := hρ.bijOn.surjOn hxW
      rcases (hproper (t, s) hts).mp hxBd with ht | ht
      · exact Or.inl ⟨s, hts.2, congrArg (fun t => ρ (t, s)) ht.symm⟩
      · exact Or.inr ⟨s, hts.2, congrArg (fun t => ρ (t, s)) ht.symm⟩
    · rintro x (⟨s, hs, rfl⟩ | ⟨s, hs, rfl⟩)
      · exact ⟨hρ.bijOn.mapsTo ⟨h0, hs⟩, (hproper (0, s) ⟨h0, hs⟩).mpr (Or.inl rfl)⟩
      · exact ⟨hρ.bijOn.mapsTo ⟨h1, hs⟩, (hproper (1, s) ⟨h1, hs⟩).mpr (Or.inr rfl)⟩
  have hWC₀ : W ∩ C₀ = endArc ρ 0 := by
    apply Subset.antisymm
    · rintro x ⟨hxW, hxC⟩
      rcases hWbd.subset ⟨hxW, hC₀Bd hxC⟩ with hx | hx
      · exact hx
      · exact (disjoint_left.mp he₁notC hxC hx).elim
    · rintro x ⟨s, hs, rfl⟩
      exact ⟨hρ.bijOn.mapsTo ⟨h0, hs⟩, h₀ s hs⟩
  obtain ⟨hb₀, _, hmeet₀⟩ := circle_arc_complement hC₀ (by norm_num) he₀ he₀C
  have hrectBall : IsPLBall 2 Rect :=
    isPLBall_two_prod (isPLBall_Icc zero_lt_one) (isPLBall_Icc (by norm_num))
  have hWball : IsPLBall 2 W := hrectBall.of_isPLHomeomorphOn hρ
  obtain ⟨B, hBfin, hBspace⟩ := hWball.isPolyhedron.exists_simplicialComplex
  letI : Finite B.faces := hBfin.to_subtype
  have hB : IsPLBall 2 B.space := hBspace.symm ▸ hWball
  have hρB : IsPLHomeomorphOn ρ Rect B.space := hBspace.symm ▸ hρ
  have hBbd : (boundaryComplex 2 B).space = ρ '' Rim := by
    obtain ⟨u, hu⟩ := hrectBall
    have huBd : u '' stdSimplexBoundary 2 = Rim :=
      (MarkedDiskRectangle.image_boundary_eq_frontier hu).trans
        ProperArcRectangleCoordinates.rim_eq_frontier.symm
    have h := (hu.trans hρB).image_stdSimplexBoundary_eq_boundaryComplex B rfl
    rw [image_comp, huBd] at h
    exact h.symm
  obtain ⟨Q, hQfin, hQ, hQspace, _⟩ := interval_pair_complex he₀ball he₁ball hedis
  letI : Finite Q.faces := hQfin.to_subtype
  have hBQ : B.space ∩ (boundaryComplex 2 K).space = Q.space := by
    rw [hBspace, hQspace]
    exact hWbd
  obtain ⟨R, hRfin, hR, hRsp, hRK, hcover, hseam, hOld, hRbd⟩ :=
    FiniteSurfaceComplement.exists_actual_complement K B Q hK
      hB.isCombinatorialManifoldWithBoundary hQ (hBspace.subset.trans hWK) hBQ
  letI : Finite R.faces := hRfin.to_subtype
  have hcutR : R.space = closure (K.space \ W) := by rwa [hBspace] at hRsp
  have hcoverR : W ∪ R.space = K.space := by rwa [hBspace] at hcover
  have hdiff : (boundaryComplex 2 B).space \ (boundaryComplex 2 K).space =
      (sideArc ρ (-1) \ {ρ (0, -1), ρ (1, -1)}) ∪
        (sideArc ρ 1 \ {ρ (0, 1), ρ (1, 1)}) := by
    apply Subset.antisymm
    · rintro x ⟨hxB, hxK⟩
      obtain ⟨p, hpRim, rfl⟩ := hBbd.subset hxB
      have hpRect := ProperArcRectangleCoordinates.rim_subset_rectangle hpRim
      rcases hpRim with hh | hv
      · rcases hh.2 with hm' | hp'
        · have he : p = (p.1, (-1 : ℝ)) := Prod.ext rfl hm'
          rw [he] at hxK ⊢
          refine Or.inl ⟨⟨p.1, hh.1, rfl⟩, ?_⟩
          rintro (h | h)
          · exact hxK (h.symm ▸ (hproper (0, -1) ⟨h0, hm⟩).mpr (Or.inl rfl))
          · exact hxK (h.symm ▸ (hproper (1, -1) ⟨h1, hm⟩).mpr (Or.inr rfl))
        · have he : p = (p.1, (1 : ℝ)) := Prod.ext rfl hp'
          rw [he] at hxK ⊢
          refine Or.inr ⟨⟨p.1, hh.1, rfl⟩, ?_⟩
          rintro (h | h)
          · exact hxK (h.symm ▸ (hproper (0, 1) ⟨h0, hp⟩).mpr (Or.inl rfl))
          · exact hxK (h.symm ▸ (hproper (1, 1) ⟨h1, hp⟩).mpr (Or.inr rfl))
      · exact (hxK ((hproper p hpRect).mpr hv.1)).elim
    · rintro x (⟨⟨t, ht, rfl⟩, hne⟩ | ⟨⟨t, ht, rfl⟩, hne⟩)
      · refine ⟨hBbd.symm.subset ⟨(t, -1), Or.inl ⟨ht, Or.inl rfl⟩, rfl⟩, ?_⟩
        intro hKx
        rcases (hproper (t, -1) ⟨ht, hm⟩).mp hKx with h | h
        · exact hne (Or.inl (congrArg (fun t => ρ (t, -1)) h))
        · exact hne (Or.inr (congrArg (fun t => ρ (t, -1)) h))
      · refine ⟨hBbd.symm.subset ⟨(t, 1), Or.inl ⟨ht, Or.inr rfl⟩, rfl⟩, ?_⟩
        intro hKx
        rcases (hproper (t, 1) ⟨ht, hp⟩).mp hKx with h | h
        · exact hne (Or.inl (congrArg (fun t => ρ (t, 1)) h))
        · exact hne (Or.inr (congrArg (fun t => ρ (t, 1)) h))
  have hseamSet : closure ((boundaryComplex 2 B).space \ (boundaryComplex 2 K).space) =
      sideArc ρ (-1) ∪ sideArc ρ 1 := by
    rw [hdiff, closure_union, hsMinus.closure_sdiff_endpoints zero_lt_one,
      hsPlus.closure_sdiff_endpoints zero_lt_one]
  have hseamR : W ∩ R.space = sideArc ρ (-1) ∪ sideArc ρ 1 := by
    rw [← hBspace]
    exact hseam.trans hseamSet
  have hCdiff₀ : C₀ \ W = C₀ \ endArc ρ 0 := by
    rw [← hWC₀]
    ext x
    simp only [mem_sdiff, mem_inter_iff]
    tauto
  have hbridgeR : closure (C₀ \ endArc ρ 0) ⊆ R.space := by
    rw [hcutR, ← hCdiff₀]
    exact closure_mono (sdiff_subset_sdiff_left (hC₀Bd.trans (boundaryComplex_space_subset 2 K)))
  have hsideMinusR : sideArc ρ (-1) ⊆ R.space := fun x hx =>
    (hseamR.symm.subset (Or.inl hx)).2
  have hsidePlusR : sideArc ρ 1 ⊆ R.space := fun x hx =>
    (hseamR.symm.subset (Or.inr hx)).2
  have hcornerZeroMinus : ρ (0, -1) ∈ closure (C₀ \ endArc ρ 0) :=
    (hmeet₀.symm.subset (Or.inl rfl)).2
  have hcornerZeroPlus : ρ (0, 1) ∈ closure (C₀ \ endArc ρ 0) :=
    (hmeet₀.symm.subset (Or.inr rfl)).2
  have hRc : IsConnected R.space :=
    AnnularCutConnectedness.isConnected_remainder_of_connected_bridge hKc.isPreconnected
      (isPolyhedron_space R).isClosed hWball.isPolyhedron.isClosed
      ((union_comm R.space W).trans hcoverR)
      (fun x hx => hseamR.subset ⟨hx.2, hx.1⟩)
      hsMinusBall.isConnected hsPlusBall.isConnected hb₀.isConnected hsideMinusR hsidePlusR hbridgeR
      ⟨ρ (0, -1), ⟨0, h0, rfl⟩, hcornerZeroMinus⟩
      ⟨ρ (0, 1), hcornerZeroPlus, ⟨0, h0, rfl⟩⟩
  obtain ⟨M, hMfin, _, hMspace, hχM⟩ := interval_pair_complex hsMinusBall hsPlusBall hsdis
  letI : Finite M.faces := hMfin.to_subtype
  have hMseam : M.space = B.space ∩ R.space := by
    rw [hBspace]
    exact hMspace.trans hseamR.symm
  have hχR : eulerChar R = eulerChar K + 1 := by
    have h := eulerChar_eq_add_sub_of_space_union K B R M
      (by rw [hBspace]; exact hcoverR.symm) hMseam
    rw [eulerChar_of_isPLBall B hB, hχM] at h
    omega
  have hOld' : R.space ∩ (boundaryComplex 2 K).space =
      closure ((boundaryComplex 2 K).space \ (endArc ρ 0 ∪ endArc ρ 1)) := by
    rwa [hQspace] at hOld
  have hboundary : (boundaryComplex 2 R).space =
      closure ((boundaryComplex 2 K).space \ W) ∪ (sideArc ρ (-1) ∪ sideArc ρ 1) := by
    rw [hBspace, hseamSet] at hRbd
    exact hRbd
  exact ⟨R, hRfin, hR, hRc, hχR, hcutR, hRK, hcoverR, hseamR, hOld', hboundary⟩


private theorem component_complement_polyhedron
    (B : Geometry.SimplicialComplex ℝ E) [Finite B.faces]
    (c : ConnectedComponents B.space) :
    IsPolyhedron (B.space \ (connectedComponentComplex B c).space) := by
  letI : Finite (ConnectedComponents B.space) := finite_connectedComponents_space B
  letI (d : ConnectedComponents B.space) : Finite (connectedComponentComplex B d).faces :=
    (connectedComponentComplex_faces_finite B d).to_subtype
  have hcover := iUnion_connectedComponentComplex_space B
  have heq : B.space \ (connectedComponentComplex B c).space =
      ⋃ d : {d : ConnectedComponents B.space // d ≠ c},
        (connectedComponentComplex B d.1).space := by
    ext x
    constructor
    · rintro ⟨hxB, hxc⟩
      obtain ⟨d, hxd⟩ := mem_iUnion.mp (hcover.symm.subset hxB)
      exact mem_iUnion.mpr ⟨⟨d, fun h => hxc (h ▸ hxd)⟩, hxd⟩
    · intro hx
      obtain ⟨d, hxd⟩ := mem_iUnion.mp hx
      refine ⟨?_, disjoint_left.mp
        (pairwise_disjoint_connectedComponentComplex_space B d.property) hxd⟩
      exact hcover.subset (mem_iUnion.mpr ⟨d.1, hxd⟩)
  rw [heq]
  exact IsPolyhedron.iUnion fun d => isPolyhedron_space (connectedComponentComplex B d.1)

/-- All carriers remain in the original ambient vector space.  The
Euler equality concerns the actual finite complementary complex. -/
structure Data (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces]
    (A : Set E) (γ : ℝ → E)
    (c₀ c₁ : ConnectedComponents (boundaryComplex 2 K).space) where
  neighborhood : Set E
  parameter : ℝ × ℝ → E
  remainder : Geometry.SimplicialComplex ℝ E
  finite_remainder : remainder.faces.Finite
  product : IsPLHomeomorphOn parameter Rect neighborhood
  neighborhood_subset : neighborhood ⊆ K.space
  center : ∀ t ∈ I, parameter (t, 0) = γ t
  proper : ∀ p ∈ Rect,
    parameter p ∈ (boundaryComplex 2 K).space ↔ p.1 = 0 ∨ p.1 = 1
  zero_end : ∀ s ∈ J,
    parameter (0, s) ∈ (connectedComponentComplex (boundaryComplex 2 K) c₀).space
  one_end : ∀ s ∈ J,
    parameter (1, s) ∈ (connectedComponentComplex (boundaryComplex 2 K) c₁).space
  neighborhood_at_core : ∀ x ∈ A, neighborhood ∈ 𝓝[K.space] x
  manifold : IsCombinatorialManifoldWithBoundary 2 remainder
  connected : IsConnected remainder.space
  orientable : letI : Finite remainder.faces := finite_remainder.to_subtype
    IsOrientable 2 K → IsOrientable 2 remainder
  euler_increment : letI : Finite remainder.faces := finite_remainder.to_subtype
    eulerChar remainder = eulerChar K + 1
  remainder_space : remainder.space = closure (K.space \ neighborhood)
  remainder_subset : remainder.space ⊆ K.space
  cover : neighborhood ∪ remainder.space = K.space
  seam : neighborhood ∩ remainder.space = sideArc parameter (-1) ∪ sideArc parameter 1
  old_boundary_trace : remainder.space ∩ (boundaryComplex 2 K).space =
    closure ((boundaryComplex 2 K).space \ (endArc parameter 0 ∪ endArc parameter 1))
  boundary : (boundaryComplex 2 remainder).space =
    closure ((boundaryComplex 2 K).space \ neighborhood) ∪
      (sideArc parameter (-1) ∪ sideArc parameter 1)
  core_disjoint : Disjoint A remainder.space
  other_boundary_components : ∀ d : ConnectedComponents (boundaryComplex 2 K).space,
    d ≠ c₀ → d ≠ c₁ →
      (connectedComponentComplex (boundaryComplex 2 K) d).space ⊆
        (boundaryComplex 2 remainder).space

/-- A specified actual proper PL arc between distinct actual boundary
components produces the entire connected cut.  No rectangle,
complementary manifold, connectedness, or Euler identity is an input. -/
theorem exists_actual_cut
    (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces]
    (hK : IsCombinatorialManifoldWithBoundary 2 K) (hKc : IsConnected K.space)
    {A : Set E} {γ : ℝ → E} (hγ : IsPLHomeomorphOn γ I A) (hAK : A ⊆ K.space)
    (hproper : A ∩ (boundaryComplex 2 K).space = {γ 0, γ 1})
    (c₀ c₁ : ConnectedComponents (boundaryComplex 2 K).space) (hc : c₁ ≠ c₀)
    (hγ₀ : γ 0 ∈ (connectedComponentComplex (boundaryComplex 2 K) c₀).space)
    (hγ₁ : γ 1 ∈ (connectedComponentComplex (boundaryComplex 2 K) c₁).space) :
    Nonempty (Data K A γ c₀ c₁) := by
  let B := boundaryComplex 2 K
  let C₀ := connectedComponentComplex B c₀
  let C₁ := connectedComponentComplex B c₁
  letI : Finite B.faces := (boundaryComplex_faces_finite 2 K).to_subtype
  letI : Finite C₀.faces := (connectedComponentComplex_faces_finite B c₀).to_subtype
  letI : Finite C₁.faces := (connectedComponentComplex_faces_finite B c₁).to_subtype
  have hB : IsCombinatorialManifold 1 B := isCombinatorialManifold_boundaryComplex K hK
  have hC₀ : IsPLSphere 1 C₀.space :=
    isPLSphere_one_of_edgeGraph_connected C₀ (hB.connectedComponentComplex c₀)
      (edgeGraph_connected_of_isConnected_space C₀
        (isConnected_connectedComponentComplex_space B c₀))
  have hC₀B : C₀.space ⊆ B.space := space_mono_of_faces_subset (fun _ hs => hs.1)
  have hC₁B : C₁.space ⊆ B.space := space_mono_of_faces_subset (fun _ hs => hs.1)
  have hCdis : Disjoint C₁.space C₀.space :=
    pairwise_disjoint_connectedComponentComplex_space B hc
  let Z : Set E := B.space \ C₀.space
  have hZclosed : IsClosed Z := (component_complement_polyhedron B c₀).isClosed
  have hCZ : C₀.space ∪ Z = B.space := by
    apply Subset.antisymm (union_subset hC₀B sdiff_subset)
    intro x hx
    by_cases h : x ∈ C₀.space
    · exact Or.inl h
    · exact Or.inr ⟨hx, h⟩
  have hdis : Disjoint C₀.space Z := disjoint_left.mpr fun _ hx hy => hy.2 hx
  have hγ₁Z : γ 1 ∈ Z := ⟨hC₁B hγ₁, disjoint_left.mp hCdis hγ₁⟩
  obtain ⟨W, ρ, hρ, hWK, hcenter, hρproper, hρ₀, hρ₁Z, hnhds⟩ :=
    SurfaceProperArcStrip.exists_actual_strip_with_ends K hK hγ hAK hproper
      hC₀.isPolyhedron.isClosed hZclosed hCZ hdis hγ₀ hγ₁Z
  have hρ₁not (s : ℝ) (hs : s ∈ J) : ρ (1, s) ∉ C₀.space := (hρ₁Z s hs).2
  have he₁ := end_product hρ (show (1 : ℝ) ∈ I from by norm_num)
  have hEnd₁ : IsConnected (endArc ρ 1) :=
    ((isPLBall_Icc (show (-1 : ℝ) < 1 from by norm_num)).of_isPLHomeomorphOn he₁).isConnected
  have hEnd₁B : endArc ρ 1 ⊆ B.space := by
    rintro x ⟨s, hs, rfl⟩
    exact (hρproper (1, s) ⟨by norm_num, hs⟩).mpr (Or.inr rfl)
  have hγ₁end : γ 1 ∈ endArc ρ 1 := ⟨0, by norm_num, hcenter 1 (by norm_num)⟩
  have hEnd₁C : endArc ρ 1 ⊆ C₁.space := by
    rw [show C₁.space = connectedComponentIn B.space (γ 1) from
      connectedComponentComplex_space_eq_connectedComponentIn B c₁ hγ₁]
    exact hEnd₁.isPreconnected.subset_connectedComponentIn hγ₁end hEnd₁B
  have hρ₁ (s : ℝ) (hs : s ∈ J) : ρ (1, s) ∈ C₁.space := hEnd₁C ⟨s, hs, rfl⟩
  obtain ⟨R, hRfin, hR, hRc, hχR, hRsp, hRK, hcover, hseam, hOld, hRbd⟩ :=
    exists_actual_connected_cut_of_strip K hK hKc hC₀ hC₀B hρ hWK hρproper hρ₀ hρ₁not
  letI : Finite R.faces := hRfin.to_subtype
  have hcore : Disjoint A R.space := by
    apply disjoint_left.mpr
    intro x hxA hxR
    obtain ⟨O, hO, hxO, hOW⟩ := mem_nhdsWithin.mp (hnhds x hxA)
    rw [hRsp] at hxR
    obtain ⟨y, hyO, hyK, hyW⟩ := mem_closure_iff.mp hxR O hO hxO
    exact hyW (hOW ⟨hyO, hyK⟩)
  have hOldComponents (d : ConnectedComponents B.space) (hd₀ : d ≠ c₀) (hd₁ : d ≠ c₁) :
      (connectedComponentComplex B d).space ⊆ (boundaryComplex 2 R).space := by
    intro x hx
    have hxB : x ∈ B.space :=
      (iUnion_connectedComponentComplex_space B).subset (mem_iUnion.mpr ⟨d, hx⟩)
    have hxEnd : x ∉ endArc ρ 0 ∪ endArc ρ 1 := by
      rintro (⟨s, hs, he⟩ | ⟨s, hs, he⟩)
      · have hxC : x ∈ C₀.space := he ▸ hρ₀ s hs
        exact disjoint_left.mp (pairwise_disjoint_connectedComponentComplex_space B hd₀) hx hxC
      · have hxC : x ∈ C₁.space := he ▸ hρ₁ s hs
        exact disjoint_left.mp (pairwise_disjoint_connectedComponentComplex_space B hd₁) hx hxC
    have hxR : x ∈ R.space := (hOld.symm.subset (subset_closure ⟨hxB, hxEnd⟩)).1
    exact inter_boundaryComplex_space_subset_of_subset K R hK hR hRK ⟨hxR, hxB⟩
  exact ⟨{
    neighborhood := W
    parameter := ρ
    remainder := R
    finite_remainder := hRfin
    product := hρ
    neighborhood_subset := hWK
    center := hcenter
    proper := hρproper
    zero_end := hρ₀
    one_end := hρ₁
    neighborhood_at_core := hnhds
    manifold := hR
    connected := hRc
    orientable := fun hor => hor.of_space_subset K R hRK hK hR
    euler_increment := hχR
    remainder_space := hRsp
    remainder_subset := hRK
    cover := hcover
    seam := hseam
    old_boundary_trace := hOld
    boundary := hRbd
    core_disjoint := hcore
    other_boundary_components := hOldComponents
  }⟩

/-- Two actual boundary components alone supply the arc, rectangle and
connected Euler-increasing cut in the same finite surface. -/
theorem exists_actual_cut_between_components
    (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces]
    (hK : IsCombinatorialManifoldWithBoundary 2 K) (hKc : IsConnected K.space)
    (c₀ : ConnectedComponents (boundaryComplex 2 K).space)
    (hother : ∃ c₁ : ConnectedComponents (boundaryComplex 2 K).space, c₁ ≠ c₀) :
    ∃ (c₁ : ConnectedComponents (boundaryComplex 2 K).space) (A : Set E) (γ : ℝ → E),
      c₁ ≠ c₀ ∧ IsPLHomeomorphOn γ I A ∧ A ⊆ K.space ∧
      Nonempty (Data K A γ c₀ c₁) := by
  obtain ⟨c₁, A, γ, hc, hγ, hAK, hγ₀, hγ₁, hproper, _⟩ :=
    SurfaceBoundaryArcChoice.exists_actual_proper_arc K hK hKc c₀ hother
  exact ⟨c₁, A, γ, hc, hγ, hAK,
    exists_actual_cut K hK hKc hγ hAK hproper c₀ c₁ hc hγ₀ hγ₁⟩

end RauzyN4.SurfaceProperArcCut
