import RauzyN4.MarkedDiskRectangle

/-!
Rectangle coordinates on an actual disk, fixing a specified proper
PL arc pointwise as the central line.  The boundary circle map and
its extension across the actual crosscut are constructed internally.
-/

noncomputable section
open Set Topology Classical
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear

namespace RauzyN4.ProperArcRectangleCoordinates

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2600000

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [FiniteDimensional ℝ F]

private theorem circle_map_two_points
    {J : Set E} {J' : Set F} (hJ : IsPLSphere 1 J) (hJ' : IsPLSphere 1 J')
    {p q : E} {p' q' : F} (hp : p ∈ J) (hq : q ∈ J) (hpq : p ≠ q)
    (hp' : p' ∈ J') (hq' : q' ∈ J') (hpq' : p' ≠ q') :
    ∃ f : E → F, IsPLHomeomorphOn f J J' ∧ f p = p' ∧ f q = q' := by
  obtain ⟨A, B, α, β, hα, hβ, hα0, hα1, hβ0, hβ1, hcover, hmeet⟩ :=
    exists_arc_decomposition_of_isPLSphere_one hJ hp hq hpq
  obtain ⟨A', B', α', β', hα', hβ', hα'0, hα'1, hβ'0, hβ'1, hcover', hmeet'⟩ :=
    exists_arc_decomposition_of_isPLSphere_one hJ' hp' hq' hpq'
  have hAB : A ∩ B = {α 0, α 1} := by rw [hα0, hα1]; exact hmeet
  have hAB' : A' ∩ B' = {α' 0, α' 1} := by rw [hα'0, hα'1]; exact hmeet'
  obtain ⟨f, hf, hf0, -, hf1, -⟩ := exists_isPLHomeomorphOn_of_arc_pairs
    hα hβ hα' hβ' (hβ0.trans hα0.symm) (hβ1.trans hα1.symm)
    (hβ'0.trans hα'0.symm) (hβ'1.trans hα'1.symm) hAB hAB'
    (s := 1 / 2) (r := 1 / 2) (s' := 1 / 2) (r' := 1 / 2)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [hcover, hcover'] at hf
  rw [hα0, hα'0] at hf0
  rw [hα1, hα'1] at hf1
  exact ⟨f, hf, hf0, hf1⟩

abbrev rectangle : Set (ℝ × ℝ) := Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1

abbrev rim : Set (ℝ × ℝ) :=
  Icc (0 : ℝ) 1 ×ˢ ({-1, 1} : Set ℝ) ∪
    ({0, 1} : Set ℝ) ×ˢ Icc (-1 : ℝ) 1

theorem rim_eq_frontier : rim = frontier rectangle := by
  change _ = frontier (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1)
  rw [frontier_prod_eq, isClosed_Icc.closure_eq, isClosed_Icc.closure_eq,
    frontier_Icc (by norm_num : (-1 : ℝ) ≤ 1),
    frontier_Icc (by norm_num : (0 : ℝ) ≤ 1)]

theorem rim_subset_rectangle : rim ⊆ rectangle := by
  rintro ⟨x, t⟩ (⟨hx, ht | ht⟩ | ⟨hx | hx, ht⟩)
  · exact ⟨hx, (show t = -1 from ht).symm ▸ (by norm_num)⟩
  · exact ⟨hx, (show t = 1 from ht).symm ▸ (by norm_num)⟩
  · exact ⟨(show x = 0 from hx).symm ▸ (by norm_num), ht⟩
  · exact ⟨(show x = 1 from hx).symm ▸ (by norm_num), ht⟩

/-- The whole central arc keeps its specified parameter, including
both endpoint values. -/
theorem exists_rectangle_fixing_arc
    {D A : Set E} {r : (Fin 3 → ℝ) → E}
    (hr : IsPLHomeomorphOn r (stdSimplex ℝ (Fin 3)) D)
    {γ : ℝ → E} (hγ : IsPLHomeomorphOn γ (Icc (0 : ℝ) 1) A) (hAD : A ⊆ D)
    (hmeet : A ∩ (r '' stdSimplexBoundary 2) = {γ 0, γ 1}) :
    ∃ G : ℝ × ℝ → E, IsPLHomeomorphOn G rectangle D ∧
      (∀ t ∈ Icc (0 : ℝ) 1, G (t, 0) = γ t) ∧
      G '' rim = r '' stdSimplexBoundary 2 := by
  let C : Set (ℝ × ℝ) := Icc (0 : ℝ) 1 ×ˢ ({0} : Set ℝ)
  let η : ℝ → ℝ × ℝ := fun t => (t, 0)
  have hP : IsPLBall 2 rectangle :=
    isPLBall_two_prod (isPLBall_Icc zero_lt_one) (isPLBall_Icc (by norm_num))
  obtain ⟨u, hu⟩ := hP
  have huB : u '' stdSimplexBoundary 2 = rim :=
    (MarkedDiskRectangle.image_boundary_eq_frontier hu).trans rim_eq_frontier.symm
  have hB : IsPLSphere 1 rim := huB ▸ hu.isPLSphere_image_stdSimplexBoundary
  have hB' : IsPLSphere 1 (r '' stdSimplexBoundary 2) := hr.isPLSphere_image_stdSimplexBoundary
  have hη : IsPLHomeomorphOn η (Icc (0 : ℝ) 1) C :=
    isHPolytope_Icc.isPolyhedron.isPLHomeomorphOn_prod_const (0 : ℝ)
  have hCP : C ⊆ rectangle := fun _ hx => ⟨hx.1, (show _ = (0 : ℝ) from hx.2).symm ▸
    (by norm_num)⟩
  have hCmeet : C ∩ rim = {((0 : ℝ), (0 : ℝ)), ((1 : ℝ), (0 : ℝ))} := by
    ext x
    constructor
    · rintro ⟨hx, hh | hv⟩
      · have hx0 : x.2 = 0 := hx.2
        rcases hh.2 with hm | hp
        · have hxm : x.2 = -1 := hm
          linarith
        · have hxp : x.2 = 1 := hp
          linarith
      · rcases hv.1 with h0 | h1
        · exact Or.inl (Prod.ext h0 hx.2)
        · exact Or.inr (Prod.ext h1 hx.2)
    · rintro (rfl | rfl)
      · exact ⟨⟨by norm_num, rfl⟩, Or.inr ⟨Or.inl rfl, by norm_num⟩⟩
      · exact ⟨⟨by norm_num, rfl⟩, Or.inr ⟨Or.inr rfl, by norm_num⟩⟩
  have hp : ((0 : ℝ), (0 : ℝ)) ∈ rim := Or.inr ⟨Or.inl rfl, by norm_num⟩
  have hq : ((1 : ℝ), (0 : ℝ)) ∈ rim := Or.inr ⟨Or.inr rfl, by norm_num⟩
  have hpq : ((0 : ℝ), (0 : ℝ)) ≠ ((1 : ℝ), (0 : ℝ)) := by
    intro h
    have hh := congrArg Prod.fst h
    norm_num at hh
  have hγ0 : γ 0 ∈ r '' stdSimplexBoundary 2 :=
    (hmeet.symm.subset (Or.inl rfl)).2
  have hγ1 : γ 1 ∈ r '' stdSimplexBoundary 2 :=
    (hmeet.symm.subset (Or.inr rfl)).2
  have hγne : γ 0 ≠ γ 1 := by
    intro h
    have hh := hγ.bijOn.injOn (by norm_num) (by norm_num) h
    norm_num at hh
  obtain ⟨k, hk, hk0, hk1⟩ := circle_map_two_points hB hB' hp hq hpq hγ0 hγ1 hγne
  let q : ℝ × ℝ → E := γ ∘ Prod.fst
  have hqmap : IsPLHomeomorphOn q C A :=
    (isHPolytope_Icc.isPolyhedron.isPLHomeomorphOn_fst_prod_const (0 : ℝ)).trans hγ
  have hCrim : rim ∩ C = {((0 : ℝ), (0 : ℝ)), ((1 : ℝ), (0 : ℝ))} :=
    (inter_comm _ _).trans hCmeet
  have htarget : (r '' stdSimplexBoundary 2) ∩ A = {γ 0, γ 1} :=
    (inter_comm _ _).trans hmeet
  obtain ⟨f, hf, hfk, hfq⟩ := exists_isPLHomeomorphOn_union hB.isPolyhedron
    (isHPolytope_Icc.isPolyhedron.prod (isHPolytope_singleton (0 : ℝ)).isPolyhedron)
    hk hqmap (by
      intro x hx
      change k x = q x
      rcases hCrim.subset hx with h | h
      · have he : x = (0, 0) := h
        rw [he, hk0]
        rfl
      · have he : x = (1, 0) := h
        rw [he, hk1]
        rfl) (by
      intro y hy
      rcases htarget.subset hy with h | h
      · exact ⟨(0, 0), hCrim.symm.subset (Or.inl rfl), hk0.trans h.symm⟩
      · exact ⟨(1, 0), hCrim.symm.subset (Or.inr rfl), hk1.trans h.symm⟩)
  have hfB : f '' rim = r '' stdSimplexBoundary 2 := hfk.image_eq.trans hk.image_eq
  have hfC : f '' C = A := hfq.image_eq.trans hqmap.image_eq
  obtain ⟨G, hG, hGf⟩ := exists_isPLHomeomorphOn_eqOn_disk_crosscut hu huB hr rfl
    hη hCP hCmeet hAD hf hfB hfC
  refine ⟨G, hG, ?_, ?_⟩
  · intro t ht
    have htC : (t, (0 : ℝ)) ∈ C := ⟨ht, rfl⟩
    exact (hGf (Or.inr htC)).trans (hfq htC)
  · exact (hGf.mono subset_union_left).image_eq.trans hfB

end RauzyN4.ProperArcRectangleCoordinates
