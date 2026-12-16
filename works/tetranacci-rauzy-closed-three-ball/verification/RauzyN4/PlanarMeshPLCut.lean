import RauzyN4.PlanarMeshInterface
import RauzyN4.BingActualBridgeAndInside
import DifferentialGeometry.Topology.PiecewiseLinear.BallStarring
import DifferentialGeometry.Topology.PiecewiseLinear.CirclePair
import DifferentialGeometry.Topology.PiecewiseLinear.PrismBoundary
import DifferentialGeometry.Topology.PiecewiseLinear.PLHomeomorphGluing

/-! Realize the marked-dart crossing as a proper PL arc of the literal
one-skeleton, and give a rectangle chart straightening that arc. -/

open Set
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear

namespace RauzyN4.PlanarMesh

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {V F J : Type*} {n : ℕ}

/-- The carrier information used from a regular tiling of one disk region.
Both occurrences of a shared edge represent the same closed polyhedron. -/
structure DrawnDisk (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    {V F J : Type*} {n : ℕ} (D : DiskDarts V F J n) where
  disk : Set E
  rim : Set E
  skeleton : Set E
  chart : (Fin 3 → ℝ) → E
  chart_pl : IsPLHomeomorphOn chart (stdSimplex ℝ (Fin 3)) disk
  chart_rim : chart '' stdSimplexBoundary 2 = rim
  place : V → E
  cell : F → Set E
  side : Fin n ⊕ J → Set E
  vertex_mem : ∀ v, place v ∈ skeleton
  skeleton_sub : skeleton ⊆ disk
  side_poly : ∀ d, IsPolyhedron (side d)
  side_conn : ∀ d, IsPreconnected (side d)
  tail_mem : ∀ d, place (D.tail d) ∈ side d
  head_mem : ∀ d, place (D.head d) ∈ side d
  side_sub : ∀ d, side d ⊆ skeleton
  side_cell : ∀ d, side d ⊆ cell (D.face d)
  same_side : ∀ j, D.mate j ≠ j → side (.inr j) = side (.inr (D.mate j))
  internal_rim : ∀ j, D.mate j ≠ j → ∀ z ∈ side (.inr j), z ∈ rim →
    z = place (D.tail (.inr j)) ∨ z = place (D.head (.inr j))

private def EdgePiece (place : V → E) (K S : Set E) (gates : Set V) (a b : V) : Prop :=
  ∃ P : Set E, IsPolyhedron P ∧ IsPreconnected P ∧ place a ∈ P ∧ place b ∈ P ∧
    P ⊆ K ∧ ∀ z ∈ P, z ∈ S → (z = place a ∧ a ∈ gates) ∨ (z = place b ∧ b ∈ gates)

private theorem edgePiece_symm {place : V → E} {K S : Set E} {gates : Set V} {a b : V}
    (h : EdgePiece place K S gates a b) : EdgePiece place K S gates b a := by
  obtain ⟨P, ht, hc, ha, hb, hK, hS⟩ := h
  exact ⟨P, ht, hc, hb, ha, hK, fun z hz hs => (hS z hz hs).symm⟩

private theorem walk_polyhedron {G : SimpleGraph V} (place : V → E) (K S : Set E)
    (gates : Set V) (hvert : ∀ v, place v ∈ K)
    (hpiece : ∀ {a b}, G.Adj a b → EdgePiece place K S gates a b)
    {a b : V} (p : G.Walk a b) (hend : b ∈ gates) :
    ∃ P : Set E, IsPolyhedron P ∧ IsPreconnected P ∧ place a ∈ P ∧ place b ∈ P ∧
      P ⊆ K ∧ ∀ z ∈ P, z ∈ S → ∃ v ∈ p.support, z = place v ∧ v ∈ gates := by
  revert hend
  induction p with
  | @nil v =>
      intro hend
      refine ⟨{place v}, (isHPolytope_singleton _).isPolyhedron, isPreconnected_singleton,
        mem_singleton _, mem_singleton _, singleton_subset_iff.mpr (hvert v), ?_⟩
      intro z hz _
      exact ⟨v, by simp, mem_singleton_iff.mp hz, hend⟩
  | @cons a c b h p ih =>
      intro hend
      obtain ⟨P, hP, hcP, hc, hb, hPK, hPS⟩ := ih hend
      obtain ⟨Q, hQ, hcQ, ha, hc', hQK, hQS⟩ := hpiece h
      refine ⟨Q ∪ P, hQ.union hP, IsPreconnected.union (place c) hc' hc hcQ hcP,
        Or.inl ha, Or.inr hb, union_subset hQK hPK, ?_⟩
      intro z hz hs
      rcases hz with hz | hz
      · rcases hQS z hz hs with ⟨e, hg⟩ | ⟨e, hg⟩
        · exact ⟨a, (p.cons h).start_mem_support, e, hg⟩
        · exact ⟨c, p.support_subset_support_cons h p.start_mem_support, e, hg⟩
      · obtain ⟨v, hv, e, hg⟩ := hPS z hz hs
        exact ⟨v, p.support_subset_support_cons h hv, e, hg⟩

/-- Supply the parametrized rectangle using the disk-crosscut extension
and interval and circle maps present in the fixed original environment. -/
private theorem rectangle_chart {D S P : Set E} {q : (Fin 3 → ℝ) → E}
    (hq : IsPLHomeomorphOn q (stdSimplex ℝ (Fin 3)) D) (hqS : q '' stdSimplexBoundary 2 = S)
    {γ : ℝ → E} (hγ : IsPLHomeomorphOn γ (Icc 0 1) P)
    (hPD : P ⊆ D) (hmeet : P ∩ S = {γ 0, γ 1}) :
    ∃ g : ℝ × ℝ → E, IsPLHomeomorphOn g (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) D ∧
      ∀ t ∈ Icc (0 : ℝ) 1, g (t, 0) = γ t := by
  classical
  let Q := Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1
  let M := Icc (0 : ℝ) 1 ×ˢ ({0} : Set ℝ)
  let line : ℝ → ℝ × ℝ := fun x => (x, 0)
  have hI : IsPLBall 1 (Icc (0 : ℝ) 1) := isPLBall_Icc zero_lt_one
  have hQ : IsPLBall 2 Q := isPLBall_two_prod hI (isPLBall_Icc (by norm_num))
  obtain ⟨r, hr⟩ := hQ
  have hrF : r '' stdSimplexBoundary 2 = frontier Q := by
    have ball : IsPLBall 2 Q := ⟨r, hr⟩
    obtain ⟨K, hfin, hspace⟩ := ball.isPolyhedron.exists_simplicialComplex
    let _ : Finite K.faces := hfin.to_subtype
    have hK : IsPLBall 2 K.space := hspace.symm ▸ ball
    rw [hr.image_stdSimplexBoundary_eq_boundaryComplex K hspace,
      ← frontier_space_eq_boundaryComplex_space_of_finrank
        (by simp [Module.finrank_prod]) K hK.isCombinatorialManifoldWithBoundary, hspace]
  have border : frontier Q =
      (Icc (0 : ℝ) 1 ×ˢ ({-1, 1} : Set ℝ)) ∪ (({0, 1} : Set ℝ) ×ˢ Icc (-1 : ℝ) 1) := by
    dsimp only [Q]
    rw [frontier_prod_eq, isClosed_Icc.closure_eq, isClosed_Icc.closure_eq,
      frontier_Icc (by norm_num : (-1 : ℝ) ≤ 1), frontier_Icc zero_le_one]
  have l₀ : line 0 ∈ frontier Q := by
    rw [border]
    exact Or.inr ⟨Or.inl rfl, by norm_num [line]⟩
  have l₁ : line 1 ∈ frontier Q := by
    rw [border]
    exact Or.inr ⟨Or.inr rfl, by norm_num [line]⟩
  have meet : M ∩ frontier Q = {line 0, line 1} := by
    apply Set.Subset.antisymm
    · rintro ⟨x, y⟩ ⟨hm, hf⟩
      have hy : y = 0 := hm.2
      subst y
      rw [border] at hf
      rcases hf with h | h
      · rcases (show (0 : ℝ) = -1 ∨ (0 : ℝ) = 1 from h.2) with e | e <;> norm_num at e
      · rcases (show x = 0 ∨ x = 1 from h.1) with e | e
        · exact Or.inl (Prod.ext e rfl)
        · exact Or.inr (Prod.ext e rfl)
    · rintro z (rfl | rfl)
      · exact ⟨⟨by norm_num [line], rfl⟩, l₀⟩
      · exact ⟨⟨by norm_num [line], rfl⟩, l₁⟩
  have linePL : IsPLHomeomorphOn line (Icc 0 1) M := hI.isPolyhedron.isPLHomeomorphOn_prod_const 0
  have lineSub : M ⊆ Q := fun z hz => ⟨hz.1, (show z.2 = 0 from hz.2).symm ▸
    (show (0 : ℝ) ∈ Icc (-1 : ℝ) 1 by norm_num)⟩
  have hSF : IsPLSphere 1 (frontier Q) := hrF ▸ hr.isPLSphere_image_stdSimplexBoundary
  have hSS : IsPLSphere 1 S := hqS ▸ hq.isPLSphere_image_stdSimplexBoundary
  have neLine : line 0 ≠ line 1 := fun e => zero_ne_one (congrArg Prod.fst e)
  have neArc : γ 0 ≠ γ 1 := fun e => zero_ne_one (hγ.bijOn.injOn (by norm_num) (by norm_num) e)
  have a₀ : γ 0 ∈ S := (hmeet.symm.subset (by simp : γ 0 ∈ ({γ 0, γ 1} : Set E))).2
  have a₁ : γ 1 ∈ S := (hmeet.symm.subset (by simp : γ 1 ∈ ({γ 0, γ 1} : Set E))).2
  obtain ⟨f, hf, f₀, f₁⟩ := exists_isPLHomeomorphOn_pair_of_isPLSphere_one
    hSF hSS l₀ l₁ neLine a₀ a₁ neArc
  have hparam : IsPLHomeomorphOn (γ ∘ Prod.fst) M P :=
    (hI.isPolyhedron.isPLHomeomorphOn_fst_prod_const 0).trans hγ
  have heq : EqOn f (γ ∘ Prod.fst) (frontier Q ∩ M) := by
    rw [inter_comm, meet]
    rintro z (rfl | rfl)
    · exact f₀
    · exact f₁
  have hsurj : SurjOn f (frontier Q ∩ M) (S ∩ P) := by
    rw [inter_comm (frontier Q) M, meet, inter_comm S P, hmeet]
    rintro z (rfl | rfl)
    · exact ⟨line 0, by simp, f₀⟩
    · exact ⟨line 1, by simp, f₁⟩
  obtain ⟨u, hu, huF, huM⟩ := exists_isPLHomeomorphOn_union
    hSF.isPolyhedron (hI.of_isPLHomeomorphOn linePL).isPolyhedron hf hparam heq hsurj
  obtain ⟨g, hg, hgu⟩ := exists_isPLHomeomorphOn_eqOn_disk_crosscut
    hr hrF hq hqS linePL lineSub meet hPD hu
    (huF.image_eq.trans hf.image_eq) (huM.image_eq.trans hparam.image_eq)
  refine ⟨g, hg, ?_⟩
  intro t ht
  have hm : (t, (0 : ℝ)) ∈ M := ⟨ht, rfl⟩
  exact (hgu (Or.inr hm)).trans (huM hm)

/-- From old support, ordinary fine edge incidences and a partition of the
rim, construct a PL crosscut in the fine skeleton and a PL chart taking
the whole middle interval onto it with the specified parameter. -/
theorem exists_rectangle_from_tile_support [Fintype J] {D : DiskDarts V F J n}
    (Y : DrawnDisk E D) (vertices : E → Set E) (A B L R : Set E)
    (hstar : ∀ f, ∃ v, ∀ x ∈ Y.cell f, v ∈ vertices x)
    (hA : ∀ x ∈ A, vertices x ⊆ A) (hB : ∀ x ∈ B, vertices x ⊆ B)
    (hAB : Disjoint A B) (hLR : Disjoint L R)
    (hL : L ⊆ Y.rim) (hR : R ⊆ Y.rim) (hrim : Y.rim ⊆ (A ∪ B) ∪ (L ∪ R))
    (hstart : Y.place (D.rim 0) ∈ L) (hend : Y.place (D.rim (Fin.last n)) ∈ R)
    (hbottom : ∀ i : Fin n, Y.place (D.tail (.inl i)) ∈ A)
    (hboundary : ∀ j, D.mate j = j →
      Y.place (D.tail (.inr j)) ∈ B ∨
      (Y.place (D.tail (.inr j)) ∈ L ∧ Y.place (D.head (.inr j)) ∈ L) ∨
      (Y.place (D.tail (.inr j)) ∈ R ∧ Y.place (D.head (.inr j)) ∈ R)) :
    ∃ a, Y.place a ∈ L ∧ ∃ b, Y.place b ∈ R ∧
      ∃ (γ : ℝ → E) (g : ℝ × ℝ → E),
        IsPLHomeomorphOn γ (Icc 0 1) (γ '' Icc 0 1) ∧
        γ 0 = Y.place a ∧ γ 1 = Y.place b ∧ γ '' Icc 0 1 ⊆ Y.skeleton ∧
        (γ '' Icc 0 1) ∩ Y.rim = {γ 0, γ 1} ∧
        IsPLHomeomorphOn g (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) Y.disk ∧
        ∀ t ∈ Icc (0 : ℝ) 1, g (t, 0) = γ t := by
  classical
  let VL : Set V := Y.place ⁻¹' L
  let VR : Set V := Y.place ⁻¹' R
  let mark := bottomMark Y.cell A
  have dart_piece (j : J) (hj : D.mate j ≠ j)
      (hm : mark (D.face (.inr j)) ≠ mark (D.face (.inr (D.mate j)))) :
      EdgePiece Y.place Y.skeleton Y.rim (VL ∪ VR) (D.tail (.inr j)) (D.head (.inr j)) := by
    refine ⟨Y.side (.inr j), Y.side_poly _, Y.side_conn _, Y.tail_mem _, Y.head_mem _,
      Y.side_sub _, ?_⟩
    intro z hz hzr
    have h₁ := Y.side_cell (.inr j) hz
    have h₂ := Y.side_cell (.inr (D.mate j)) ((Y.same_side j hj) ▸ hz)
    have hnA : z ∉ A := by
      intro hza
      have p : (Y.cell (D.face (.inr j)) ∩ A).Nonempty := ⟨z, h₁, hza⟩
      have q : (Y.cell (D.face (.inr (D.mate j))) ∩ A).Nonempty := ⟨z, h₂, hza⟩
      exact hm (by simp [mark, bottomMark, p, q])
    have hnB : z ∉ B := by
      intro hzb
      have miss (f : F) (hf : z ∈ Y.cell f) : ¬ (Y.cell f ∩ A).Nonempty := by
        intro hhit
        exact Set.disjoint_left.mp
          (misses_of_common_support vertices (hstar f) hA hB hAB hhit) hf hzb
      exact hm (by simp [mark, bottomMark, miss _ h₁, miss _ h₂])
    have gate : z ∈ L ∪ R := by
      rcases hrim hzr with (h | h) | h
      · exact (hnA h).elim
      · exact (hnB h).elim
      · exact h
    rcases Y.internal_rim j hj z hz hzr with e | e
    · exact Or.inl ⟨e, (show Y.place (D.tail (.inr j)) ∈ L ∪ R from e ▸ gate)⟩
    · exact Or.inr ⟨e, (show Y.place (D.head (.inr j)) ∈ L ∪ R from e ▸ gate)⟩
  have edges {a b : V} (h : (D.interface mark).Adj a b) :
      EdgePiece Y.place Y.skeleton Y.rim (VL ∪ VR) a b := by
    rcases h.2 with ⟨j, hj, hm, e₀, e₁⟩ | ⟨j, hj, hm, e₀, e₁⟩
    · simpa only [e₀, e₁] using dart_piece j hj hm
    · simpa only [e₀, e₁] using edgePiece_symm (dart_piece j hj hm)
  obtain ⟨a, ha, b, hb, p, _, onlyL, onlyR⟩ :=
    exists_crossing_of_common_support D Y.place Y.cell vertices A B VL VR hstar hA hB
      hAB (fun d => Y.side_cell d (Y.tail_mem d)) hstart hend hbottom hboundary
  have haL : Y.place a ∈ L := ha
  have hbR : Y.place b ∈ R := hb
  have hne : Y.place a ≠ Y.place b := fun e => Set.disjoint_left.mp hLR haL (e.symm ▸ hbR)
  obtain ⟨P, hP, hc, hpa, hpb, hPK, hPS⟩ :=
    walk_polyhedron Y.place Y.skeleton Y.rim (VL ∪ VR) Y.vertex_mem
      (G := D.interface mark) (fun h => edges h) p (Or.inr hb)
  obtain ⟨γ, hγ, h₀, h₁, hsub⟩ :=
    hP.exists_isPLHomeomorphOn_Icc_subset_of_isPreconnected hc hpa hpb hne
  have hmeet : (γ '' Icc 0 1) ∩ Y.rim = {γ 0, γ 1} := by
    apply Set.Subset.antisymm
    · rintro z ⟨hz, hzr⟩
      obtain ⟨v, hv, e, hg⟩ := hPS z (hsub hz) hzr
      rcases hg with hl | hr
      · exact Or.inl (e.trans ((congrArg Y.place (onlyL v hv hl)).trans h₀.symm))
      · exact Or.inr (e.trans ((congrArg Y.place (onlyR v hv hr)).trans h₁.symm))
    · rintro z (rfl | rfl)
      · exact ⟨⟨0, by norm_num, rfl⟩, h₀.symm ▸ hL haL⟩
      · exact ⟨⟨1, by norm_num, rfl⟩, h₁.symm ▸ hR hbR⟩
  have hK := hsub.trans hPK
  obtain ⟨g, hg, hmid⟩ := rectangle_chart Y.chart_pl Y.chart_rim hγ (hK.trans Y.skeleton_sub) hmeet
  exact ⟨a, haL, b, hbR, γ, g, hγ, h₀, h₁, hK, hmeet, hg, hmid⟩

end RauzyN4.PlanarMesh
