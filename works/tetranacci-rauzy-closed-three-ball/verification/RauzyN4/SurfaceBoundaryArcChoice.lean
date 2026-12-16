import RauzyN4.PinnedLoopCompatible

/-!
An actual proper PL arc joining two different components of the actual
boundary.  The arc is chosen in the original finite complex.  It is not
obtained by asserting that an arbitrary prescribed path class has a
simple representative.

The construction chooses a globally shortest edge walk from one boundary
component to the remaining components.  Minimality removes every
intermediate boundary vertex, and the subcomplex condition removes all
other boundary intersections.  The simple edge path is parametrized by
actual PL interval gluing.
-/

noncomputable section
open Set Topology Classical SimpleGraph
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear

namespace RauzyN4.SurfaceBoundaryArcChoice

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000

section Graph

variable {V : Type*}

theorem exists_shortest_between_sets
    (G : SimpleGraph V) (hG : G.Connected) (A B : Set V)
    (hA : A.Nonempty) (hB : B.Nonempty) (hAB : Disjoint A B) :
    ∃ (u v : V) (p : G.Walk u v),
      u ∈ A ∧ v ∈ B ∧ p.IsPath ∧ 0 < p.length ∧
      ∀ w ∈ p.support, w ∈ A ∪ B → w = u ∨ w = v := by
  obtain ⟨a, ha⟩ := hA
  obtain ⟨b, hb⟩ := hB
  obtain ⟨q, -⟩ := hG.exists_isPath a b
  let P : ℕ → Prop := fun n => ∃ (u v : V) (p : G.Walk u v),
    u ∈ A ∧ v ∈ B ∧ p.length = n
  have hex : ∃ n, P n := ⟨q.length, a, b, q, ha, hb, rfl⟩
  obtain ⟨u, v, p, hu, hv, hlen⟩ := Nat.find_spec hex
  have hmin {u' v' : V} (q' : G.Walk u' v') (hu' : u' ∈ A) (hv' : v' ∈ B) :
      p.length ≤ q'.length := by
    rw [hlen]
    exact Nat.find_min' hex ⟨u', v', q', hu', hv', rfl⟩
  have huv : u ≠ v := by
    intro h
    exact disjoint_left.mp hAB hu (h.symm ▸ hv)
  have hpos : 0 < p.length := by
    cases p with
    | nil => exact (huv rfl).elim
    | cons h q => simp only [Walk.length_cons]; omega
  have hp : p.IsPath := by
    apply Walk.isPath_iff_isSubwalk_imp_nil.mpr
    intro w c hc
    by_contra hcnil
    obtain ⟨p₁, p₂, heq⟩ := hc
    have hcpos : 0 < c.length := Walk.not_nil_iff_lt_length.mp hcnil
    have hshort := hmin (p₁.append p₂) hu hv
    rw [heq] at hshort
    simp only [Walk.length_append] at hshort
    omega
  refine ⟨u, v, p, hu, hv, hp, hpos, ?_⟩
  intro w hw hwAB
  by_cases hwu : w = u
  · exact Or.inl hwu
  by_cases hwv : w = v
  · exact Or.inr hwv
  rcases hwAB with hwA | hwB
  · have hshort := hmin (p.dropUntil w hw) hwA hv
    have hlt := Walk.length_dropUntil_lt_length hw hwu
    omega
  · have hshort := hmin (p.takeUntil w hw) hu hwB
    have hlt := Walk.length_takeUntil_lt_length hw hwv
    omega

end Graph

section Geometry

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]

private theorem lineMap_interval (a b : E) (hab : a ≠ b) :
    IsPLHomeomorphOn (AffineMap.lineMap (k := ℝ) a b)
      (Icc (0 : ℝ) 1) (segment ℝ a b) := by
  have hbij : BijOn (AffineMap.lineMap (k := ℝ) a b)
      (Icc (0 : ℝ) 1) (segment ℝ a b) := by
    rw [segment_eq_image_lineMap]
    exact (AffineMap.lineMap_injective ℝ hab).injOn.bijOn_image
  exact isPLHomeomorphOn_of_isPiecewiseAffineOn_of_bijOn isHPolytope_Icc.isPolyhedron
    ((isPiecewiseAffineOn_of_affine (AffineMap.lineMap a b) isOpen_univ).mono_of_isPolyhedron
      isHPolytope_Icc.isPolyhedron (subset_univ _)) hbij

/-- An actual simple geometric edge path has an actual PL interval
parameter with its two vertices fixed pointwise. -/
theorem exists_pl_parameter_of_isPath
    {K : Geometry.SimplicialComplex ℝ E} :
    ∀ {u v : K.vertices} (p : (SimplicialComplex.edgeGraph K).Walk u v),
      p.IsPath → 0 < p.length →
      ∃ γ : ℝ → E, IsPLHomeomorphOn γ (Icc (0 : ℝ) 1) (arcCarrier p) ∧
        γ 0 = (u : E) ∧ γ 1 = (v : E) := by
  intro u v p
  induction p with
  | nil =>
      intro _ hpos
      have hbad : (0 : ℕ) < 0 := by simpa only [Walk.length_nil] using hpos
      exact (Nat.lt_irrefl 0 hbad).elim
  | @cons a b c hab q ih =>
      intro hp _
      obtain ⟨hq, hnot⟩ := (Walk.cons_isPath_iff _ _).mp hp
      let α := AffineMap.lineMap (k := ℝ) (a : E) (b : E)
      have hα : IsPLHomeomorphOn α (Icc (0 : ℝ) 1) (segment ℝ (a : E) (b : E)) :=
        lineMap_interval _ _ (fun h => hab.ne (Subtype.ext h))
      have hα0 : α 0 = (a : E) := AffineMap.lineMap_apply_zero _ _
      have hα1 : α 1 = (b : E) := AffineMap.lineMap_apply_one _ _
      cases q with
      | nil =>
          refine ⟨α, ?_, hα0, hα1⟩
          rw [arcCarrier_cons, arcCarrier_nil,
            union_eq_left.mpr (singleton_subset_iff.mpr (right_mem_segment ℝ _ _))]
          exact hα
      | @cons b d c hbd r =>
          obtain ⟨β, hβ, hβ0, hβ1⟩ := ih hq (by simp only [Walk.length_cons]; omega)
          have hnotb : b ∉ (Walk.cons hbd r).support.tail := by
            rw [Walk.support_cons, List.tail_cons]
            exact ((Walk.cons_isPath_iff _ _).mp hq).2
          have hsub := segment_inter_arcCarrier_subset_singleton hab
            (Walk.cons hbd r) hnot hnotb
          have hinter : segment ℝ (a : E) (b : E) ∩ arcCarrier (Walk.cons hbd r) =
              {(b : E)} := by
            apply Subset.antisymm hsub
            apply singleton_subset_iff.mpr
            exact ⟨right_mem_segment ℝ _ _,
              mem_arcCarrier_of_mem_support _ (Walk.cons hbd r).start_mem_support⟩
          obtain ⟨γ, hγ, hγ0, -, hγ1⟩ := exists_isPLHomeomorphOn_Icc_concat
            hα hβ (hβ0.trans hα1.symm) (by rw [hα1]; exact hinter)
          refine ⟨γ, ?_, hγ0.trans hα0, hγ1.trans hβ1⟩
          rw [arcCarrier_cons]
          exact hγ

private theorem segment_inter_subcomplex_subset_endpoints
    {K B : Geometry.SimplicialComplex ℝ E} (hBK : B.faces ⊆ K.faces)
    {a b : K.vertices} (hab : (SimplicialComplex.edgeGraph K).Adj a b)
    (hnot : ({(a : E), (b : E)} : Finset E) ∉ B.faces) :
    segment ℝ (a : E) (b : E) ∩ B.space ⊆ {(a : E), (b : E)} := by
  rintro x ⟨hxe, hxB⟩
  obtain ⟨s, hs, hxs⟩ := B.mem_space_iff.mp hxB
  have hxpair : x ∈ convexHull ℝ (({(a : E), (b : E)} : Finset E) : Set E) := by
    rw [← segment_eq_convexHull_pair]
    exact hxe
  have hmeet := show x ∈ convexHull ℝ (({(a : E), (b : E)} : Finset E) : Set E) ∩
      convexHull ℝ (s : Set E) from ⟨hxpair, hxs⟩
  by_cases ha : (a : E) ∈ s
  · have hb : (b : E) ∉ s := by
      intro hb
      apply hnot
      apply B.down_closed hs
      · intro z hz
        rcases Finset.mem_insert.mp hz with hz | hz
        · rw [hz]
          exact ha
        · rw [Finset.mem_singleton.mp hz]
          exact hb
      · exact Finset.insert_nonempty _ _
    have hxa : x ∈ ({(a : E)} : Set E) :=
      faceHull_inter_subset (pair_mem_faces hab) (hBK hs) (convex_singleton _) (by
        intro z hz hzs
        rcases Finset.mem_insert.mp hz with hz | hz
        · exact mem_singleton_iff.mpr hz
        · exact (hb ((Finset.mem_singleton.mp hz) ▸ hzs)).elim) hmeet
    exact Or.inl (mem_singleton_iff.mp hxa)
  · by_cases hb : (b : E) ∈ s
    · have hxb : x ∈ ({(b : E)} : Set E) :=
        faceHull_inter_subset (pair_mem_faces hab) (hBK hs) (convex_singleton _) (by
          intro z hz hzs
          rcases Finset.mem_insert.mp hz with hz | hz
          · exact (ha (hz ▸ hzs)).elim
          · exact mem_singleton_iff.mpr (Finset.mem_singleton.mp hz)) hmeet
      exact Or.inr hxb
    · have hxempty : x ∈ (∅ : Set E) :=
        faceHull_inter_subset (pair_mem_faces hab) (hBK hs) convex_empty (by
          intro z hz hzs
          rcases Finset.mem_insert.mp hz with hz | hz
          · exact (ha (hz ▸ hzs)).elim
          · exact (hb ((Finset.mem_singleton.mp hz) ▸ hzs)).elim) hmeet
      exact hxempty.elim

private theorem exists_vertex_in_component
    {K B : Geometry.SimplicialComplex ℝ E} (hBK : B.faces ⊆ K.faces)
    (c : ConnectedComponents B.space) :
    ∃ v : K.vertices, (v : E) ∈ (connectedComponentComplex B c).space := by
  obtain ⟨x, hx⟩ := (isConnected_connectedComponentComplex_space B c).nonempty
  obtain ⟨s, hs, -⟩ := (connectedComponentComplex B c).mem_space_iff.mp hx
  obtain ⟨v, hv⟩ := (connectedComponentComplex B c).nonempty_of_mem_faces hs
  have hvC : v ∈ (connectedComponentComplex B c).vertices :=
    (connectedComponentComplex B c).down_closed hs
      (Finset.singleton_subset_iff.mpr hv) (Finset.singleton_nonempty _)
  exact ⟨⟨v, hBK hvC.1⟩, (connectedComponentComplex B c).vertices_subset_space hvC⟩

/-- A disconnected actual subcomplex supplies an actual PL arc whose
interior misses that entire subcomplex.  One endpoint remains in the
specified component; the other component is chosen internally. -/
theorem exists_between_actual_components
    (K B : Geometry.SimplicialComplex ℝ E) [Finite K.faces] [Finite B.faces]
    (hconn : IsConnected K.space) (hBK : B.faces ⊆ K.faces)
    (c₀ : ConnectedComponents B.space) (hother : ∃ c₁ : ConnectedComponents B.space, c₁ ≠ c₀) :
    ∃ (c₁ : ConnectedComponents B.space) (A : Set E) (γ : ℝ → E),
      c₁ ≠ c₀ ∧ IsPLHomeomorphOn γ (Icc (0 : ℝ) 1) A ∧ A ⊆ K.space ∧
      γ 0 ∈ (connectedComponentComplex B c₀).space ∧
      γ 1 ∈ (connectedComponentComplex B c₁).space ∧
      A ∩ B.space = {γ 0, γ 1} := by
  let C := connectedComponentComplex B c₀
  have hCB : C.space ⊆ B.space := space_mono_of_faces_subset (fun _ hs => hs.1)
  let VA : Set K.vertices := {v | (v : E) ∈ C.space}
  let VB : Set K.vertices := {v | (v : E) ∈ B.space ∧ (v : E) ∉ C.space}
  have hVA : VA.Nonempty := exists_vertex_in_component hBK c₀
  have hVB : VB.Nonempty := by
    obtain ⟨c₁, hc₁⟩ := hother
    obtain ⟨v, hv⟩ := exists_vertex_in_component hBK c₁
    have hfaces : (connectedComponentComplex B c₁).faces ⊆ B.faces :=
      fun _ hs => hs.1
    have hB : (v : E) ∈ B.space := space_mono_of_faces_subset hfaces hv
    exact ⟨v, hB, fun hvC =>
      disjoint_left.mp (pairwise_disjoint_connectedComponentComplex_space B hc₁) hv hvC⟩
  have hdis : Disjoint VA VB := disjoint_left.mpr fun _ ha hb => hb.2 ha
  obtain ⟨u, v, p, hu, hv, hp, hpos, hsupport⟩ := exists_shortest_between_sets
    (SimplicialComplex.edgeGraph K) (edgeGraph_connected_of_isConnected_space K hconn)
    VA VB hVA hVB hdis
  have huC : (u : E) ∈ C.space := hu
  have hvB : (v : E) ∈ B.space := hv.1
  have hvC : (v : E) ∉ C.space := hv.2
  have hsupportB (w : K.vertices) (hw : w ∈ p.support) (hwB : (w : E) ∈ B.space) :
      w = u ∨ w = v := by
    apply hsupport w hw
    by_cases hwC : (w : E) ∈ C.space
    · exact Or.inl hwC
    · exact Or.inr ⟨hwB, hwC⟩
  have hwhole (s : Finset E) (hs : s ∈ B.faces) (y : E)
      (hy : y ∈ convexHull ℝ (s : Set E)) (hyC : y ∈ C.space) :
      convexHull ℝ (s : Set E) ⊆ C.space := by
    rw [show C.space = connectedComponentIn B.space y from
      connectedComponentComplex_space_eq_connectedComponentIn B c₀ hyC]
    exact (convex_convexHull ℝ (s : Set E)).isPreconnected.subset_connectedComponentIn
      hy (B.convexHull_subset_space hs)
  have hnoedge (a b : K.vertices) (he : s(a, b) ∈ p.edges) :
      ({(a : E), (b : E)} : Finset E) ∉ B.faces := by
    intro heB
    have haB : (a : E) ∈ B.space := B.convexHull_subset_space heB
      (subset_convexHull ℝ _ (Finset.mem_insert_self _ _))
    have hbB : (b : E) ∈ B.space := B.convexHull_subset_space heB
      (subset_convexHull ℝ _ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))
    have ha := hsupportB a (p.fst_mem_support_of_mem_edges he) haB
    have hb := hsupportB b (p.snd_mem_support_of_mem_edges he) hbB
    have hab := p.adj_of_mem_edges he
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    · exact hab.ne rfl
    · exact hvC (hwhole _ heB _
        (subset_convexHull ℝ _ (Finset.mem_insert_self _ _)) huC
        (subset_convexHull ℝ _ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))))
    · exact hvC (hwhole _ heB _
        (subset_convexHull ℝ _ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))) huC
        (subset_convexHull ℝ _ (Finset.mem_insert_self _ _)))
    · exact hab.ne rfl
  have hproper : arcCarrier p ∩ B.space = {(u : E), (v : E)} := by
    apply Subset.antisymm
    · rintro x ⟨hx, hxB⟩
      obtain ⟨a, b, he, hxe⟩ := exists_edge_of_mem_arcCarrier p hpos x hx
      have heB := segment_inter_subcomplex_subset_endpoints hBK (p.adj_of_mem_edges he)
        (hnoedge a b he) ⟨hxe, hxB⟩
      rcases heB with hxa | hxb
      · have haB : (a : E) ∈ B.space := hxa ▸ hxB
        rcases hsupportB a (p.fst_mem_support_of_mem_edges he) haB with ha | ha
        · exact Or.inl (hxa.trans (congrArg Subtype.val ha))
        · exact Or.inr (hxa.trans (congrArg Subtype.val ha))
      · have hbB : (b : E) ∈ B.space := hxb ▸ hxB
        rcases hsupportB b (p.snd_mem_support_of_mem_edges he) hbB with hb | hb
        · exact Or.inl (hxb.trans (congrArg Subtype.val hb))
        · exact Or.inr (hxb.trans (congrArg Subtype.val hb))
    · rintro x (rfl | rfl)
      · exact ⟨mem_arcCarrier_of_mem_support p p.start_mem_support, hCB huC⟩
      · exact ⟨mem_arcCarrier_of_mem_support p p.end_mem_support, hvB⟩
  let c₁ := ConnectedComponents.mk (⟨(v : E), hvB⟩ : B.space)
  have hvC₁ : (v : E) ∈ (connectedComponentComplex B c₁).space := by
    rw [connectedComponentComplex_space]
    exact ⟨⟨(v : E), hvB⟩, rfl, rfl⟩
  have hc₁ : c₁ ≠ c₀ := by
    intro hc
    rw [hc] at hvC₁
    exact hvC hvC₁
  obtain ⟨γ, hγ, hγ0, hγ1⟩ := exists_pl_parameter_of_isPath p hp hpos
  refine ⟨c₁, arcCarrier p, γ, hc₁, hγ, pathCarrier_subset_space _, ?_, ?_, ?_⟩
  · rw [hγ0]
    exact huC
  · rw [hγ1]
    exact hvC₁
  · rw [hγ0, hγ1]
    exact hproper

/-- Actual horizontal surface boundary components, without a genus
assumption, produce a proper embedded PL arc in that same surface. -/
theorem exists_actual_proper_arc
    (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces]
    (hK : IsCombinatorialManifoldWithBoundary 2 K) (hconn : IsConnected K.space)
    (c₀ : ConnectedComponents (boundaryComplex 2 K).space)
    (hother : ∃ c₁ : ConnectedComponents (boundaryComplex 2 K).space, c₁ ≠ c₀) :
    ∃ (c₁ : ConnectedComponents (boundaryComplex 2 K).space) (A : Set E) (γ : ℝ → E),
      c₁ ≠ c₀ ∧ IsPLHomeomorphOn γ (Icc (0 : ℝ) 1) A ∧ A ⊆ K.space ∧
      γ 0 ∈ (connectedComponentComplex (boundaryComplex 2 K) c₀).space ∧
      γ 1 ∈ (connectedComponentComplex (boundaryComplex 2 K) c₁).space ∧
      A ∩ (boundaryComplex 2 K).space = {γ 0, γ 1} ∧
      (∀ t ∈ Icc (0 : ℝ) 1,
        γ t ∈ (boundaryComplex 2 K).space ↔ t = 0 ∨ t = 1) := by
  letI : Finite (boundaryComplex 2 K).faces := (boundaryComplex_faces_finite 2 K).to_subtype
  obtain ⟨c₁, A, γ, hc₁, hγ, hAK, hγ0, hγ1, hproper⟩ :=
    exists_between_actual_components K (boundaryComplex 2 K) hconn
      (boundaryComplex_faces_subset 2 K) c₀ hother
  refine ⟨c₁, A, γ, hc₁, hγ, hAK, hγ0, hγ1, hproper, ?_⟩
  intro t ht
  constructor
  · intro htb
    have hmem : γ t ∈ {γ 0, γ 1} := hproper.subset ⟨hγ.bijOn.mapsTo ht, htb⟩
    rcases hmem with h0 | h1
    · exact Or.inl (hγ.bijOn.injOn ht ⟨le_rfl, zero_le_one⟩ h0)
    · exact Or.inr (hγ.bijOn.injOn ht ⟨zero_le_one, le_rfl⟩ h1)
  · rintro (rfl | rfl)
    · exact (hproper.symm.subset (Or.inl rfl)).2
    · exact (hproper.symm.subset (Or.inr rfl)).2

end Geometry
end RauzyN4.SurfaceBoundaryArcChoice
