import RauzyN4.PolyhedralRetainedGenerator
import DifferentialGeometry.Topology.PiecewiseLinear.GeneratedSubcomplex
import DifferentialGeometry.Topology.PiecewiseLinear.SimplicialFaceSeparation

/-! A finite family of actual PL paths, together with the actual retained
pieces, admits a common triangulation in which every face outside the pieces
has dimension at most one.  Removing the faces wholly contained in a piece
produces a finite graph.  Its open edges avoid every piece and it meets each
piece only in vertices.  The carrier is not moved or replaced by a formal
free product.  No assertion about its fundamental group is made here. -/
noncomputable section
open Set Topology Classical
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear
namespace RauzyN4.FinitePLNetwork
set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [FiniteDimensional ℝ F]

/-- Every finite polyhedral family has one actual triangulation respecting
all members.  Every face of that triangulation lies in a family member. -/
theorem triangulate_family {I : Type*} [Finite I] (P : I → Set E)
    (hP : ∀ i, IsPolyhedron (P i)) :
    ∃ K : Geometry.SimplicialComplex ℝ E, K.faces.Finite ∧
      K.space = ⋃ i, P i ∧
      (∀ i, (restrict K (P i)).space = P i) ∧
      (∀ s ∈ K.faces, ∃ i, convexHull ℝ (s : Set E) ⊆ P i) := by
  classical
  obtain ⟨L, hLf, hL⟩ := (IsPolyhedron.iUnion hP).exists_simplicialComplex
  letI : Finite L.faces := hLf.to_subtype
  have hPL : ∀ i, P i ⊆ L.space := fun i => by
    rw [hL]
    exact subset_iUnion P i
  obtain ⟨K, hKL, hKf, hKPi⟩ := exists_isSubdivision_subcomplexes L P hP hPL
  have hK : K.space = ⋃ i, P i := hKL.space_eq.trans hL
  have hPi : ∀ i, (restrict K (P i)).space = P i := fun i =>
    restrict_space_of_eq_biUnion K (P i) (hKPi i)
  refine ⟨K, hKf, hK, hPi, ?_⟩
  intro s hs
  have hc : s.centroid ℝ id ∈ openSimplex s :=
    centroid_mem_openSimplex (K.nonempty_of_mem_faces hs)
  have hcK : s.centroid ℝ id ∈ K.space :=
    K.convexHull_subset_space hs (openSimplex_subset_convexHull s hc)
  obtain ⟨i, hci⟩ := mem_iUnion.mp (hK.subset hcK)
  obtain ⟨t, ht, hct⟩ := (restrict K (P i)).mem_space_iff.mp ((hPi i).symm.subset hci)
  have hst : s ⊆ t :=
    face_subset_of_mem_openSimplex_of_mem_convexHull K hs ht.1 hc hct
  exact ⟨i, (convexHull_mono (Finset.coe_subset.mpr hst)).trans ht.2⟩

theorem card_bound_of_subdivision {K L : Geometry.SimplicialComplex ℝ E}
    (hLK : IsSubdivision L K) {n : ℕ}
    (hcard : ∀ s ∈ K.faces, s.card ≤ n) :
    ∀ s ∈ L.faces, s.card ≤ n := by
  intro s hs
  obtain ⟨t, ht, hst⟩ := hLK.exists_face_subset hs
  exact ((L.indep hs).card_le_card_of_subset_affineSpan
    ((subset_convexHull ℝ _).trans (hst.trans (convexHull_subset_affineSpan _)))).trans
    (hcard t ht)

/-- PL images of finite complexes have triangulations of no larger dimension,
without any injectivity hypothesis on the map. -/
theorem triangulate_image (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces]
    {f : E → F} (hf : IsPiecewiseAffineOn f K.space) {n : ℕ}
    (hcard : ∀ s ∈ K.faces, s.card ≤ n) :
    ∃ L : Geometry.SimplicialComplex ℝ F, L.faces.Finite ∧
      L.space = f '' K.space ∧ ∀ s ∈ L.faces, s.card ≤ n := by
  classical
  obtain ⟨R, hRK, hRf, hAff⟩ := hf.exists_isSubdivision_affineOn_faces K
  letI : Finite R.faces := hRf.to_subtype
  choose A hA using hAff
  let Q : R.faces → Set F := fun s =>
    convexHull ℝ (((s : Finset E).image (A s s.2)) : Set F)
  have hQ : ∀ s, IsPolyhedron (Q s) := fun s =>
    isPolyhedron_convexHull_finset _
  have hcover : f '' K.space = ⋃ s, Q s := by
    rw [← hRK.space_eq]
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      obtain ⟨s, hs, hxs⟩ := R.mem_space_iff.mp hx
      apply mem_iUnion.mpr
      refine ⟨⟨s, hs⟩, ?_⟩
      change f x ∈ convexHull ℝ ((s.image (A s hs)) : Set F)
      rw [Finset.coe_image, ← (A s hs).image_convexHull]
      exact ⟨x, hxs, (hA s hs hxs).symm⟩
    · intro hy
      obtain ⟨s, hys⟩ := mem_iUnion.mp hy
      change y ∈ convexHull ℝ (((s : Finset E).image (A s s.2)) : Set F) at hys
      rw [Finset.coe_image, ← (A s s.2).image_convexHull] at hys
      obtain ⟨x, hxs, rfl⟩ := hys
      exact ⟨x, R.convexHull_subset_space s.2 hxs, hA s s.2 hxs⟩
  obtain ⟨L, hLf, hL, _, hLface⟩ := triangulate_family Q hQ
  refine ⟨L, hLf, hL.trans hcover.symm, ?_⟩
  intro s hs
  obtain ⟨t, hst⟩ := hLface s hs
  have hdim := card_bound_of_subdivision hRK hcard t t.2
  exact ((L.indep hs).card_le_card_of_subset_affineSpan
    ((subset_convexHull ℝ _).trans (hst.trans (convexHull_subset_affineSpan _)))).trans
    ((Finset.card_image_le).trans hdim)

/-- The literal trace of a PL path is a finite graph, even for paths with
self intersections, repeated portions, or constant portions. -/
theorem pl_trace_graph {U : Set E} {x y : U} (p : Path x y) (hp : IsPLPath p) :
    ∃ G : Geometry.SimplicialComplex ℝ E, G.faces.Finite ∧
      G.space = FinitePathCarrier.trace p ∧ ∀ s ∈ G.faces, s.card ≤ 2 := by
  classical
  obtain ⟨K, hKf, hK⟩ :=
    (isHPolytope_Icc (a := (0 : ℝ)) (b := 1)).isPolyhedron.exists_simplicialComplex
  letI : Finite K.faces := hKf.to_subtype
  have hpl : IsPiecewiseAffineOn (fun t : ℝ => (p.extend t).val) K.space := by
    rw [hK]
    exact hp
  have hdim : ∀ s ∈ K.faces, s.card ≤ 2 := by
    intro s hs
    simpa using card_le_finrank_succ_of_mem_faces K hs
  obtain ⟨G, hGf, hG, hGdim⟩ := triangulate_image K hpl hdim
  refine ⟨G, hGf, ?_, hGdim⟩
  rw [hG, hK]
  ext z
  constructor
  · rintro ⟨t, ht, rfl⟩
    refine ⟨⟨t, ht⟩, ?_⟩
    change (p ⟨t, ht⟩).val = (p.extend t).val
    rw [Path.extend_apply p ht]
  · rintro ⟨t, rfl⟩
    refine ⟨t.val, t.property, ?_⟩
    change (p.extend t.val).val = (p t).val
    rw [Path.extend_apply p t.property]

variable {I : Type*}

structure NormalForm (P : I → Set E) (A : Set E) where
  complex : Geometry.SimplicialComplex ℝ E
  finite_faces : complex.faces.Finite
  space_eq : complex.space = A
  pieces : ∀ i, (restrict complex (P i)).space = P i
  face_alternative : ∀ s ∈ complex.faces,
    (∃ i, convexHull ℝ (s : Set E) ⊆ P i) ∨ s.card ≤ 2

namespace NormalForm
variable {P : I → Set E} {A : Set E} (d : NormalForm P A)

def graph : Geometry.SimplicialComplex ℝ E :=
  subcomplexGeneratedBy d.complex {s | ¬ ∃ i, convexHull ℝ (s : Set E) ⊆ P i}

theorem graph_finite : d.graph.faces.Finite := by
  letI : Finite d.complex.faces := d.finite_faces.to_subtype
  exact subcomplexGeneratedBy_faces_finite _ _

theorem graph_card : ∀ s ∈ d.graph.faces, s.card ≤ 2 := by
  rintro s ⟨t, ⟨ht, htp⟩, hst, _⟩
  exact (Finset.card_le_card hst).trans ((d.face_alternative t ht).resolve_left htp)

theorem open_face_disjoint {s : Finset E} (hs : s ∈ d.complex.faces)
    (hsp : ¬ ∃ i, convexHull ℝ (s : Set E) ⊆ P i) (i : I) :
    Disjoint (openSimplex s) (P i) := by
  refine Set.disjoint_left.mpr ?_
  intro x hxs hxi
  obtain ⟨t, ht, hxt⟩ := (restrict d.complex (P i)).mem_space_iff.mp
    ((d.pieces i).symm.subset hxi)
  have hst := face_subset_of_mem_openSimplex_of_mem_convexHull d.complex hs ht.1 hxs hxt
  exact hsp ⟨i, (convexHull_mono (Finset.coe_subset.mpr hst)).trans ht.2⟩

theorem open_edge_disjoint {s : Finset E} (hs : s ∈ d.graph.faces)
    (hcard : s.card = 2) (i : I) : Disjoint (openSimplex s) (P i) := by
  obtain ⟨t, ⟨ht, htp⟩, hst, _⟩ := hs
  have htdim := (d.face_alternative t ht).resolve_left htp
  have he : s = t := Finset.eq_of_subset_of_card_le hst (by omega)
  subst t
  exact d.open_face_disjoint ht htp i

theorem carrier_eq : A = (⋃ i, P i) ∪ d.graph.space := by
  refine d.space_eq.symm.trans ?_
  apply Subset.antisymm
  · intro x hx
    obtain ⟨s, hs, hxs⟩ := d.complex.mem_space_iff.mp hx
    by_cases hp : ∃ i, convexHull ℝ (s : Set E) ⊆ P i
    · obtain ⟨i, hi⟩ := hp
      exact Or.inl (mem_iUnion.mpr ⟨i, hi hxs⟩)
    · exact Or.inr (d.graph.convexHull_subset_space
        ⟨s, ⟨hs, hp⟩, Finset.Subset.rfl, d.complex.nonempty_of_mem_faces hs⟩ hxs)
  · rintro x (hx | hx)
    · obtain ⟨i, hi⟩ := mem_iUnion.mp hx
      exact space_mono_of_faces_subset (restrict_faces_subset d.complex (P i))
        ((d.pieces i).symm.subset hi)
    · exact space_mono_of_faces_subset (subcomplexGeneratedBy_faces_subset _ _) hx

theorem graph_inter_piece_subset_vertices (i : I) :
    d.graph.space ∩ P i ⊆ d.complex.vertices := by
  rintro x ⟨hxg, hxi⟩
  rw [graph, subcomplexGeneratedBy_space] at hxg
  obtain ⟨t, ⟨ht, htp⟩, hxt⟩ := mem_iUnion₂.mp hxg
  obtain ⟨s, hs, hxs⟩ := exists_face_mem_openSimplex d.complex
    (d.complex.convexHull_subset_space ht hxt)
  have hst := face_subset_of_mem_openSimplex_of_mem_convexHull d.complex hs ht hxs hxt
  have htdim := (d.face_alternative t ht).resolve_left htp
  have hspos : 0 < s.card := Finset.card_pos.mpr (d.complex.nonempty_of_mem_faces hs)
  have hsone : s.card = 1 := by
    have hscard := (Finset.card_le_card hst).trans htdim
    by_contra hne
    have hscard2 : s.card = 2 := by omega
    have he : s = t := Finset.eq_of_subset_of_card_le hst (by omega)
    subst t
    exact Set.disjoint_left.mp (d.open_face_disjoint hs htp i) hxs hxi
  obtain ⟨v, rfl⟩ := Finset.card_eq_one.mp hsone
  have hxv : x = v := by
    simpa only [Finset.coe_singleton, convexHull_singleton, mem_singleton_iff] using
      openSimplex_subset_convexHull _ hxs
  subst x
  exact hs

theorem graph_inter_piece_finite (i : I) : (d.graph.space ∩ P i).Finite := by
  letI : Finite d.complex.faces := d.finite_faces.to_subtype
  exact (SimplicialComplex.finite_vertices d.complex).subset
    (d.graph_inter_piece_subset_vertices i)

end NormalForm

theorem normal_form_pieces_graphs {J : Type*} [Finite I] [Finite J]
    (P : I → Set E) (hP : ∀ i, IsPolyhedron (P i)) (b : E)
    (G : J → Geometry.SimplicialComplex ℝ E)
    (hGf : ∀ j, (G j).faces.Finite)
    (hGdim : ∀ j s, s ∈ (G j).faces → s.card ≤ 2) :
    Nonempty (NormalForm P (({b} ∪ ⋃ i, P i) ∪ ⋃ j, (G j).space)) := by
  classical
  letI (j : J) : Finite (G j).faces := (hGf j).to_subtype
  let T := I ⊕ (Unit ⊕ (Σ j : J, (G j).faces))
  let Q : T → Set E
    | Sum.inl i => P i
    | Sum.inr (Sum.inl _) => {b}
    | Sum.inr (Sum.inr s) => convexHull ℝ ((s.2 : Finset E) : Set E)
  have hQ : ∀ t, IsPolyhedron (Q t) := by
    intro t
    rcases t with i | (u | ⟨j, s⟩)
    · exact hP i
    · exact (isHPolytope_singleton b).isPolyhedron
    · exact isPolyhedron_convexHull_finset _
  obtain ⟨K, hKf, hK, hKQ, hface⟩ := triangulate_family Q hQ
  have hspace : (⋃ t, Q t) = ({b} ∪ ⋃ i, P i) ∪ ⋃ j, (G j).space := by
    ext x
    constructor
    · intro hx
      obtain ⟨t, hxt⟩ := mem_iUnion.mp hx
      rcases t with i | (u | ⟨j, s⟩)
      · exact Or.inl (Or.inr (mem_iUnion.mpr ⟨i, hxt⟩))
      · exact Or.inl (Or.inl hxt)
      · exact Or.inr (mem_iUnion.mpr ⟨j, (G j).convexHull_subset_space s.2 hxt⟩)
    · rintro ((hx | hx) | hx)
      · exact mem_iUnion.mpr ⟨Sum.inr (Sum.inl ()), hx⟩
      · obtain ⟨i, hi⟩ := mem_iUnion.mp hx
        exact mem_iUnion.mpr ⟨Sum.inl i, hi⟩
      · obtain ⟨j, hj⟩ := mem_iUnion.mp hx
        obtain ⟨s, hs, hxs⟩ := (G j).mem_space_iff.mp hj
        exact mem_iUnion.mpr ⟨Sum.inr (Sum.inr ⟨j, ⟨s, hs⟩⟩), hxs⟩
  refine ⟨⟨K, hKf, hK.trans hspace, fun i => hKQ (Sum.inl i), ?_⟩⟩
  intro s hs
  obtain ⟨t, hst⟩ := hface s hs
  rcases t with i | (u | ⟨j, t⟩)
  · exact Or.inl ⟨i, hst⟩
  · right
    have hst' : convexHull ℝ (s : Set E) ⊆ convexHull ℝ (({b} : Finset E) : Set E) := by
      simpa only [Q, Finset.coe_singleton, convexHull_singleton] using hst
    have hle := (K.indep hs).card_le_card_of_subset_affineSpan
      ((subset_convexHull ℝ _).trans (hst'.trans (convexHull_subset_affineSpan _)))
    simpa using hle.trans (by norm_num : ({b} : Finset E).card ≤ 2)
  · exact Or.inr (((K.indep hs).card_le_card_of_subset_affineSpan
      ((subset_convexHull ℝ _).trans (hst.trans (convexHull_subset_affineSpan _)))).trans
      (hGdim j t t.2))

/-- A normal form for the literal finite path carrier, without endpoint,
general-position, or faithfulness assumptions beyond those already present
in the actual PL paths. -/
theorem finite_paths_normal_form {J : Type*} [Finite I] [Finite J]
    {U : Set E} (P : I → Set E) (hPU : ∀ i, P i ⊆ U) (b : U) (a : ∀ i, P i)
    (p : ∀ i, Path b (Set.inclusion (hPU i) (a i))) (q : J → Path b b)
    (hP : ∀ i, IsPolyhedron (P i)) (hp : ∀ i, IsPLPath (p i))
    (hq : ∀ j, IsPLPath (q j)) :
    Nonempty (NormalForm P (FinitePathCarrier.carrier P hPU b a p q)) := by
  classical
  let Tr : I ⊕ J → Set E
    | Sum.inl i => FinitePathCarrier.trace (p i)
    | Sum.inr j => FinitePathCarrier.trace (q j)
  have ht : ∀ z, ∃ G : Geometry.SimplicialComplex ℝ E,
      G.faces.Finite ∧ G.space = Tr z ∧ ∀ s ∈ G.faces, s.card ≤ 2 := by
    intro z
    rcases z with i | j
    · exact pl_trace_graph (p i) (hp i)
    · exact pl_trace_graph (q j) (hq j)
  choose G hGf hGspace hGdim using ht
  obtain ⟨d⟩ := normal_form_pieces_graphs P hP b.val G hGf hGdim
  have he : ({b.val} ∪ ⋃ i, P i) ∪ ⋃ z, (G z).space =
      FinitePathCarrier.carrier P hPU b a p q := by
    ext x
    constructor
    · rintro ((hxb | hxP) | hxG)
      · exact Or.inl hxb
      · obtain ⟨i, hxi⟩ := mem_iUnion.mp hxP
        exact Or.inr (mem_iUnion.mpr ⟨Sum.inl i, Or.inl hxi⟩)
      · obtain ⟨z, hxz⟩ := mem_iUnion.mp hxG
        have hxTr := (hGspace z).subset hxz
        rcases z with i | j
        · exact Or.inr (mem_iUnion.mpr ⟨Sum.inl i, Or.inr hxTr⟩)
        · exact Or.inr (mem_iUnion.mpr ⟨Sum.inr j, hxTr⟩)
    · rintro (hxb | hxA)
      · exact Or.inl (Or.inl hxb)
      · obtain ⟨z, hxz⟩ := mem_iUnion.mp hxA
        rcases z with i | j
        · rcases hxz with hxP | hxTr
          · exact Or.inl (Or.inr (mem_iUnion.mpr ⟨i, hxP⟩))
          · exact Or.inr (mem_iUnion.mpr ⟨Sum.inl i, (hGspace (Sum.inl i)).symm.subset hxTr⟩)
        · exact Or.inr (mem_iUnion.mpr ⟨Sum.inr j, (hGspace (Sum.inr j)).symm.subset hxz⟩)
  exact ⟨{ d with space_eq := d.space_eq.trans he }⟩

section ActualRetained
open MixedCoreGoal RelativeInnerCoreGoal RelativeInnerPresentation RetainedConnectedCarrier
open PolyhedralGeneratorGoal
variable {U S : Set E} {C : MultiCoreIn U} {x : C.carrier}

/-- The existing actual retained carrier, unchanged, is literally its actual
terminal pieces together with a finite graph meeting them only at vertices. -/
theorem retained_normal_form (d : Result S C x) (R : Realization d) :
    Nonempty (NormalForm (pieceSet d) R.carrier) := by
  letI : Finite (ConnectedComponents d.terminal.carrier) :=
    finite_connectedComponents_space d.terminal.complex
  apply finite_paths_normal_form (pieceSet d) (pieceInside d)
    (Set.inclusion C.inside x) d.anchors R.connectors R.loops _ R.connectors_PL R.loops_PL
  intro c
  letI : Finite (connectedComponentComplex d.terminal.complex c).faces :=
    (connectedComponentComplex_faces_finite d.terminal.complex c).to_subtype
  exact isPolyhedron_space _

theorem exists_actual_normal_form (he : C.carrier = U) (d : Result S C x) :
    ∃ R : Realization d, Nonempty (NormalForm (pieceSet d) R.carrier) := by
  obtain ⟨R⟩ := PolyhedralRetainedGenerator.exists_realization d he
  exact ⟨R, retained_normal_form d R⟩

end ActualRetained

end RauzyN4.FinitePLNetwork
