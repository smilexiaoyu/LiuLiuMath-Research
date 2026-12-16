import RauzyN4.BingOriginalFineSideFaces
import DifferentialGeometry.Topology.PiecewiseLinear.SimplexBoundaryImage
import DifferentialGeometry.Topology.PiecewiseLinear.SimplicialMap

noncomputable section
open Set Metric Topology
open DifferentialGeometry.Topology.PiecewiseLinear
open RauzyN4.BingOriginalFineSideFaces RauzyN4.R148ActualEuclideanBoundarySphere
open scoped ContinuousMap

namespace RauzyN4.BingR148PullbackFaces

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2800000

/-- The fixed first coordinate vertex in the tetrahedral source model. -/
abbrev anchor : SourceSpace := Pi.single (0 : Fin 4) (1 : ℝ)

theorem anchor_mem_vertices : anchor ∈ sourceComplex.vertices := by
  classical
  have ha : anchor ∈ stdVertices 2 :=
    Finset.mem_image_of_mem _ (Finset.mem_univ (0 : Fin 4))
  change ({anchor} : Finset SourceSpace) ⊆ stdVertices 2 ∧
    ({anchor} : Finset SourceSpace).Nonempty ∧ ({anchor} : Finset SourceSpace) ≠ stdVertices 2
  refine ⟨Finset.singleton_subset_iff.mpr ha, Finset.singleton_nonempty _, ?_⟩
  intro h
  have hc := congrArg Finset.card h
  rw [Finset.card_singleton, card_stdVertices] at hc
  omega

/-- The fixed original sphere parameter of the first tetrahedron vertex. -/
def anchorParameter : StandardSphere :=
  BingSphereSidePush.standardSphereComplexHomeomorph
    ⟨anchor, sourceComplex.vertices_subset_space anchor_mem_vertices⟩

private theorem vertex_of_subdivision {K R : Geometry.SimplicialComplex ℝ SourceSpace}
    (hR : IsSubdivision R K) {v : SourceSpace} (hv : v ∈ K.vertices) : v ∈ R.vertices := by
  have hvh : v ∈ convexHull ℝ (({v} : Finset SourceSpace) : Set SourceSpace) :=
    subset_convexHull ℝ _ (by simp)
  obtain ⟨s, hs, _, hsub⟩ := hR.exists_face_subset_of_mem (K.mem_vertices.mp hv) hvh
  have hle : s ⊆ {v} := by
    intro w hw
    have h := hsub (subset_convexHull ℝ (s : Set SourceSpace) hw)
    simpa only [Finset.coe_singleton, convexHull_singleton, mem_singleton_iff,
      Finset.mem_singleton] using h
  exact R.down_closed hs (Finset.singleton_subset_iff.mpr (by
    obtain ⟨w, hw⟩ := R.nonempty_of_mem_faces hs
    have hwv := Finset.mem_singleton.mp (hle hw)
    exact hwv ▸ hw)) (Finset.singleton_nonempty _)

/-- Two distinct chains through the same vertex and triangle give the two
triangles that share the vertex-to-barycenter edge. -/
private theorem adjacent_in_barycentric
    (K : Geometry.SimplicialComplex ℝ SourceSpace) {s : Finset SourceSpace}
    (hs : s ∈ K.faces) (hsc : s.card = 3) {v : SourceSpace} (hv : v ∈ s) :
    let R := barycentricSubdivision K
    ∃ (f g e : R.faces), f.val.card = 3 ∧ g.val.card = 3 ∧ e.val.card = 2 ∧
      f ≠ g ∧ f.val ∩ g.val = e.val ∧ v ∈ e.val := by
  classical
  dsimp only
  have hc : 1 < (s.erase v).card := by rw [Finset.card_erase_of_mem hv, hsc]; decide
  obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp hc
  obtain ⟨hav, has⟩ := Finset.mem_erase.mp ha
  obtain ⟨hbv, hbs⟩ := Finset.mem_erase.mp hb
  have hvs : {v} ∈ K.faces :=
    K.down_closed hs (Finset.singleton_subset_iff.mpr hv) (Finset.singleton_nonempty _)
  let q (x : SourceSpace) : Finset SourceSpace := {v, x}
  have hqsub {x : SourceSpace} (hx : x ∈ s) : q x ⊆ s := by
    intro y hy
    simp only [q, Finset.mem_insert, Finset.mem_singleton] at hy
    rcases hy with rfl | rfl
    · exact hv
    · exact hx
  have hqface {x : SourceSpace} (hx : x ∈ s) : q x ∈ K.faces :=
    K.down_closed hs (hqsub hx) ⟨v, Finset.mem_insert_self _ _⟩
  have hqv (x : SourceSpace) : ({v} : Finset SourceSpace) ⊆ q x :=
    Finset.singleton_subset_iff.mpr (Finset.mem_insert_self _ _)
  have hflag {x : SourceSpace} (hx : x ∈ s) :
      IsFlag K ({q x, {v}, s} : Finset (Finset SourceSpace)) := by
    constructor
    · intro t ht
      simp only [Finset.mem_insert, Finset.mem_singleton] at ht
      rcases ht with rfl | rfl | rfl
      · exact hqface hx
      · exact hvs
      · exact hs
    · intro l hl r hr
      simp only [Finset.mem_insert, Finset.mem_singleton] at hl hr
      have hvs' := (hqv x).trans (hqsub hx)
      rcases hl with rfl | rfl | rfl <;> rcases hr with rfl | rfl | rfl <;>
        first | exact Or.inl (Finset.Subset.refl _) | exact Or.inl (hqv x) |
          exact Or.inr (hqv x) | exact Or.inl (hqsub hx) | exact Or.inr (hqsub hx) |
          exact Or.inl hvs' | exact Or.inr hvs'
  let cent (t : Finset SourceSpace) : SourceSpace := t.centroid ℝ id
  have hcent : Set.InjOn cent K.faces :=
    injOn_faces_of_mem_openSimplex K (centroid_mem_openSimplex_of_mem_faces K)
  have hcv : cent {v} = v := Finset.centroid_singleton ℝ id v
  have hqcard {x : SourceSpace} (hx : x ≠ v) : (q x).card = 2 := by
    simp [q, hx.symm]
  have hne {u w : Finset SourceSpace} (hu : u ∈ K.faces) (hw : w ∈ K.faces)
      (hn : u.card ≠ w.card) : cent u ≠ cent w :=
    fun h => hn (congrArg Finset.card (hcent hu hw h))
  let e : Finset SourceSpace := {v, cent s}
  let f : Finset SourceSpace := insert (cent (q a)) e
  let g : Finset SourceSpace := insert (cent (q b)) e
  have hvcent : v ≠ cent s := by
    rw [← hcv]
    exact hne hvs hs (by rw [Finset.card_singleton, hsc]; decide)
  have hec : e.card = 2 := by simp [e, hvcent]
  have haNot : cent (q a) ∉ e := by
    have ha0 : cent (q a) ≠ v := by
      rw [← hcv]
      exact hne (hqface has) hvs (by rw [hqcard hav, Finset.card_singleton]; decide)
    have ha1 := hne (hqface has) hs (by rw [hqcard hav, hsc]; decide)
    simp [e, ha0, ha1]
  have hbNot : cent (q b) ∉ e := by
    have hb0 : cent (q b) ≠ v := by
      rw [← hcv]
      exact hne (hqface hbs) hvs (by rw [hqcard hbv, Finset.card_singleton]; decide)
    have hb1 := hne (hqface hbs) hs (by rw [hqcard hbv, hsc]; decide)
    simp [e, hb0, hb1]
  have habc : cent (q a) ≠ cent (q b) := by
    intro h
    have hqeq := hcent (hqface has) (hqface hbs) h
    have hmem : a ∈ q b := hqeq ▸ (Finset.mem_insert_of_mem (Finset.mem_singleton_self a) : a ∈ q a)
    exact (Finset.mem_insert.mp hmem).elim hav (fun h => hab (Finset.mem_singleton.mp h))
  have hface {x : SourceSpace} (hx : x ∈ s) :
      insert (cent (q x)) e ∈ (barycentricSubdivision K).faces := by
    refine ⟨{q x, {v}, s}, hflag hx, Finset.insert_nonempty _ _, ?_⟩
    simp only [Finset.image_insert, Finset.image_singleton]
    change insert (cent (q x)) e = insert (cent (q x)) {cent {v}, cent s}
    rw [hcv]
  have hf := hface has
  have hg := hface hbs
  have he : e ∈ (barycentricSubdivision K).faces :=
    (barycentricSubdivision K).down_closed hf (Finset.subset_insert _ _) ⟨v, Finset.mem_insert_self _ _⟩
  have hfc : f.card = 3 := by
    change (insert (cent (q a)) e).card = 3
    rw [Finset.card_insert_of_notMem haNot, hec]
  have hgc : g.card = 3 := by
    change (insert (cent (q b)) e).card = 3
    rw [Finset.card_insert_of_notMem hbNot, hec]
  have heq : f ∩ g = e := by
    ext x
    simp only [f, g, Finset.mem_inter, Finset.mem_insert]
    by_cases hx : x ∈ e
    · simp [hx]
    · simpa only [hx, or_false, iff_false] using
        (show ¬ (x = cent (q a) ∧ x = cent (q b)) from fun h => habc (h.1.symm.trans h.2))
  refine ⟨⟨f, hf⟩, ⟨g, hg⟩, ⟨e, he⟩, hfc, hgc, hec, ?_, heq, Finset.mem_insert_self _ _⟩
  intro h
  have h' : f = g := congrArg Subtype.val h
  have hx : cent (q a) ∈ g := h' ▸ (Finset.mem_insert_self _ _ : cent (q a) ∈ f)
  exact (Finset.mem_insert.mp hx).elim habc haNot

/-- The model is an actual subdivision of the full tetrahedron boundary.
Its trace is transported by the accepted standard-sphere parametrization
of the original R148 embedding. -/
structure AdjacentFaces where
  R : Geometry.SimplicialComplex ℝ SourceSpace
  subdivision : IsSubdivision R sourceComplex
  facesFinite : R.faces.Finite
  first : R.faces
  second : R.faces
  edge : R.faces
  first_card : first.val.card = 3
  second_card : second.val.card = 3
  edge_card : edge.val.card = 2
  distinct : first ≠ second
  common_edge : first.val ∩ second.val = edge.val
  anchor_edge : anchor ∈ edge.val

theorem exists_adjacent_faces {ε : ℝ} (hε : 0 < ε) :
    ∃ A : AdjacentFaces,
      (∀ s ∈ A.R.faces, diam (convexHull ℝ (s : Set SourceSpace)) < ε) ∧
      ∀ (s : A.R.faces) (x y : A.R.space),
        x.val ∈ convexHull ℝ (s.val : Set SourceSpace) →
        y.val ∈ convexHull ℝ (s.val : Set SourceSpace) →
        dist (boundaryEmbedding (parameter A.R A.subdivision x))
          (boundaryEmbedding (parameter A.R A.subdivision y)) < ε := by
  classical
  let : Finite sourceComplex.faces :=
    (simplexBoundary_faces_finite (stdVertices 2) (stdVertices_affineIndependent 2)).to_subtype
  let p := BingSphereSidePush.standardSphereComplexHomeomorph
  let g : sourceComplex.space → Space3 := boundaryEmbedding ∘ p
  have hg : UniformContinuous g :=
    CompactSpace.uniformContinuous_of_continuous (boundaryEmbedding.continuous.comp p.continuous)
  obtain ⟨δ, hδ, hdist⟩ := Metric.uniformContinuous_iff.mp hg ε hε
  let ρ := min ε δ
  have hρ : 0 < ρ := lt_min hε hδ
  obtain ⟨K, hK, hKfin, _, hmesh⟩ := exists_isSubdivision_diam_lt sourceComplex
    (N := 2) BingSphereSidePush.standardSphereComplex_card_le hρ
  let : Finite K.faces := hKfin.to_subtype
  have hSphere : IsPLSphere 2 K.space := hK.space_eq.symm ▸ isPLSphere_simplexBoundary_std 2
  have hv := vertex_of_subdivision hK anchor_mem_vertices
  obtain ⟨s, hs, hvs, hsc⟩ := exists_face_superset_card_eq_of_isPLSphere K hSphere (K.mem_vertices.mp hv)
  obtain ⟨f, j, e, hf, hj, he, hfj, hint, ha⟩ :=
    adjacent_in_barycentric K hs hsc (hvs (Finset.mem_singleton_self anchor))
  let R := barycentricSubdivision K
  have hRK : IsSubdivision R K := barycentricSubdivision_isSubdivision K
  have hR : IsSubdivision R sourceComplex := hRK.trans hK
  let A : AdjacentFaces := ⟨R, hR, Set.toFinite _, f, j, e, hf, hj, he, hfj, hint, ha⟩
  have hfine (t : Finset SourceSpace) (ht : t ∈ R.faces) :
      diam (convexHull ℝ (t : Set SourceSpace)) < ρ := by
    obtain ⟨u, hu, htu⟩ := hRK.exists_face_subset ht
    exact (diam_mono htu (u.finite_toSet.isCompact_convexHull ℝ).isBounded).trans_lt (hmesh u hu)
  refine ⟨A, fun t ht => (hfine t ht).trans_le (min_le_left _ _), ?_⟩
  intro t x y hx hy
  have hd := (dist_le_diam_of_mem (t.val.finite_toSet.isCompact_convexHull ℝ).isBounded hx hy).trans_lt
    ((hfine t.val t.property).trans_le (min_le_right _ _))
  let a : sourceComplex.space := Homeomorph.setCongr hR.space_eq x
  let b : sourceComplex.space := Homeomorph.setCongr hR.space_eq y
  exact hdist (a := a) (b := b) (show dist a b < δ from hd)

namespace AdjacentFaces

variable (A : AdjacentFaces)

/-- Transport a subset of the tetrahedral model through the original
parameter sphere. The inclusion into Euclidean space is boundaryEmbedding. -/
def transport (X : Set SourceSpace) : Set StandardSphere :=
  parameter A.R A.subdivision '' ((Subtype.val : A.R.space → SourceSpace) ⁻¹' X)

def trace (s : A.R.faces) : Set StandardSphere :=
  A.transport (convexHull ℝ (s.val : Set SourceSpace))

theorem mem_transport_iff (X : Set SourceSpace) (x : A.R.space) :
    parameter A.R A.subdivision x ∈ A.transport X ↔ x.val ∈ X := by
  constructor
  · rintro ⟨y, hy, heq⟩
    have h := (parameter A.R A.subdivision).injective heq
    exact h ▸ hy
  · intro hx
    exact ⟨x, hx, rfl⟩

theorem mem_trace_iff (s : A.R.faces) (x : A.R.space) :
    parameter A.R A.subdivision x ∈ A.trace s ↔ x.val ∈ convexHull ℝ (s.val : Set SourceSpace) :=
  A.mem_transport_iff _ x

theorem transport_mono {X Y : Set SourceSpace} (h : X ⊆ Y) :
    A.transport X ⊆ A.transport Y :=
  image_mono (preimage_mono h)

theorem trace_inter : A.trace A.first ∩ A.trace A.second = A.trace A.edge := by
  ext q
  obtain ⟨x, rfl⟩ := (parameter A.R A.subdivision).surjective q
  rw [mem_inter_iff, A.mem_trace_iff, A.mem_trace_iff, A.mem_trace_iff]
  change x.val ∈ (convexHull ℝ (A.first.val : Set SourceSpace) ∩
    convexHull ℝ (A.second.val : Set SourceSpace)) ↔ _
  rw [A.R.convexHull_inter_convexHull A.first.property A.second.property,
    ← Finset.coe_inter, A.common_edge]

/-- The complete closed rim of a triangular source face. -/
def rim (s : A.R.faces) : Set StandardSphere :=
  A.transport (⋃ v ∈ s.val, convexHull ℝ ((s.val.erase v : Finset SourceSpace) : Set SourceSpace))

theorem edge_subset_rim_left : A.trace A.edge ⊆ A.rim A.first := by
  have hn : ¬ A.first.val ⊆ A.second.val := by
    intro h
    have heq := Finset.eq_of_subset_of_card_le h (by rw [A.first_card, A.second_card])
    exact A.distinct (Subtype.ext heq)
  obtain ⟨v, hv, hvs⟩ := Finset.not_subset.mp hn
  apply A.transport_mono
  have hsub : (A.edge.val : Set SourceSpace) ⊆ (A.first.val.erase v : Set SourceSpace) := by
    intro x hx
    rw [← A.common_edge, Finset.coe_inter] at hx
    exact Finset.mem_erase.mpr ⟨fun h => hvs (h ▸ hx.2), hx.1⟩
  intro x hx
  exact mem_iUnion₂.mpr ⟨v, hv, convexHull_mono hsub hx⟩

theorem edge_subset_rim_right : A.trace A.edge ⊆ A.rim A.second := by
  have hn : ¬ A.second.val ⊆ A.first.val := by
    intro h
    have heq := Finset.eq_of_subset_of_card_le h (by rw [A.first_card, A.second_card])
    exact A.distinct (Subtype.ext heq.symm)
  obtain ⟨v, hv, hvf⟩ := Finset.not_subset.mp hn
  apply A.transport_mono
  have hsub : (A.edge.val : Set SourceSpace) ⊆ (A.second.val.erase v : Set SourceSpace) := by
    intro x hx
    rw [← A.common_edge, Finset.coe_inter] at hx
    exact Finset.mem_erase.mpr ⟨fun h => hvf (h ▸ hx.1), hx.2⟩
  intro x hx
  exact mem_iUnion₂.mpr ⟨v, hv, convexHull_mono hsub hx⟩

theorem anchorParameter_mem_edge : anchorParameter ∈ A.trace A.edge := by
  have hm : anchor ∈ convexHull ℝ (A.edge.val : Set SourceSpace) :=
    subset_convexHull ℝ _ A.anchor_edge
  let x : A.R.space := ⟨anchor, A.R.convexHull_subset_space A.edge.property hm⟩
  change parameter A.R A.subdivision x ∈ A.trace A.edge
  exact (A.mem_trace_iff A.edge x).mpr hm

/-- The actual parameter of the barycenter of the common edge. -/
def commonPoint : StandardSphere :=
  parameter A.R A.subdivision ⟨A.edge.val.centroid ℝ id,
    A.R.convexHull_subset_space A.edge.property
      (openSimplex_subset_convexHull _ (centroid_mem_openSimplex_of_mem_faces A.R _ A.edge.property))⟩

theorem commonPoint_mem_edge : A.commonPoint ∈ A.trace A.edge :=
  (A.mem_trace_iff _ _).mpr
    (openSimplex_subset_convexHull _ (centroid_mem_openSimplex_of_mem_faces A.R _ A.edge.property))


theorem commonPoint_in_open_edge :
    ((parameter A.R A.subdivision).symm A.commonPoint).val ∈ openSimplex A.edge.val := by
  rw [commonPoint, Homeomorph.symm_apply_apply]
  exact centroid_mem_openSimplex_of_mem_faces A.R _ A.edge.property

theorem carrierFace_commonPoint :
    carrierFace A.R ((parameter A.R A.subdivision).symm A.commonPoint).val = A.edge.val := by
  let x := (parameter A.R A.subdivision).symm A.commonPoint
  exact face_eq_of_mem_openSimplex A.R (carrierFace_mem x.property) A.edge.property
    (mem_openSimplex_carrierFace x.property) A.commonPoint_in_open_edge

theorem commonPoint_mem_both_rims :
    A.commonPoint ∈ A.rim A.first ∩ A.rim A.second :=
  ⟨A.edge_subset_rim_left A.commonPoint_mem_edge, A.edge_subset_rim_right A.commonPoint_mem_edge⟩

/-- The same model carried to the literal relative tile boundary before the
Euclidean coordinate change. This is the R148 two-disk sphere homeomorphism
used in the definition of the original embedding. -/
def originalPullback : A.R.space ≃ₜ ↥(frontier (planeTranslate 0)) :=
  (parameter A.R A.subdivision).trans R148BoundarySphereGluing.boundarySphereHomeomorph.symm

theorem boundaryEmbedding_coordinates (x : A.R.space) :
    boundaryEmbedding (parameter A.R A.subdivision x) =
      R148ActualSphereCompactification.planeEuclideanHomeomorph (A.originalPullback x).val := rfl

theorem isClosed_transport {X : Set SourceSpace} (hX : IsClosed X) : IsClosed (A.transport X) :=
  (parameter A.R A.subdivision).isClosedMap _ (hX.preimage continuous_subtype_val)

theorem trace_isCompact (s : A.R.faces) : IsCompact (A.trace s) := by
  let : Finite A.R.faces := A.facesFinite.to_subtype
  exact (A.isClosed_transport
    (s.val.finite_toSet.isCompact_convexHull ℝ).isClosed).isCompact

theorem rim_subset_trace (s : A.R.faces) : A.rim s ⊆ A.trace s := by
  apply A.transport_mono
  exact iUnion₂_subset fun v _ =>
    convexHull_mono (Finset.coe_subset.mpr (Finset.erase_subset v s.val))

/-- Delete every closed face except the chosen one. For triangular faces this
produces a nonempty relatively open patch disjoint from any other face. -/
def patch (s : A.R.faces) : Set StandardSphere :=
  (A.transport (⋃ t ∈ {t : Finset SourceSpace | t ∈ A.R.faces ∧ t ≠ s.val},
    convexHull ℝ (t : Set SourceSpace)))ᶜ

theorem patch_isOpen (s : A.R.faces) : IsOpen (A.patch s) := by
  have hfin : {t : Finset SourceSpace | t ∈ A.R.faces ∧ t ≠ s.val}.Finite :=
    A.facesFinite.subset (fun _ ht => ht.1)
  exact (A.isClosed_transport (hfin.isClosed_biUnion fun t _ =>
    (t.finite_toSet.isCompact_convexHull ℝ).isClosed)).isOpen_compl

theorem patch_subset_trace (s : A.R.faces) : A.patch s ⊆ A.trace s := by
  intro q hq
  obtain ⟨x, rfl⟩ := (parameter A.R A.subdivision).surjective q
  obtain ⟨t, ht, hx⟩ := A.R.mem_space_iff.mp x.property
  by_cases heq : t = s.val
  · exact (A.mem_trace_iff s x).2 (heq ▸ hx)
  · exact (hq ((A.mem_transport_iff _ x).2 (mem_iUnion₂.mpr ⟨t, ⟨ht, heq⟩, hx⟩))).elim

theorem patch_disjoint_trace {s t : A.R.faces} (hst : s ≠ t) :
    Disjoint (A.patch s) (A.trace t) := by
  apply Set.disjoint_left.mpr
  intro q hq hqt
  obtain ⟨x, rfl⟩ := (parameter A.R A.subdivision).surjective q
  exact hq ((A.mem_transport_iff _ x).2
    (mem_iUnion₂.mpr ⟨t.val, ⟨t.property, fun h => hst (Subtype.ext h.symm)⟩,
      (A.mem_trace_iff t x).1 hqt⟩))

theorem patch_nonempty (s : A.R.faces) (hcard : s.val.card = 3) : (A.patch s).Nonempty := by
  classical
  let : Finite A.R.faces := A.facesFinite.to_subtype
  have hS : IsPLSphere 2 A.R.space :=
    A.subdivision.space_eq.symm ▸ isPLSphere_simplexBoundary_std 2
  have hs := centroid_mem_openSimplex_of_mem_faces A.R s.val s.property
  have hh := openSimplex_subset_convexHull s.val hs
  let x : A.R.space := ⟨s.val.centroid ℝ id, A.R.convexHull_subset_space s.property hh⟩
  refine ⟨parameter A.R A.subdivision x, ?_⟩
  intro hu
  obtain ⟨t, ht, hxt⟩ := mem_iUnion₂.mp ((A.mem_transport_iff _ x).1 hu)
  have hI := A.R.inter_subset_convexHull s.property ht.1 ⟨hh, hxt⟩
  rw [← Finset.coe_inter] at hI
  have hsub := subset_of_mem_openSimplex_of_mem_convexHull
    (A.R.indep s.property) (Finset.Subset.refl _) Finset.inter_subset_left hs hI
  have hst := hsub.trans Finset.inter_subset_right
  have htc := card_le_of_isPLSphere A.R hS ht.1
  exact ht.2 (Finset.eq_of_subset_of_card_le hst (hcard.symm ▸ htc)).symm

theorem pair_open_patches :
    (IsOpen (A.patch A.first) ∧ (A.patch A.first).Nonempty ∧
      A.patch A.first ⊆ A.trace A.first ∧ Disjoint (A.patch A.first) (A.trace A.second)) ∧
    (IsOpen (A.patch A.second) ∧ (A.patch A.second).Nonempty ∧
      A.patch A.second ⊆ A.trace A.second ∧ Disjoint (A.patch A.second) (A.trace A.first)) :=
  ⟨⟨A.patch_isOpen _, A.patch_nonempty _ A.first_card,
      A.patch_subset_trace _, A.patch_disjoint_trace A.distinct⟩,
   ⟨A.patch_isOpen _, A.patch_nonempty _ A.second_card,
      A.patch_subset_trace _, A.patch_disjoint_trace A.distinct.symm⟩⟩

/-- A parameter disk with its whole boundary mapped to the closed rim. -/
theorem disk_and_rim (s : A.R.faces) (hcard : s.val.card = 3) :
    ∃ F : C(↥(stdSimplex ℝ (Fin 3)), StandardSphere),
      IsEmbedding F ∧ range F = A.trace s ∧
        F '' ((Subtype.val : ↥(stdSimplex ℝ (Fin 3)) → (Fin 3 → ℝ)) ⁻¹'
          stdSimplexBoundary 2) = A.rim s := by
  classical
  have hball : IsPLBall 2 (convexHull ℝ (s.val : Set SourceSpace)) :=
    isPLBall_convexHull_of_affineIndependent _ (A.R.indep s.property) hcard
  obtain ⟨f, hf⟩ := hball
  let fR : C(↥(stdSimplex ℝ (Fin 3)), A.R.space) :=
    ⟨fun z => ⟨f z, A.R.convexHull_subset_space s.property (hf.bijOn.mapsTo z.property)⟩,
      hf.isPiecewiseAffineOn.continuousOn.domRestrict.subtype_mk _⟩
  let p := parameter A.R A.subdivision
  let F : C(↥(stdSimplex ℝ (Fin 3)), StandardSphere) := (⟨p, p.continuous⟩ : C(A.R.space, StandardSphere)).comp fR
  have hinj : Function.Injective F := by
    intro x y h
    apply Subtype.ext
    exact hf.bijOn.injOn x.property y.property (congrArg Subtype.val (p.injective h))
  have hbd := image_stdSimplexBoundary_of_isPLHomeomorphOn_convexHull
    (A.R.indep s.property) (n := 1) hcard hf
  rw [simplexBoundary_space _ _ (by rw [hcard]; decide)] at hbd
  refine ⟨F, (F.continuous.isClosedEmbedding hinj).isEmbedding, ?_, ?_⟩
  · apply Set.Subset.antisymm
    · rintro _ ⟨x, rfl⟩
      exact ⟨fR x, hf.bijOn.mapsTo x.property, rfl⟩
    · rintro _ ⟨y, hy, rfl⟩
      obtain ⟨x, hx, hxy⟩ := hf.bijOn.surjOn hy
      exact ⟨⟨x, hx⟩, congrArg p (Subtype.ext hxy)⟩
  · apply Set.Subset.antisymm
    · rintro _ ⟨x, hx, rfl⟩
      exact ⟨fR x, hbd.subset ⟨x.val, hx, rfl⟩, rfl⟩
    · rintro _ ⟨y, hy, rfl⟩
      obtain ⟨x, hx, hxy⟩ := hbd.symm.subset hy
      exact ⟨⟨x, hx.1⟩, hx, congrArg p (Subtype.ext hxy)⟩

/-- The full common edge is a nondegenerate closed arc. The center of its
parameter interval goes to the chosen common point. -/
theorem edge_arc :
    ∃ F : C(unitInterval, StandardSphere),
      IsEmbedding F ∧ range F = A.trace A.edge ∧
        F ⟨(1 : ℝ) / 2, by constructor <;> norm_num⟩ = A.commonPoint := by
  classical
  obtain ⟨u, v, huv, he⟩ := Finset.card_eq_two.mp A.edge_card
  have hHull : convexHull ℝ (A.edge.val : Set SourceSpace) = segment ℝ u v := by
    rw [he, Finset.coe_pair, convexHull_pair]
  let J := Path.segment u v
  have hJ (t : unitInterval) : J t ∈ convexHull ℝ (A.edge.val : Set SourceSpace) := by
    rw [hHull, ← Path.range_segment]
    exact mem_range_self t
  let fR : C(unitInterval, A.R.space) :=
    ⟨fun t => ⟨J t, A.R.convexHull_subset_space A.edge.property (hJ t)⟩,
      J.continuous.subtype_mk _⟩
  let p := parameter A.R A.subdivision
  let F : C(unitInterval, StandardSphere) := (⟨p, p.continuous⟩ : C(A.R.space, StandardSphere)).comp fR
  have hinj : Function.Injective F := by
    intro x y h
    apply Path.segment_injective_of_ne huv
    exact congrArg Subtype.val (p.injective h)
  refine ⟨F, (F.continuous.isClosedEmbedding hinj).isEmbedding, ?_, ?_⟩
  · apply Set.Subset.antisymm
    · rintro _ ⟨x, rfl⟩
      exact (A.mem_trace_iff A.edge (fR x)).2 (hJ x)
    · rintro _ ⟨y, hy, rfl⟩
      have hy' : y.val ∈ range J := by
        rw [Path.range_segment, ← hHull]
        exact hy
      obtain ⟨x, hxy⟩ := hy'
      exact ⟨x, congrArg p (Subtype.ext hxy)⟩
  · apply congrArg p
    apply Subtype.ext
    change Path.segment u v ⟨(1 : ℝ) / 2, _⟩ = A.edge.val.centroid ℝ id
    rw [Path.segment_apply, he, Finset.centroid_pair]
    change AffineMap.lineMap u v (1 / 2 : ℝ) = (2⁻¹ : ℝ) • (v - u) + u
    rw [AffineMap.lineMap_apply]
    congr 1
    norm_num

end AdjacentFaces
end RauzyN4.BingR148PullbackFaces
