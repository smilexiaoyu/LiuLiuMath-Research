import RauzyN4.OpenSubcomplexRetraction
import DifferentialGeometry.Topology.VanKampen.DisjointSimplyConnectedCover

/-! A genuine two-open-set cover for the actual graph normal form.  The
vertex side retracts to the retained pieces together with isolated vertices.
Every path component on the edge side, and on the overlap, is contractible.
The final producer is applied to the literal normal form, after one explicit
barycentric subdivision; the cover is not a new hypothesis. -/
noncomputable section
open Set Topology Classical
open scoped ContinuousMap
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear
open DifferentialGeometry.Topology.VanKampen
namespace RauzyN4.FinitePLNetworkCover
set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000000
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
local instance : DecidableEq E := Classical.decEq _

structure PairData (K L : Geometry.SimplicialComplex ℝ E) where
  subcomplex : L.faces ⊆ K.faces
  full : OpenSubcomplexRetraction.IsFull K L
  outside_dim : ∀ s ∈ K.faces, s ∉ L.faces → s.card ≤ 2
  one_outside_vertex : ∀ s ∈ K.faces, ∀ v ∈ s, ∀ w ∈ s,
    v ∉ L.vertices → w ∉ L.vertices → v = w

def preimageHomeomorph {A B : Set E} (hAB : A ⊆ B) :
    ((Subtype.val : B → E) ⁻¹' A) ≃ₜ A where
  toFun x := ⟨x.val.val, x.property⟩
  invFun x := ⟨⟨x.val, hAB x.property⟩, x.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

theorem starConvex_openStar (K : Geometry.SimplicialComplex ℝ E)
    {v : E} (hv : {v} ∈ K.faces) : StarConvex ℝ v (openStar K v) := by
  have hvstar : v ∈ openStar K v := (mem_openStar_iff K hv).mpr (Or.inl rfl)
  rw [starConvex_iff_forall_pos hvstar]
  intro y hy a b ha hb hab
  rcases (mem_openStar_iff K hv).mp hy with rfl | ⟨z, hz, s, hs, hs', rfl⟩
  · simpa [← add_smul, hab]
  · apply (mem_openStar_iff K hv).mpr
    refine Or.inr ⟨z, hz, b * s, mul_pos hb hs, ?_, ?_⟩
    · nlinarith
    · rw [smul_add, smul_smul, ← add_assoc, ← add_smul, hab, one_smul]

namespace PairData
variable {K L : Geometry.SimplicialComplex ℝ E} [Finite K.faces] (d : PairData K L)

def vertexSide (_d : PairData K L) : Set K.space := OpenSubcomplexRetraction.neighborhood K L
def edgeSide (_d : PairData K L) : Set K.space := {x | x.val ∉ L.space}

theorem vertexSide_open : IsOpen d.vertexSide :=
  OpenSubcomplexRetraction.neighborhood_open K L

theorem edgeSide_open : IsOpen d.edgeSide := by
  letI : Finite L.faces := ((Set.toFinite K.faces).subset d.subcomplex).to_subtype
  exact (isPolyhedron_space L).isClosed.isOpen_compl.preimage continuous_subtype_val

theorem cover : d.vertexSide ∪ d.edgeSide = univ := by
  apply eq_univ_of_forall
  intro x
  by_cases hx : x.val ∈ L.space
  · left
    change 0 < subcomplexBarycentricMass K L x.val
    rw [OpenSubcomplexRetraction.mass_one K L d.subcomplex hx]
    exact zero_lt_one
  · exact Or.inr hx

def vertexEquiv : L.space ≃ₕ d.vertexSide :=
  OpenSubcomplexRetraction.homotopyEquiv K L d.subcomplex d.full

private theorem vertex_mem_face_of_star {s : Finset E} (hs : s ∈ K.faces)
    {x v : E} (hxs : x ∈ openSimplex s) (hxv : x ∈ openStar K v) : v ∈ s := by
  by_contra hv
  exact hxv.2 (mem_iUnion₂.mpr ⟨s, ⟨hs, hv⟩, openSimplex_subset_convexHull s hxs⟩)

private theorem exists_outside_vertex (d : PairData K L) {s : Finset E} (hs : s ∈ K.faces)
    {x : E} (hxs : x ∈ convexHull ℝ (s : Set E)) (hxL : x ∉ L.space) :
    ∃ v ∈ s, v ∉ L.vertices := by
  by_contra h
  push_neg at h
  have hf : s.filter (· ∈ L.vertices) = s := Finset.filter_eq_self.mpr h
  have hsL : s ∈ L.faces := by
    have := d.full s hs (hf.symm ▸ K.nonempty_of_mem_faces hs)
    rwa [hf] at this
  exact hxL (L.convexHull_subset_space hsL hxs)

def OutsideVertex (_d : PairData K L) := {v : E // v ∈ K.vertices ∧ v ∉ L.vertices}
def star (v : d.OutsideVertex) : Set K.space := Subtype.val ⁻¹' openStar K v.val

theorem star_open (v : d.OutsideVertex) : IsOpen (d.star v) :=
  isOpen_preimage_openStar K v.val

theorem star_disjoint : Pairwise fun v w : d.OutsideVertex => Disjoint (d.star v) (d.star w) := by
  intro v w hvw
  refine Set.disjoint_left.mpr ?_
  intro x hxv hxw
  obtain ⟨s, hs, hxs⟩ := exists_face_mem_openSimplex K x.property
  have hv := vertex_mem_face_of_star hs hxs hxv
  have hw := vertex_mem_face_of_star hs hxs hxw
  exact hvw (Subtype.ext (d.one_outside_vertex s hs v.val hv w.val hw v.property.2 w.property.2))

theorem edgeSide_eq_stars : d.edgeSide = ⋃ v : d.OutsideVertex, d.star v := by
  ext x
  constructor
  · intro hx
    obtain ⟨s, hs, hxs⟩ := exists_face_mem_openSimplex K x.property
    obtain ⟨v, hv, hvL⟩ := d.exists_outside_vertex hs (openSimplex_subset_convexHull s hxs) hx
    have hvK : v ∈ K.vertices :=
      K.down_closed hs (Finset.singleton_subset_iff.mpr hv) (Finset.singleton_nonempty v)
    exact mem_iUnion.mpr ⟨⟨v, hvK, hvL⟩, x.property,
      notMem_avoidingUnion_of_mem_openSimplex K hs hxs hv⟩
  · intro hx
    obtain ⟨v, hxv⟩ := mem_iUnion.mp hx
    intro hxL
    obtain ⟨s, hs, hxs⟩ := L.mem_space_iff.mp hxL
    have hvnot : v.val ∉ s := by
      intro hv
      exact v.property.2 (L.down_closed hs (Finset.singleton_subset_iff.mpr hv)
        (Finset.singleton_nonempty v.val))
    exact hxv.2 (mem_iUnion₂.mpr ⟨s, ⟨d.subcomplex hs, hvnot⟩, hxs⟩)

theorem star_simplyConnected (v : d.OutsideVertex) : SimplyConnectedSpace (d.star v) := by
  letI : ContractibleSpace (openStar K v.val) :=
    (starConvex_openStar K v.property.1).contractibleSpace
      ⟨v.val, (mem_openStar_iff K v.property.1).mpr (Or.inl rfl)⟩
  exact (preimageHomeomorph (openStar_subset_space K v.val)).toHomotopyEquiv.simplyConnectedSpace

theorem edgeSide_pathQuotient_subsingleton (x y : d.edgeSide) :
    Subsingleton (Path.Homotopic.Quotient x y) := by
  have h : ∀ x y : ↑(⋃ v : d.OutsideVertex, d.star v),
      Subsingleton (Path.Homotopic.Quotient x y) :=
    subsingleton_pathHomotopicQuotient_iUnion_of_pairwise_disjoint d.star d.star_open
      d.star_disjoint d.star_simplyConnected
  rw [← d.edgeSide_eq_stars] at h
  exact h x y

def MixedEdge (_d : PairData K L) := {s : Finset E // s ∈ K.faces ∧ s.card = 2 ∧
  (∃ v ∈ s, v ∈ L.vertices) ∧ (∃ w ∈ s, w ∉ L.vertices)}
def edgeOpen (s : d.MixedEdge) : Set K.space := Subtype.val ⁻¹' openSimplex s.val

theorem mixed_not_base (s : d.MixedEdge) : s.val ∉ L.faces := by
  intro hs
  obtain ⟨v, hv, hvL⟩ := s.property.2.2.2
  exact hvL (L.down_closed hs (Finset.singleton_subset_iff.mpr hv) (Finset.singleton_nonempty v))

theorem mixed_maximal (s : d.MixedEdge) {t : Finset E} (ht : t ∈ K.faces)
    (hst : s.val ⊆ t) : s.val = t := by
  have htL : t ∉ L.faces := fun h => d.mixed_not_base s
    (L.down_closed h hst (K.nonempty_of_mem_faces s.property.1))
  exact Finset.eq_of_subset_of_card_le hst (by rw [s.property.2.1]; exact d.outside_dim t ht htL)

theorem edgeOpen_eq_stars (s : d.MixedEdge) :
    d.edgeOpen s = ⋂ v : (s.val : Finset E), (Subtype.val ⁻¹' openStar K v.val) := by
  ext x
  constructor
  · intro hx
    apply mem_iInter.mpr
    intro v
    exact ⟨x.property, notMem_avoidingUnion_of_mem_openSimplex K s.property.1 hx v.property⟩
  · intro hx
    obtain ⟨t, ht, hxt⟩ := exists_face_mem_openSimplex K x.property
    have hst : s.val ⊆ t := fun v hv =>
      vertex_mem_face_of_star ht hxt (mem_iInter.mp hx ⟨v, hv⟩)
    change x.val ∈ openSimplex s.val
    exact (d.mixed_maximal s ht hst).symm ▸ hxt

theorem edgeOpen_open (s : d.MixedEdge) : IsOpen (d.edgeOpen s) := by
  rw [d.edgeOpen_eq_stars s]
  exact isOpen_iInter_of_finite fun v => isOpen_preimage_openStar K v.val

theorem edgeOpen_disjoint : Pairwise fun s t : d.MixedEdge => Disjoint (d.edgeOpen s) (d.edgeOpen t) := by
  intro s t hst
  refine Set.disjoint_left.mpr ?_
  intro x hxs hxt
  have h₁ := face_subset_of_mem_openSimplex_of_mem_convexHull K s.property.1 t.property.1 hxs
    (openSimplex_subset_convexHull t.val hxt)
  have h₂ := face_subset_of_mem_openSimplex_of_mem_convexHull K t.property.1 s.property.1 hxt
    (openSimplex_subset_convexHull s.val hxs)
  exact hst (Subtype.ext (Finset.Subset.antisymm h₁ h₂))

theorem edgeOpen_simplyConnected (s : d.MixedEdge) : SimplyConnectedSpace (d.edgeOpen s) := by
  have hc : s.val.centroid ℝ id ∈ openSimplex s.val :=
    centroid_mem_openSimplex (K.nonempty_of_mem_faces s.property.1)
  letI : ContractibleSpace (openSimplex s.val) :=
    (convex_openSimplex s.val).contractibleSpace ⟨s.val.centroid ℝ id, hc⟩
  exact (preimageHomeomorph ((openSimplex_subset_convexHull s.val).trans
    (K.convexHull_subset_space s.property.1))).toHomotopyEquiv.simplyConnectedSpace

theorem overlap_eq_edges : d.vertexSide ∩ d.edgeSide = ⋃ s : d.MixedEdge, d.edgeOpen s := by
  ext x
  constructor
  · rintro ⟨hm, hxL⟩
    obtain ⟨s, hs, hxs⟩ := exists_face_mem_openSimplex K x.property
    have hxh := openSimplex_subset_convexHull s hxs
    change 0 < subcomplexBarycentricMass K L x.val at hm
    rw [subcomplexBarycentricMass_eq_sum_filter K L hs hxh] at hm
    obtain ⟨v, hvf, _⟩ := (Finset.sum_pos_iff_of_nonneg
      (fun v hv => weights_nonneg hxh (Finset.mem_filter.mp hv).1)).mp hm
    obtain ⟨hv, hvL⟩ := Finset.mem_filter.mp hvf
    obtain ⟨w, hw, hwL⟩ := d.exists_outside_vertex hs hxh hxL
    have hsL : s ∉ L.faces := fun h => hxL (L.convexHull_subset_space h hxh)
    have hdim := d.outside_dim s hs hsL
    have hvw : v ≠ w := fun h => hwL (h ▸ hvL)
    have hcard : s.card = 2 := by
      have htwo := Finset.one_lt_card.mpr ⟨v, hv, w, hw, hvw⟩
      omega
    exact mem_iUnion.mpr ⟨⟨s, hs, hcard, ⟨v, hv, hvL⟩, ⟨w, hw, hwL⟩⟩, hxs⟩
  · intro hx
    obtain ⟨s, hxs⟩ := mem_iUnion.mp hx
    have hxh := openSimplex_subset_convexHull s.val hxs
    refine ⟨?_, notMem_space_of_notMem_faces d.subcomplex s.property.1 (d.mixed_not_base s) hxs⟩
    change 0 < subcomplexBarycentricMass K L x.val
    rw [subcomplexBarycentricMass_eq_sum_filter K L s.property.1 hxh]
    obtain ⟨v, hv, hvL⟩ := s.property.2.2.1
    refine Finset.sum_pos' (fun w hw => weights_nonneg hxh (Finset.mem_filter.mp hw).1)
      ⟨v, Finset.mem_filter.mpr ⟨hv, hvL⟩, ?_⟩
    exact (mem_openSimplex_self_iff (K.indep s.property.1) hxh).mp hxs v hv

theorem overlap_pathQuotient_subsingleton (x y : ↑(d.vertexSide ∩ d.edgeSide)) :
    Subsingleton (Path.Homotopic.Quotient x y) := by
  have h : ∀ x y : ↑(⋃ s : d.MixedEdge, d.edgeOpen s),
      Subsingleton (Path.Homotopic.Quotient x y) :=
    subsingleton_pathHomotopicQuotient_iUnion_of_pairwise_disjoint d.edgeOpen d.edgeOpen_open
      d.edgeOpen_disjoint d.edgeOpen_simplyConnected
  rw [← d.overlap_eq_edges] at h
  exact h x y

end PairData

namespace NormalFormPair
variable {I : Type*} {P : I → Set E} {A : Set E} (d : FinitePLNetwork.NormalForm P A)

def base : Geometry.SimplicialComplex ℝ E :=
  subcomplexGeneratedBy d.complex {s | s.card ≤ 1 ∨ ∃ i, convexHull ℝ (s : Set E) ⊆ P i}

theorem base_faces {s : Finset E} : s ∈ (base d).faces ↔
    s ∈ d.complex.faces ∧ (s.card ≤ 1 ∨ ∃ i, convexHull ℝ (s : Set E) ⊆ P i) := by
  constructor
  · rintro ⟨t, ⟨ht, hp⟩, hst, hs⟩
    refine ⟨d.complex.down_closed ht hst hs, ?_⟩
    rcases hp with hsmall | ⟨i, hi⟩
    · exact Or.inl ((Finset.card_le_card hst).trans hsmall)
    · exact Or.inr ⟨i, (convexHull_mono (Finset.coe_subset.mpr hst)).trans hi⟩
  · rintro ⟨hs, hp⟩
    exact ⟨s, ⟨hs, hp⟩, Finset.Subset.rfl, d.complex.nonempty_of_mem_faces hs⟩

theorem base_subcomplex : (base d).faces ⊆ d.complex.faces :=
  subcomplexGeneratedBy_faces_subset _ _

theorem base_finite : (base d).faces.Finite := by
  letI : Finite d.complex.faces := d.finite_faces.to_subtype
  exact subcomplexGeneratedBy_faces_finite _ _

theorem all_vertices_base : d.complex.vertices ⊆ (base d).vertices := by
  intro v hv
  exact (base_faces d).mpr ⟨hv, Or.inl (by simp)⟩

theorem base_space : (base d).space = (⋃ i, P i) ∪ d.complex.vertices := by
  ext x
  constructor
  · intro hx
    obtain ⟨s, hs, hxs⟩ := (base d).mem_space_iff.mp hx
    obtain ⟨hsK, hsmall | ⟨i, hi⟩⟩ := (base_faces d).mp hs
    · have hcard : s.card = 1 := by
        have hpos := Finset.card_pos.mpr (d.complex.nonempty_of_mem_faces hsK)
        omega
      obtain ⟨v, rfl⟩ := Finset.card_eq_one.mp hcard
      have hxv : x = v := by
        simpa only [Finset.coe_singleton, convexHull_singleton, mem_singleton_iff] using hxs
      subst x
      exact Or.inr hsK
    · exact Or.inl (mem_iUnion.mpr ⟨i, hi hxs⟩)
  · rintro (hx | hx)
    · obtain ⟨i, hxi⟩ := mem_iUnion.mp hx
      obtain ⟨s, hs, hxs⟩ := (restrict d.complex (P i)).mem_space_iff.mp
        ((d.pieces i).symm.subset hxi)
      exact (base d).convexHull_subset_space
        ((base_faces d).mpr ⟨hs.1, Or.inr ⟨i, hs.2⟩⟩) hxs
    · exact (base d).convexHull_subset_space (all_vertices_base d hx)
        (subset_convexHull ℝ _ (by simp))

theorem outside_base_card {s : Finset E} (hs : s ∈ d.complex.faces)
    (hsB : s ∉ (base d).faces) : s.card = 2 := by
  have hnot : ¬ ∃ i, convexHull ℝ (s : Set E) ⊆ P i := fun h =>
    hsB ((base_faces d).mpr ⟨hs, Or.inr h⟩)
  have hdim := (d.face_alternative s hs).resolve_left hnot
  have hlarge : ¬ s.card ≤ 1 := fun h => hsB ((base_faces d).mpr ⟨hs, Or.inl h⟩)
  omega

/-- One actual barycentric subdivision turns the base into a full subcomplex
and leaves exactly one new outside vertex on each exterior original edge. -/
def data : PairData (barycentricSubdivision d.complex) (barycentricSubdivision (base d)) where
  subcomplex := barycentricSubdivision_faces_subset (base_subcomplex d)
  full := fun s hs hne => barycentricSubdivision_filter_mem (base_subcomplex d) hs hne
  outside_dim := by
    intro s hs hsB
    have hsK := hs
    obtain ⟨c, hc, hcne, hsc⟩ := hs
    obtain ⟨t, htc, htop⟩ := hc.exists_top hcne
    have htK := hc.mem_faces htc
    have htB : t ∉ (base d).faces := by
      intro htB
      have hcB : IsFlag (base d) c :=
        ⟨fun u hu => (base d).down_closed htB (htop u hu)
          (d.complex.nonempty_of_mem_faces (hc.mem_faces hu)), hc.2⟩
      exact hsB ⟨c, hcB, hcne, hsc⟩
    have hst : (s : Set E) ⊆ convexHull ℝ (t : Set E) := by
      rw [hsc]
      intro v hv
      obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hv
      exact convexHull_mono (Finset.coe_subset.mpr (htop u hu))
        (u.centroid_mem_convexHull (d.complex.nonempty_of_mem_faces (hc.mem_faces hu)))
    exact ((barycentricSubdivision d.complex).indep hsK).card_le_card_of_subset_affineSpan
      (hst.trans (convexHull_subset_affineSpan _)) |>.trans_eq (outside_base_card d htK htB)
  one_outside_vertex := by
    intro s hs v hv w hw hvB hwB
    obtain ⟨c, hc, hcne, rfl⟩ := hs
    obtain ⟨t, htc, rfl⟩ := Finset.mem_image.mp hv
    obtain ⟨u, huc, rfl⟩ := Finset.mem_image.mp hw
    have htB : t ∉ (base d).faces := fun h =>
      hvB (singleton_centroid_mem_barycentricSubdivision (base d) h)
    have huB : u ∉ (base d).faces := fun h =>
      hwB (singleton_centroid_mem_barycentricSubdivision (base d) h)
    have htcard := outside_base_card d (hc.mem_faces htc) htB
    have hucard := outside_base_card d (hc.mem_faces huc) huB
    have he : t = u := by
      rcases hc.subset_or_subset htc huc with htu | hut
      · exact Finset.eq_of_subset_of_card_le htu (by omega)
      · exact (Finset.eq_of_subset_of_card_le hut (by omega)).symm
    exact congrArg (fun r : Finset E => r.centroid ℝ id) he

theorem source_exact : (barycentricSubdivision d.complex).space = A :=
  (barycentricSubdivision_isSubdivision d.complex).space_eq.trans d.space_eq

theorem base_exact : (barycentricSubdivision (base d)).space = (⋃ i, P i) ∪ d.complex.vertices :=
  (barycentricSubdivision_isSubdivision (base d)).space_eq.trans (base_space d)

end NormalFormPair

end RauzyN4.FinitePLNetworkCover
