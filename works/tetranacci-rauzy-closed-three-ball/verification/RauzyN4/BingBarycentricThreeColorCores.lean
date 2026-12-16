import RauzyN4.BingBarycentricFaceColor
import DifferentialGeometry.Topology.PiecewiseLinear.Mesh
import DifferentialGeometry.Topology.PiecewiseLinear.SimplicialMap
import Mathlib.Tactic

/-!
Research candidate; native elaboration and foundation audit are pending.

A finite complex of dimension at most two has an actual compact cover
in three colors. For each original face s, the vertex function of its
barycenter in the barycentric subdivision is continuously extended by
the actual simplicial map. Its levels at least 1/3 give compact cores;
levels above 1/4 give relatively open neighborhoods. Equal-color open
neighborhoods are disjoint because equal-cardinality original faces
cannot occur in the same inclusion chain.

Every neighborhood lies in the union of the original closed vertex
stars of its indexing face. This explicit carrier bound allows a later
small-mesh or open-cover subdivision to control the entire core.
-/

noncomputable section
open Set Metric Topology
open DifferentialGeometry.Topology.PiecewiseLinear

namespace RauzyN4.BingBarycentricThreeColorCores

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2200000

/-- Produce the actual three-color compact core cover and relatively
open same-color disjoint neighborhoods from the finite two-complex. -/
theorem exists_three_color_compact_cores_subordinate_to_closed_stars
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E]
    (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces]
    (hcard : ∀ s ∈ K.faces, s.card ≤ 3) :
    ∃ (color : K.faces → Fin 3) (C O : K.faces → Set E),
      (∀ s, IsCompact (C s) ∧ C s ⊆ K.space ∧ C s ⊆ O s ∧
        IsOpen ((Subtype.val : K.space → E) ⁻¹' O s) ∧ O s ⊆ K.space ∧
        O s ⊆ ⋃ v ∈ s.val, closedStar K v) ∧
      K.space = ⋃ s, C s ∧
      ∀ s t, s ≠ t → color s = color t → Disjoint (O s) (O t) := by
  classical
  let R := barycentricSubdivision K
  have hR : IsSubdivision R K := barycentricSubdivision_isSubdivision K
  have hRspace : R.space = K.space := hR.space_eq
  have hRcard (s : Finset E) (hs : s ∈ R.faces) : s.card ≤ 3 :=
    card_le_of_mem_barycentricSubdivision_faces K (N := 2) hcard hs
  let color (s : K.faces) : Fin 3 :=
    ⟨s.val.card - 1, by have := hcard s.val s.property; omega⟩
  let lambda (s : K.faces) : E → ℝ :=
    simplicialMap R (fun v => if v = s.val.centroid ℝ id then 1 else 0)
  have hlambda (s : K.faces) : ContinuousOn (lambda s) K.space := by
    rw [← hRspace]
    exact (isPiecewiseAffineOn_simplicialMap R
      (fun v => if v = s.val.centroid ℝ id then (1 : ℝ) else 0)).continuousOn
  have hvalue (s : K.faces) {t : Finset E} (ht : t ∈ R.faces)
      {x : E} (hx : x ∈ convexHull ℝ (t : Set E)) :
      lambda s x = if s.val.centroid ℝ id ∈ t then
        weights t x (s.val.centroid ℝ id) else 0 := by
    dsimp only [lambda]
    rw [simplicialMap_eq_of_mem R _ ht hx]
    simp [smul_eq_mul, mul_ite]
  have hvertex (s : K.faces) {x : E} (hx : x ∈ K.space)
      (hpos : 0 < lambda s x) : s.val.centroid ℝ id ∈ carrierFace R x := by
    have hxR : x ∈ R.space := hRspace.symm.subset hx
    by_contra hnot
    rw [hvalue s (carrierFace_mem hxR) (mem_convexHull_carrierFace hxR), if_neg hnot] at hpos
    exact (lt_irrefl 0) hpos
  let C (s : K.faces) : Set E := K.space ∩ (lambda s) ⁻¹' Ici ((1 : ℝ) / 3)
  let O (s : K.faces) : Set E := K.space ∩ (lambda s) ⁻¹' Ioi ((1 : ℝ) / 4)
  have hKcompact : IsCompact K.space := (isPolyhedron_space K).isCompact
  have hC (s : K.faces) : IsCompact (C s) :=
    hKcompact.of_isClosed_subset
      ((hlambda s).preimage_isClosed_of_isClosed hKcompact.isClosed isClosed_Ici)
      inter_subset_left
  have hCO (s : K.faces) : C s ⊆ O s := by
    intro x hx
    exact ⟨hx.1, lt_of_lt_of_le (by norm_num : (1 : ℝ) / 4 < 1 / 3) hx.2⟩
  have hO (s : K.faces) : IsOpen ((Subtype.val : K.space → E) ⁻¹' O s) := by
    have heq : (Subtype.val : K.space → E) ⁻¹' O s =
        {x : K.space | (1 : ℝ) / 4 < lambda s x} := by
      ext x
      exact ⟨fun hx => hx.2, fun hx => ⟨x.property, hx⟩⟩
    rw [heq]
    exact isOpen_lt continuous_const (hlambda s).domRestrict
  have hcarrier (s : K.faces) : O s ⊆ ⋃ v ∈ s.val, closedStar K v := by
    intro x hx
    have hxR : x ∈ R.space := hRspace.symm.subset hx.1
    have hcentroid : s.val.centroid ℝ id ∈ carrierFace R x :=
      hvertex s hx.1 (lt_trans (by norm_num : (0 : ℝ) < 1 / 4) hx.2)
    obtain ⟨u, hu, htu⟩ := hR.exists_face_subset (carrierFace_mem hxR)
    have hscenter : s.val.centroid ℝ id ∈ convexHull ℝ (u : Set E) :=
      htu (subset_convexHull ℝ _ hcentroid)
    have hsu : s.val ⊆ u :=
      face_subset_of_mem_openSimplex_of_mem_convexHull K s.property hu
        (centroid_mem_openSimplex (K.nonempty_of_mem_faces s.property)) hscenter
    obtain ⟨v, hv⟩ := K.nonempty_of_mem_faces s.property
    refine mem_iUnion₂.mpr ⟨v, hv, ?_⟩
    exact mem_biUnion (s := {t ∈ K.faces | v ∈ convexHull ℝ (t : Set E)})
      (t := fun t => convexHull ℝ (t : Set E))
      ⟨hu, subset_convexHull ℝ _ (hsu hv)⟩ (htu (mem_convexHull_carrierFace hxR))
  have hcover : K.space = ⋃ s, C s := by
    apply Subset.antisymm
    · intro x hx
      have hxR : x ∈ R.space := hRspace.symm.subset hx
      let t := carrierFace R x
      have ht : t ∈ R.faces := carrierFace_mem hxR
      have hxt : x ∈ convexHull ℝ (t : Set E) := mem_convexHull_carrierFace hxR
      have hlarge : ∃ v ∈ t, (1 : ℝ) / 3 ≤ weights t x v := by
        by_contra hnot
        push_neg at hnot
        obtain ⟨v, hv⟩ := R.nonempty_of_mem_faces ht
        have hsum := Finset.sum_lt_sum (fun w hw => (hnot w hw).le) ⟨v, hv, hnot v hv⟩
        have hsumOne := sum_weights hxt
        have hcardReal : (t.card : ℝ) ≤ 3 := by exact_mod_cast hRcard t ht
        simp only [Finset.sum_const, nsmul_eq_mul] at hsum
        linarith
      obtain ⟨v, hv, hbig⟩ := hlarge
      obtain ⟨d, hd, _hne, htEq⟩ := ht
      have hvimage : v ∈ d.image (fun s : Finset E => s.centroid ℝ id) := by
        rw [← htEq]
        exact hv
      obtain ⟨s, hs, hcv⟩ := Finset.mem_image.mp hvimage
      let i : K.faces := ⟨s, hd.mem_faces hs⟩
      refine mem_iUnion.mpr ⟨i, hx, ?_⟩
      change (1 : ℝ) / 3 ≤ lambda i x
      rw [hvalue i (carrierFace_mem hxR) (mem_convexHull_carrierFace hxR)]
      have hsi : i.val.centroid ℝ id ∈ carrierFace R x := by
        change s.centroid ℝ id ∈ t
        rwa [hcv]
      rw [if_pos hsi]
      change (1 : ℝ) / 3 ≤ weights t x (s.centroid ℝ id)
      rwa [hcv]
    · intro x hx
      obtain ⟨s, hs⟩ := mem_iUnion.mp hx
      exact hs.1
  refine ⟨color, C, O, fun s => ⟨hC s, inter_subset_left, hCO s,
    hO s, inter_subset_left, hcarrier s⟩, hcover, ?_⟩
  intro s t hne hcolor
  apply disjoint_left.mpr
  intro x hxs hxt
  have hxR : x ∈ R.space := hRspace.symm.subset hxs.1
  have hsvertex := hvertex s hxs.1 (lt_trans (by norm_num : (0 : ℝ) < 1 / 4) hxs.2)
  have htvertex := hvertex t hxt.1 (lt_trans (by norm_num : (0 : ℝ) < 1 / 4) hxt.2)
  have hcardEq : s.val.card = t.val.card := by
    have heq := congrArg Fin.val hcolor
    change s.val.card - 1 = t.val.card - 1 at heq
    have hspos := Finset.card_pos.mpr (K.nonempty_of_mem_faces s.property)
    have htpos := Finset.card_pos.mpr (K.nonempty_of_mem_faces t.property)
    omega
  exact hne (Subtype.ext
    (BingBarycentricFaceColor.eq_of_same_card_centroids_mem_barycentric_face K
      s.property t.property (carrierFace_mem hxR) hsvertex htvertex hcardEq))

end RauzyN4.BingBarycentricThreeColorCores
