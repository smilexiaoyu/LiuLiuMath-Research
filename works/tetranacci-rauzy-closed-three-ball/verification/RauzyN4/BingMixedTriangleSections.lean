import RauzyN4.BingActualSphereSimplicialMap
import DifferentialGeometry.Topology.PiecewiseLinear.SimplexSection
import DifferentialGeometry.Topology.PiecewiseLinear.SimplicialFaceSeparation

noncomputable section

open Set
open scoped BigOperators
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear

namespace RauzyN4.BingMixedTriangleSections

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 3500000

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The affine parameter of the crossing, measured from the low endpoint. -/
def edgeParameter (A : E →ᵃ[ℝ] ℝ) (r : ℝ) (a b : E) : ℝ :=
  (r - A a) / (A b - A a)

def edgePoint (A : E →ᵃ[ℝ] ℝ) (r : ℝ) (a b : E) : E :=
  AffineMap.lineMap a b (edgeParameter A r a b)

theorem edgeParameter_pos_lt_one (A : E →ᵃ[ℝ] ℝ) {r : ℝ} {a b : E}
    (ha : A a < r) (hb : r < A b) :
    0 < edgeParameter A r a b ∧ edgeParameter A r a b < 1 := by
  have hd := sub_pos.mpr (ha.trans hb)
  refine ⟨div_pos (sub_pos.mpr ha) hd, (div_lt_iff₀ hd).mpr ?_⟩
  linarith

/-- The level, and both strict sides, are read along the actual source edge. -/
theorem edge_height_difference (A : E →ᵃ[ℝ] ℝ) {r : ℝ} {a b : E}
    (ha : A a < r) (hb : r < A b) (t : ℝ) :
    A (AffineMap.lineMap a b t) - r =
      (t - edgeParameter A r a b) * (A b - A a) := by
  have hd := sub_ne_zero.mpr (ha.trans hb).ne'
  rw [A.apply_lineMap, AffineMap.lineMap_apply_module]
  change (1 - t) * A a + t * A b - r =
    (t - (r - A a) / (A b - A a)) * (A b - A a)
  calc
    _ = t * (A b - A a) - (r - A a) := by ring
    _ = _ := by rw [sub_mul, div_mul_cancel₀ _ hd]

theorem edgePoint_mem_openSegment_and_level (A : E →ᵃ[ℝ] ℝ) {r : ℝ} {a b : E}
    (ha : A a < r) (hb : r < A b) :
    edgePoint A r a b ∈ openSegment ℝ a b ∧ A (edgePoint A r a b) = r := by
  have ht := edgeParameter_pos_lt_one A ha hb
  refine ⟨lineMap_mem_openSegment ℝ a b ht, ?_⟩
  have hh := edge_height_difference A ha hb (edgeParameter A r a b)
  apply sub_eq_zero.mp
  simpa only [edgePoint, sub_self, zero_mul] using hh

theorem edge_exact_section (A : E →ᵃ[ℝ] ℝ) {r : ℝ} {a b : E}
    (ha : A a < r) (hb : r < A b) :
    segment ℝ a b ∩ {x | A x = r} = {edgePoint A r a b} := by
  ext x
  constructor
  · rintro ⟨hx, hAx⟩
    obtain ⟨t, _, rfl⟩ := (segment_eq_image_lineMap ℝ a b).subset hx
    have h := edge_height_difference A ha hb t
    change A (AffineMap.lineMap a b t) = r at hAx
    rw [hAx, sub_self] at h
    have ht : t = edgeParameter A r a b :=
      sub_eq_zero.mp ((mul_eq_zero.mp h.symm).resolve_right (sub_ne_zero.mpr (ha.trans hb).ne'))
    simp only [Set.mem_singleton_iff, edgePoint, ht]
  · rintro rfl
    obtain ⟨hseg, hlev⟩ := edgePoint_mem_openSegment_and_level A ha hb
    exact ⟨openSegment_subset_segment ℝ a b hseg, hlev⟩

theorem edge_strict_sides_iff (A : E →ᵃ[ℝ] ℝ) {r : ℝ} {a b : E}
    (ha : A a < r) (hb : r < A b) (t : ℝ) :
    (A (AffineMap.lineMap a b t) < r ↔ t < edgeParameter A r a b) ∧
      (r < A (AffineMap.lineMap a b t) ↔ edgeParameter A r a b < t) := by
  have hd := sub_pos.mpr (ha.trans hb)
  have h := edge_height_difference A ha hb t
  constructor
  · rw [← sub_neg, h, mul_neg_iff]
    simp [hd, hd.not_gt]
  · rw [← sub_pos, h, mul_pos_iff]
    simp [hd, hd.not_gt]

section Triangle

variable [DecidableEq E]

/-- On a triangle with one low and two high vertices, the whole level section
is exactly the closed segment joining the two crossing points. -/
theorem affine_triangle_exact_section (A : E →ᵃ[ℝ] ℝ) {r : ℝ} {a b c : E}
    (ha : A a < r) (hb : r < A b) (hc : r < A c) (hbc : b ≠ c) :
    convexHull ℝ (({a, b, c} : Finset E) : Set E) ∩ {x | A x = r} =
      segment ℝ (edgePoint A r a b) (edgePoint A r a c) := by
  have hab : a ≠ b := fun h => (ha.trans hb).ne (congrArg A h)
  have hac : a ≠ c := fun h => (ha.trans hc).ne (congrArg A h)
  have haT : a ∉ ({b, c} : Finset E) := by simp [hab, hac]
  have haB := sub_pos.mpr (ha.trans hb)
  have haC := sub_pos.mpr (ha.trans hc)
  have hR := sub_pos.mpr ha
  let p := edgePoint A r a b
  let q := edgePoint A r a c
  have hT : Convex ℝ (convexHull ℝ (({a, b, c} : Finset E) : Set E) ∩ {x | A x = r}) := by
    apply (convex_convexHull ℝ _).inter
    exact (convex_singleton r).affine_preimage A
  have hp : p ∈ convexHull ℝ (({a, b, c} : Finset E) : Set E) ∩ {x | A x = r} := by
    obtain ⟨hm, hr⟩ := edgePoint_mem_openSegment_and_level A ha hb
    refine ⟨?_, hr⟩
    have hbT : ({a, b} : Finset E) ⊆ {a, b, c} := by simp [Finset.insert_subset_iff]
    apply convexHull_mono (Finset.coe_subset.mpr hbT)
    rw [Finset.coe_pair, convexHull_pair]
    exact openSegment_subset_segment ℝ a b hm
  have hq : q ∈ convexHull ℝ (({a, b, c} : Finset E) : Set E) ∩ {x | A x = r} := by
    obtain ⟨hm, hr⟩ := edgePoint_mem_openSegment_and_level A ha hc
    refine ⟨?_, hr⟩
    have hcT : ({a, c} : Finset E) ⊆ {a, b, c} := by simp [Finset.insert_subset_iff]
    apply convexHull_mono (Finset.coe_subset.mpr hcT)
    rw [Finset.coe_pair, convexHull_pair]
    exact openSegment_subset_segment ℝ a c hm
  refine Subset.antisymm ?_ (hT.segment_subset hp hq)
  rintro x ⟨hx, hxr⟩
  change A x = r at hxr
  obtain ⟨w, hw0, hw1, hwx⟩ := mem_convexHull_iff_exists_weights.mp hx
  have hwA := affineMap_apply_sum_smul A hw1
  rw [hwx, hxr] at hwA
  rw [Finset.sum_insert haT, Finset.sum_pair hbc] at hw1 hwx hwA
  have hnum : w b * (A b - A a) + w c * (A c - A a) = r - A a := by
    calc
      _ = (w a * A a + (w b * A b + w c * A c)) -
          (w a + (w b + w c)) * A a := by ring
      _ = r - A a := by
        have hwA' : r = w a * A a + (w b * A b + w c * A c) := hwA
        rw [← hwA', hw1, one_mul]
  let α := w b * (A b - A a) / (r - A a)
  let β := w c * (A c - A a) / (r - A a)
  have hα : 0 ≤ α :=
    div_nonneg (mul_nonneg (hw0 b (by simp)) haB.le) hR.le
  have hβ : 0 ≤ β :=
    div_nonneg (mul_nonneg (hw0 c (by simp)) haC.le) hR.le
  have hab1 : α + β = 1 := by
    dsimp [α, β]
    rw [← add_div, hnum, div_self hR.ne']
  have hbp : α * edgeParameter A r a b = w b := by
    dsimp [α, edgeParameter]
    field_simp [haB.ne', hR.ne']
  have hcq : β * edgeParameter A r a c = w c := by
    dsimp [β, edgeParameter]
    field_simp [haC.ne', hR.ne']
  have hap : α * (1 - edgeParameter A r a b) + β * (1 - edgeParameter A r a c) = w a := by
    rw [mul_sub, mul_sub, mul_one, mul_one, hbp, hcq]
    linarith
  refine ⟨α, β, hα, hβ, hab1, ?_⟩
  calc
    α • edgePoint A r a b + β • edgePoint A r a c =
        (α * (1 - edgeParameter A r a b) + β * (1 - edgeParameter A r a c)) • a +
          (α * edgeParameter A r a b) • b + (β * edgeParameter A r a c) • c := by
      simp only [edgePoint, AffineMap.lineMap_apply_module, smul_add, smul_smul, add_smul]
      abel
    _ = x := by rw [hap, hbp, hcq, add_assoc, hwx]

/-- In a genuine source triangle the two edge endpoints of the section are distinct. -/
theorem triangle_edgePoints_ne (K : Geometry.SimplicialComplex ℝ E)
    {a b c : E} (hT : ({a, b, c} : Finset E) ∈ K.faces) (hbc : b ≠ c)
    (A : E →ᵃ[ℝ] ℝ) {r : ℝ} (ha : A a < r) (hb : r < A b) (hc : r < A c) :
    edgePoint A r a b ≠ edgePoint A r a c := by
  have hab : a ≠ b := fun h => (ha.trans hb).ne (congrArg A h)
  have habT : ({a, b} : Finset E) ∈ K.faces :=
    K.down_closed hT (by simp [Finset.insert_subset_iff]) (by simp)
  have hacT : ({a, c} : Finset E) ∈ K.faces :=
    K.down_closed hT (by simp [Finset.insert_subset_iff]) (by simp)
  have hp := (edgePoint_mem_openSegment_and_level A ha hb).1
  have hq := (edgePoint_mem_openSegment_and_level A ha hc).1
  rw [← openSimplex_pair_eq_openSegment hab] at hp
  intro h
  have hq' : edgePoint A r a b ∈ convexHull ℝ (({a, c} : Finset E) : Set E) := by
    rw [h, Finset.coe_pair, convexHull_pair]
    exact openSegment_subset_segment ℝ a c hq
  have hh := face_subset_of_mem_openSimplex_of_mem_convexHull K habT hacT hp hq'
    (Finset.mem_insert_of_mem (Finset.mem_singleton_self b))
  simp only [Finset.mem_insert, Finset.mem_singleton, hab.symm, hbc, or_self] at hh

end Triangle

theorem linear_simplicial_height_eq {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (K : Geometry.SimplicialComplex ℝ E) (φ : E → F) (ℓ : F →ₗ[ℝ] ℝ) (x : E) :
    ℓ (simplicialMap K φ x) = simplicialMap K (fun v => ℓ (φ v)) x := by
  simp only [simplicialMap, map_sum, map_smul]

/-- Every mixed triangle of a scalar vertex labelling, with no vertex on
the level, is cut in the full segment joining two different, interior
crossing points. Both crossings are exact on the two incident edges of the
unique vertex of the minority sign. -/
theorem mixed_simplicial_triangle_section [FiniteDimensional ℝ E] [DecidableEq E]
    (K : Geometry.SimplicialComplex ℝ E) (h : E → ℝ) {s : Finset E} (hs : s ∈ K.faces)
    (hsize : s.card = 3) {r : ℝ} (havoid : ∀ v ∈ s, h v ≠ r)
    (hbelow : ∃ a ∈ s, h a < r) (habove : ∃ b ∈ s, r < h b) :
    ∃ a b c p q : E, s = {a, b, c} ∧
      ((h a < r ∧ r < h b ∧ r < h c) ∨ (r < h a ∧ h b < r ∧ h c < r)) ∧
      p ≠ q ∧ p ∈ openSegment ℝ a b ∧ q ∈ openSegment ℝ a c ∧
      convexHull ℝ (s : Set E) ∩ {x | simplicialMap K h x = r} = segment ℝ p q ∧
      segment ℝ a b ∩ {x | simplicialMap K h x = r} = {p} ∧
      segment ℝ a c ∩ {x | simplicialMap K h x = r} = {q} := by
  obtain ⟨a, ha, haL⟩ := hbelow
  obtain ⟨b, hb, hbH⟩ := habove
  have hab : a ≠ b := fun he => (haL.trans hbH).ne (congrArg h he)
  have hsub : ({a, b} : Finset E) ⊆ s := by simp [Finset.insert_subset_iff, ha, hb]
  have hc1 : (s \ {a, b}).card = 1 := by
    rw [Finset.card_sdiff_of_subset hsub, hsize, Finset.card_pair hab]
  obtain ⟨c, hce⟩ := Finset.card_eq_one.mp hc1
  have hcs : c ∈ s \ {a, b} := hce.symm ▸ Finset.mem_singleton_self c
  obtain ⟨hcs, hcnot⟩ := Finset.mem_sdiff.mp hcs
  have hac : a ≠ c := fun he => hcnot (by rw [← he]; simp)
  have hbc : b ≠ c := fun he => hcnot (by rw [← he]; simp)
  have htrip : ({a, b, c} : Finset E) ⊆ s := by simp [Finset.insert_subset_iff, ha, hb, hcs]
  have haBC : a ∉ ({b, c} : Finset E) := by simp [hab, hac]
  have hcard : ({a, b, c} : Finset E).card = 3 := by
    rw [Finset.card_insert_of_notMem haBC, Finset.card_pair hbc]
  have heq : s = {a, b, c} := (Finset.eq_of_subset_of_card_le htrip (hsize.trans hcard.symm).le).symm
  obtain ⟨B, hB⟩ := exists_affineMap_eqOn_simplicialMap K h hs
  have hBv (v : E) (hv : v ∈ s) : B v = h v := by
    have hvK := K.down_closed hs (Finset.singleton_subset_iff.mpr hv) (Finset.singleton_nonempty v)
    exact (hB (subset_convexHull ℝ _ hv)).symm.trans (simplicialMap_vertex K h hvK)
  have replace (S : Set E) (hS : S ⊆ convexHull ℝ (s : Set E)) :
      S ∩ {x | simplicialMap K h x = r} = S ∩ {x | B x = r} := by
    ext x
    constructor
    · rintro ⟨hx, ht⟩
      exact ⟨hx, (hB (hS hx)).symm.trans ht⟩
    · rintro ⟨hx, ht⟩
      exact ⟨hx, (hB (hS hx)).trans ht⟩
  have segment_sub (u v : E) (hu : u ∈ s) (hv : v ∈ s) :
      segment ℝ u v ⊆ convexHull ℝ (s : Set E) :=
    (convex_convexHull ℝ _).segment_subset (subset_convexHull ℝ _ hu) (subset_convexHull ℝ _ hv)
  have haB : B a < r := (hBv a ha).symm ▸ haL
  have hbB : r < B b := (hBv b hb).symm ▸ hbH
  rcases lt_or_gt_of_ne (havoid c hcs) with hcL | hcH
  · have horder : s = {b, a, c} := heq.trans (by rw [Finset.insert_comm])
    have hB₁ : (-B) b < -r := by
      change -B b < -r
      linarith
    have hB₂ : -r < (-B) a := by
      change -r < -B a
      linarith
    have hcB : B c < r := (hBv c hcs).symm ▸ hcL
    have hB₃ : -r < (-B) c := by
      change -r < -B c
      linarith
    let p := edgePoint (-B) (-r) b a
    let q := edgePoint (-B) (-r) b c
    have hneg : {x | B x = r} = {x | (-B) x = -r} := by
      ext x
      change B x = r ↔ -B x = -r
      simp
    refine ⟨b, a, c, p, q, horder, Or.inr ⟨hbH, haL, hcL⟩,
      triangle_edgePoints_ne K (horder ▸ hs) hac (-B) hB₁ hB₂ hB₃,
      (edgePoint_mem_openSegment_and_level (-B) hB₁ hB₂).1,
      (edgePoint_mem_openSegment_and_level (-B) hB₁ hB₃).1, ?_, ?_, ?_⟩
    · rw [replace _ subset_rfl, horder, hneg]
      exact affine_triangle_exact_section (-B) hB₁ hB₂ hB₃ hac
    · rw [replace _ (segment_sub b a hb ha), hneg]
      exact edge_exact_section (-B) hB₁ hB₂
    · rw [replace _ (segment_sub b c hb hcs), hneg]
      exact edge_exact_section (-B) hB₁ hB₃
  · have hcB : r < B c := (hBv c hcs).symm ▸ hcH
    let p := edgePoint B r a b
    let q := edgePoint B r a c
    refine ⟨a, b, c, p, q, heq, Or.inl ⟨haL, hbH, hcH⟩,
      triangle_edgePoints_ne K (heq ▸ hs) hbc B haB hbB hcB,
      (edgePoint_mem_openSegment_and_level B haB hbB).1,
      (edgePoint_mem_openSegment_and_level B haB hcB).1, ?_, ?_, ?_⟩
    · rw [replace _ subset_rfl, heq]
      exact affine_triangle_exact_section B haB hbB hcB hbc
    · rw [replace _ (segment_sub a b ha hb)]
      exact edge_exact_section B haB hbB
    · rw [replace _ (segment_sub a c ha hcs)]
      exact edge_exact_section B haB hcB

section SourceComplex

variable [FiniteDimensional ℝ E]

/-- In a closed triangulated PL surface there are exactly two incident triangles
at an edge. The set displayed is precisely their two opposite vertices. -/
theorem two_edge_cofaces [dE : DecidableEq E] (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces]
    (hK : IsCombinatorialManifold 2 K) {u : Finset E} (hu : u ∈ K.faces) (hcard : u.card = 2) :
    ∃ a b, a ≠ b ∧
      {v | v ∉ u ∧ insert v u ∈ K.faces} = ({a, b} : Set E) ∧
      ∀ v ∉ u, (insert v u).card = 3 := by
  cases Subsingleton.elim dE (Classical.decEq E)
  classical
  obtain ⟨a, b, hab, hs⟩ := hK.codimension_one_cofaces K hu hcard
  exact ⟨a, b, hab, hs, fun v hv => by rw [Finset.card_insert_of_notMem hv, hcard]⟩

/-- Both incident triangles of an opposite-sign edge are cut in genuine
one-dimensional PL balls, and their entire intersection is exactly the
single crossing point of the shared edge. -/
theorem two_sections_at_crossed_edge (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces]
    (hK : IsCombinatorialManifold 2 K) {a b : E} [DecidableEq E]
    (he : ({a, b} : Finset E) ∈ K.faces) (ℓ : E →ᵃ[ℝ] ℝ) {r : ℝ}
    (ha : ℓ a < r) (hb : r < ℓ b) :
    ∃ c d, c ≠ d ∧
      {v | v ∉ ({a, b} : Finset E) ∧ insert v {a, b} ∈ K.faces} = ({c, d} : Set E) ∧
      let P := convexHull ℝ (({c, a, b} : Finset E) : Set E) ∩ {x | ℓ x = r}
      let Q := convexHull ℝ (({d, a, b} : Finset E) : Set E) ∩ {x | ℓ x = r}
      IsPLBall 1 P ∧ IsPLBall 1 Q ∧ P ∩ Q = {edgePoint ℓ r a b} := by
  have hab : a ≠ b := fun h => (ha.trans hb).ne (congrArg ℓ h)
  have hcard : ({a, b} : Finset E).card = 2 := Finset.card_pair hab
  obtain ⟨c, d, hcd, hs, hsize⟩ := two_edge_cofaces K hK he hcard
  have hc : c ∉ ({a, b} : Finset E) ∧ ({c, a, b} : Finset E) ∈ K.faces :=
    hs.symm.subset (by simp)
  have hd : d ∉ ({a, b} : Finset E) ∧ ({d, a, b} : Finset E) ∈ K.faces :=
    hs.symm.subset (by simp)
  refine ⟨c, d, hcd, hs, ?_⟩
  dsimp only
  have hball {v : E} (hv : v ∉ ({a, b} : Finset E)) (ht : ({v, a, b} : Finset E) ∈ K.faces) :
      IsPLBall 1 (convexHull ℝ (({v, a, b} : Finset E) : Set E) ∩ {x | ℓ x = r}) := by
    apply isPLBall_convexHull_inter_fiber_of_affineIndependent _ (K.indep ht) (hsize v hv) ℓ
    · exact ⟨a, by simp, ha⟩
    · exact ⟨b, by simp, hb⟩
  refine ⟨hball hc.1 hc.2, hball hd.1 hd.2, ?_⟩
  have hinter : ({c, a, b} : Finset E) ∩ {d, a, b} = {a, b} := by
    ext v
    constructor
    · intro hv
      obtain ⟨hvc, hvd⟩ := Finset.mem_inter.mp hv
      rcases Finset.mem_insert.mp hvc with hvc | hv
      · rcases Finset.mem_insert.mp hvd with hvd | hv
        · exact (hcd (hvc.symm.trans hvd)).elim
        · exact hv
      · exact hv
    · intro hv
      exact Finset.mem_inter.mpr ⟨Finset.mem_insert_of_mem hv, Finset.mem_insert_of_mem hv⟩
  have hh := K.convexHull_inter_convexHull hc.2 hd.2
  rw [← Finset.coe_inter, hinter, Finset.coe_pair, convexHull_pair] at hh
  calc
    _ = (convexHull ℝ (({c, a, b} : Finset E) : Set E) ∩
        convexHull ℝ (({d, a, b} : Finset E) : Set E)) ∩ {x | ℓ x = r} := by
      ext x
      exact ⟨fun h => ⟨⟨h.1.1, h.2.1⟩, h.1.2⟩,
        fun h => ⟨⟨h.1.1, h.2⟩, ⟨h.1.2, h.2⟩⟩⟩
    _ = _ := by rw [hh, edge_exact_section ℓ ha hb]

end SourceComplex

private theorem approach_along_lineMap (A : E →ᵃ[ℝ] ℝ) {C : Set E} (hC : Convex ℝ C)
    {x v : E} (hx : x ∈ C) (hv : v ∈ C) {r : ℝ} (hlevel : A x = r)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ y ∈ C, dist x y < ε ∧ ∃ t > 0, A y - r = t * (A v - r) := by
  have hcont : ContinuousAt (fun t : ℝ => AffineMap.lineMap x v t) 0 := by
    apply Continuous.continuousAt
    simp only [AffineMap.lineMap_apply_module']
    fun_prop
  obtain ⟨d, hd, hnear⟩ := Metric.continuousAt_iff.mp hcont ε hε
  let t := min (d / 2) (1 / 2 : ℝ)
  have ht : 0 < t := lt_min (half_pos hd) (by norm_num)
  have ht1 : t ≤ 1 := (min_le_right _ _).trans (by norm_num)
  have htd : dist t (0 : ℝ) < d := by
    rw [dist_zero_right, Real.norm_of_nonneg ht.le]
    exact (min_le_left _ _).trans_lt (half_lt_self hd)
  have hdist : dist (AffineMap.lineMap x v t) x < ε := by simpa using hnear htd
  refine ⟨AffineMap.lineMap x v t, hC.lineMap_mem hx hv ⟨ht.le, ht1⟩,
    (dist_comm _ _).trans_lt hdist, t, ht, ?_⟩
  rw [A.apply_lineMap, AffineMap.lineMap_apply_module, hlevel]
  change (1 - t) * r + t * A v - r = t * (A v - r)
  ring

section ActualStage

open BingActualSphereSimplicialMap BingOriginalSphereRetraction BingR148PullbackFaces
  BingOriginalFineSideFaces
open scoped ContinuousMap

/-- Every level point of the actual simplicial map, at a level missing all
vertex labels, is approached inside the physical source sphere from both
strict height sides. The approaching points remain in the same closed face. -/
theorem level_in_both_closures {δ : ℝ} {s : Stage δ} {A : AdjacentFaces}
    {g : C(s.P.space, S2)} (D : Approximation s A g) (ℓ : SourceSpace →ₗ[ℝ] ℝ) (r : ℝ)
    (hr : ∀ v ∈ D.R.vertices, ℓ (D.φ v) ≠ r)
    (x : s.P.space) (hx : ℓ (D.Q x).val = r) :
    x ∈ closure {y : s.P.space | ℓ (D.Q y).val < r} ∧
      x ∈ closure {y : s.P.space | r < ℓ (D.Q y).val} := by
  have hxR : x.val ∈ D.R.space := D.subdivision.space_eq.symm ▸ x.property
  obtain ⟨u, hu, hxu⟩ := D.R.mem_space_iff.mp hxR
  obtain ⟨B, hB⟩ := exists_affineMap_eqOn_simplicialMap D.R D.φ hu
  let H := ℓ.toAffineMap.comp B
  have heq (y : s.P.space) (hy : y.val ∈ convexHull ℝ (u : Set BingOriginalSphereRetraction.E)) :
      ℓ (D.Q y).val = H y.val := by
    change ℓ (simplicialMap D.R D.φ y.val) = ℓ (B y.val)
    rw [hB hy]
  have Hx : H x.val = r := (heq x hxu).symm.trans hx
  have havoid (v : BingOriginalSphereRetraction.E) (hv : v ∈ u) : H v ≠ r := by
    have hvR : ({v} : Finset BingOriginalSphereRetraction.E) ∈ D.R.faces :=
      D.R.down_closed hu (Finset.singleton_subset_iff.mpr hv) (Finset.singleton_nonempty v)
    change ℓ (B v) ≠ r
    rw [← hB (subset_convexHull ℝ _ hv), simplicialMap_vertex D.R D.φ hvR]
    exact hr v hvR
  obtain ⟨⟨a, ha, hlow⟩, ⟨b, hb, hhigh⟩⟩ :=
    exists_lt_and_gt_of_mem_convexHull_fiber u H havoid ⟨x.val, hxu, Hx⟩
  have near (v : BingOriginalSphereRetraction.E) (hv : v ∈ u) (ε : ℝ) (hε : 0 < ε) :
      ∃ y : s.P.space, dist x y < ε ∧ ∃ t > 0, ℓ (D.Q y).val - r = t * (H v - r) := by
    obtain ⟨y, hy, hd, t, ht, he⟩ := approach_along_lineMap H (convex_convexHull ℝ _) hxu
      (subset_convexHull ℝ _ hv) Hx hε
    have hyR : y ∈ D.R.space := D.R.convexHull_subset_space hu hy
    let z : s.P.space := ⟨y, D.subdivision.space_eq ▸ hyR⟩
    exact ⟨z, hd, t, ht, (congrArg (fun w : ℝ => w - r) (heq z hy)).trans he⟩
  constructor
  · apply Metric.mem_closure_iff.mpr
    intro ε hε
    obtain ⟨y, hy, t, ht, he⟩ := near a ha ε hε
    refine ⟨y, ?_, hy⟩
    change ℓ (D.Q y).val < r
    apply sub_neg.mp
    rw [he]
    exact mul_neg_of_pos_of_neg ht (sub_neg.mpr hlow)
  · apply Metric.mem_closure_iff.mpr
    intro ε hε
    obtain ⟨y, hy, t, ht, he⟩ := near b hb ε hε
    refine ⟨y, ?_, hy⟩
    change r < ℓ (D.Q y).val
    apply sub_pos.mp
    rw [he]
    exact mul_pos ht (sub_pos.mpr hhigh)

end ActualStage

end RauzyN4.BingMixedTriangleSections
