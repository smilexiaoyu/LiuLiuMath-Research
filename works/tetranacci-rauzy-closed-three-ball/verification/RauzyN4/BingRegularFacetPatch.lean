import DifferentialGeometry.Topology.PiecewiseLinear.Mesh
import DifferentialGeometry.Topology.PiecewiseLinear.LinkDimension
import DifferentialGeometry.Topology.PiecewiseLinear.SimplexBoundary
import Mathlib.Analysis.Convex.Intrinsic

open Set Metric Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]

private theorem exists_openSimplex_intrinsicInterior
    {t : Finset E} (htne : t.Nonempty) :
    ∃ p : E, p ∈ openSimplex t ∧
      p ∈ intrinsicInterior ℝ (convexHull ℝ (t : Set E)) := by
  let C : Set E := convexHull ℝ (t : Set E)
  have hCne : C.Nonempty := by
    refine ⟨t.centroid ℝ id, ?_⟩
    exact openSimplex_subset_convexHull t (centroid_mem_openSimplex htne)
  obtain ⟨q, hq⟩ :=
    Set.Nonempty.intrinsicInterior (s := C) (convex_convexHull ℝ _) hCne
  obtain ⟨qA, hqA, rfl⟩ := mem_intrinsicInterior.mp hq
  obtain ⟨O, hO, hOeq⟩ :=
    Topology.IsInducing.subtypeVal.isOpen_iff.mp
      (isOpen_interior :
        IsOpen (interior ((↑) ⁻¹' C : Set (affineSpan ℝ C))))
  have hqO : (qA : E) ∈ O := by
    exact hOeq.ge hqA
  have hqC' : qA ∈ ((↑) ⁻¹' C : Set (affineSpan ℝ C)) := interior_subset hqA
  have hqC : (qA : E) ∈ C := hqC'
  obtain ⟨p, hpO, hpt⟩ :=
    mem_closure_iff.mp
      (convexHull_subset_closure_openSimplex htne hqC) O hO hqO
  let pA : affineSpan ℝ C :=
    ⟨p, subset_affineSpan ℝ C (openSimplex_subset_convexHull _ hpt)⟩
  have hpAint : pA ∈ interior ((↑) ⁻¹' C : Set (affineSpan ℝ C)) := by
    exact hOeq.le (show pA ∈ ((↑) ⁻¹' O : Set (affineSpan ℝ C)) from hpO)
  refine ⟨p, hpt, ?_⟩
  exact mem_intrinsicInterior.mpr ⟨pA, hpAint, rfl⟩

/-
For every positive requested precision and every ambient neighbourhood of a
point of a finite PL 2-sphere, barycentric refinement supplies a genuine
three-vertex face whose relative interior point and whole closed triangle are
inside that neighbourhood.  The `W` equality is the local flat-germ
certificate: near `p`, the sphere is exactly this triangle, hence is contained
in its two-dimensional affine span.
-/
theorem exists_small_regular_facet
    (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces]
    (hK : IsPLSphere 2 K.space) {x : E} (hx : x ∈ K.space)
    {δ : ℝ} (hδ : 0 < δ) {U : Set E} (hU : U ∈ 𝓝 x) :
    ∃ R : Geometry.SimplicialComplex ℝ E, IsSubdivision R K ∧ R.faces.Finite ∧
      (∀ s ∈ R.faces, diam (convexHull ℝ (s : Set E)) < δ) ∧
      ∃ t : Finset E, ∃ p : E, ∃ W : Set E,
        t ∈ R.faces ∧ t.card = 3 ∧
          AffineIndependent ℝ ((↑) : t → E) ∧ p ∈ openSimplex t ∧ p ∈ U ∧
          convexHull ℝ (t : Set E) ⊆ U ∧ IsOpen W ∧ p ∈ W ∧
          W ∩ K.space = W ∩ convexHull ℝ (t : Set E) ∧
          Module.finrank ℝ (affineSpan ℝ (t : Set E)).direction = 2 := by
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hU
  let η : ℝ := min δ ε
  have hη : 0 < η := lt_min hδ hε
  have hcard : ∀ s ∈ K.faces, s.card ≤ 2 + 1 := by
    intro s hs
    simpa using (card_le_of_isPLSphere K hK hs)
  obtain ⟨R, hR, hRfin, -, hdiam⟩ := exists_isSubdivision_diam_lt K hcard hη
  let _ : Finite R.faces := hRfin.to_subtype
  have hRsphere : IsPLSphere 2 R.space := hR.space_eq.symm ▸ hK
  have hxR : x ∈ R.space := hR.space_eq.symm ▸ hx
  obtain ⟨s, hs, hxs⟩ := exists_face_mem_openSimplex R hxR
  obtain ⟨t, ht, hst, htcard⟩ :=
    exists_face_superset_card_eq_of_isPLSphere R hRsphere hs
  let p : E := t.centroid ℝ id
  have hp : p ∈ openSimplex t :=
    centroid_mem_openSimplex (R.nonempty_of_mem_faces ht)
  have hxt : x ∈ convexHull ℝ (t : Set E) :=
    convexHull_mono (Finset.coe_subset.mpr hst)
      (openSimplex_subset_convexHull s hxs)
  have hpt : p ∈ convexHull ℝ (t : Set E) := openSimplex_subset_convexHull t hp
  have hbd : Bornology.IsBounded (convexHull ℝ (t : Set E)) :=
    (t.finite_toSet.isCompact_convexHull ℝ).isBounded
  have hpx : dist p x ≤ diam (convexHull ℝ (t : Set E)) :=
    dist_le_diam_of_mem hbd hpt hxt
  have hpU : p ∈ U := hball (Metric.mem_ball.mpr (hpx.trans_lt
    ((hdiam t ht).trans_le (min_le_right δ ε))))
  have htriU : convexHull ℝ (t : Set E) ⊆ U := by
    intro y hy
    have hyx : dist y x ≤ diam (convexHull ℝ (t : Set E)) :=
      dist_le_diam_of_mem hbd hy hxt
    exact hball (Metric.mem_ball.mpr (hyx.trans_lt
      ((hdiam t ht).trans_le (min_le_right δ ε))))
  have hstar : closedStar R p = convexHull ℝ (t : Set E) := by
    apply Subset.antisymm
    · intro y hy
      obtain ⟨u, ⟨hu, hpu⟩, hyu⟩ := mem_iUnion₂.mp hy
      have htu : t ⊆ u :=
        face_subset_of_mem_openSimplex_of_mem_convexHull R ht hu hp hpu
      have hucard : u.card ≤ t.card := by
        calc
          u.card ≤ 2 + 1 := by simpa using (card_le_of_isPLSphere R hRsphere hu)
          _ = t.card := by omega
      have htu' : t = u := Finset.eq_of_subset_of_card_le htu hucard
      simpa [htu'] using hyu
    · intro y hy
      exact mem_iUnion₂.mpr ⟨t, ⟨ht, hpt⟩, hy⟩
  obtain ⟨W, hW, hpW, hWsub⟩ := mem_nhdsWithin.mp (closedStar_mem_nhdsWithin R p)
  have hW_eq : W ∩ K.space = W ∩ convexHull ℝ (t : Set E) := by
    apply Subset.antisymm
    · rintro y ⟨hyW, hyK⟩
      have hyR : y ∈ R.space := hR.space_eq.symm ▸ hyK
      have hyStar : y ∈ closedStar R p := hWsub ⟨hyW, hyR⟩
      exact ⟨hyW, hstar ▸ hyStar⟩
    · rintro y ⟨hyW, hyT⟩
      exact ⟨hyW, hR.space_eq ▸ R.convexHull_subset_space ht hyT⟩
  have hdim : Module.finrank ℝ (affineSpan ℝ (t : Set E)).direction = 2 := by
    rw [direction_affineSpan]
    have h := (R.indep ht).finrank_vectorSpan (n := 2) (by simp [htcard])
    have hrg : Set.range ((↑) : t → E) = (t : Set E) := by
      ext z
      constructor
      · rintro ⟨v, rfl⟩
        exact v.property
      · intro hz
        exact ⟨⟨z, hz⟩, rfl⟩
    rw [hrg] at h
    exact h
  refine ⟨R, hR, hRfin, ?_, t, p, W, ht, htcard, R.indep ht, hp, hpU, htriU,
    hW, hpW, hW_eq, hdim⟩
  intro q hq
  exact (hdiam q hq).trans_le (min_le_left δ ε)

theorem exists_regular_flat_point_of_isPLSphere
    {T : Set E} (hT : IsPLSphere 2 T) {x : E} (hx : x ∈ T)
    {U : Set E} (hU : U ∈ 𝓝 x) :
    ∃ y ∈ U, ∃ V : Submodule ℝ E, Module.finrank ℝ V = 2 ∧
      ∃ W ∈ 𝓝 y, ∀ z ∈ W, z ∈ T ↔ z - y ∈ V := by
  obtain ⟨K, hKfin, hKT⟩ := hT.isPolyhedron.exists_simplicialComplex
  let _ : Finite K.faces := hKfin.to_subtype
  have hK : IsPLSphere 2 K.space := hKT.symm ▸ hT
  have hxK : x ∈ K.space := hKT.symm ▸ hx
  obtain ⟨R, hR, hRfin, hdiam, t, p₀, W₀, ht, htcard, htind, hp₀,
      hp₀U, htriU, hW₀, hp₀W₀, hW₀eq, hdim⟩ :=
    exists_small_regular_facet K hK hxK (δ := 1) zero_lt_one hU
  let _ : Finite R.faces := hRfin.to_subtype
  have hRsphere : IsPLSphere 2 R.space := hR.space_eq.symm ▸ hK
  let C : Set E := convexHull ℝ (t : Set E)
  obtain ⟨p, hp, hpint⟩ :=
    exists_openSimplex_intrinsicInterior (t := t) (R.nonempty_of_mem_faces ht)
  have hpU : p ∈ U := htriU (show p ∈ convexHull ℝ (t : Set E) from
    openSimplex_subset_convexHull t hp)
  have hstar : closedStar R p = C := by
    apply Subset.antisymm
    · intro y hy
      obtain ⟨u, ⟨hu, hpu⟩, hyu⟩ := mem_iUnion₂.mp hy
      have htu : t ⊆ u :=
        face_subset_of_mem_openSimplex_of_mem_convexHull R ht hu hp hpu
      have hucard : u.card ≤ t.card := by
        calc
          u.card ≤ 2 + 1 := by simpa using (card_le_of_isPLSphere R hRsphere hu)
          _ = t.card := by omega
      have htu' : t = u := Finset.eq_of_subset_of_card_le htu hucard
      simpa [C, htu'] using hyu
    · intro y hy
      exact mem_iUnion₂.mpr ⟨t, ⟨ht, openSimplex_subset_convexHull t hp⟩, hy⟩
  obtain ⟨W, hW, hpW, hWsub⟩ := mem_nhdsWithin.mp (closedStar_mem_nhdsWithin R p)
  have hW_eq : W ∩ K.space = W ∩ C := by
    apply Subset.antisymm
    · rintro y ⟨hyW, hyK⟩
      have hyR : y ∈ R.space := hR.space_eq.symm ▸ hyK
      have hyStar : y ∈ closedStar R p := hWsub ⟨hyW, hyR⟩
      exact ⟨hyW, hstar ▸ hyStar⟩
    · rintro y ⟨hyW, hyC⟩
      exact ⟨hyW, hR.space_eq ▸ R.convexHull_subset_space ht hyC⟩
  let A : AffineSubspace ℝ E := affineSpan ℝ C
  let V : Submodule ℝ E := A.direction
  have hspan : affineSpan ℝ C = affineSpan ℝ (t : Set E) := by
    dsimp [C]
    exact affineSpan_convexHull (𝕜 := ℝ) (t : Set E)
  have hdimV : Module.finrank ℝ V = 2 := by
    change Module.finrank ℝ (affineSpan ℝ C).direction = 2
    rw [hspan]
    exact hdim
  obtain ⟨pA, hpAint, hpAeq⟩ := mem_intrinsicInterior.mp hpint
  obtain ⟨O, hO, hOeq⟩ :=
    Topology.IsInducing.subtypeVal.isOpen_iff.mp
      (isOpen_interior : IsOpen (interior ((↑) ⁻¹' C : Set A)))
  have hpO : p ∈ O := by
    have h := hOeq.ge hpAint
    simpa [hpAeq] using h
  let W' : Set E := W ∩ O
  have hW' : IsOpen W' := hW.inter hO
  have hpW' : p ∈ W' := ⟨hpW, hpO⟩
  refine ⟨p, hpU, V, hdimV, W', hW'.mem_nhds hpW', ?_⟩
  intro z hz
  constructor
  · intro hzT
    have hzK : z ∈ K.space := hKT.symm ▸ hzT
    have hzWC : z ∈ W ∩ C := hW_eq ▸ ⟨hz.1, hzK⟩
    have hzC : z ∈ C := hzWC.2
    have hzA : z ∈ A := subset_affineSpan ℝ C hzC
    have hpA' : p ∈ A := hpAeq ▸ pA.property
    have hzV : z - p ∈ V := by
      have h := AffineSubspace.vsub_mem_direction (s := A) hzA hpA'
      simpa [V, vsub_eq_sub] using h
    exact hzV
  · intro hzV
    have hpA' : p ∈ A := hpAeq ▸ pA.property
    have hzA : z ∈ A := by
      have h := (AffineSubspace.vadd_mem_iff_mem_direction (s := A) (z - p) hpA').2 hzV
      simpa [vadd_eq_add] using h
    let zA : A := ⟨z, hzA⟩
    have hzC' : zA ∈ ((↑) ⁻¹' C : Set A) := by
      exact interior_subset (hOeq.le (show zA ∈ ((↑) ⁻¹' O : Set A) from hz.2))
    have hzC : z ∈ C := hzC'
    have hzWK : z ∈ W ∩ K.space := hW_eq.symm ▸ ⟨hz.1, hzC⟩
    have hzK : z ∈ K.space := hzWK.2
    exact hKT ▸ hzK

end DifferentialGeometry.Topology.PiecewiseLinear
