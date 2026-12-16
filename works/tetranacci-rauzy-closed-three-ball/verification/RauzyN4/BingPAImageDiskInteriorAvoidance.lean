import RauzyN4.BingPLDiskAvoidsFiniteLowDimensionalCells
import DifferentialGeometry.Topology.PiecewiseLinear.PiecewiseAffineSimplicial
import DifferentialGeometry.Topology.PiecewiseLinear.PolygonalSchoenflies
import DifferentialGeometry.Topology.PiecewiseLinear.ManifoldSubcomplexBoundary
import DifferentialGeometry.Topology.PiecewiseLinear.BallReplacement
import Mathlib.Tactic

/-!
Research candidate; native elaboration and foundation audit are pending.

The actual image of a finite at-most-one-dimensional complex under a
piecewise affine map misses an interior point of every parametrized PL
two-disk. No assumption places that image inside the disk. Both the PA
image and the full disk rim are decomposed into finitely many actual PL
zero- or one-balls; the separately proved finite-cover obstruction then
constructs the required point. This statement is not asserted for an
arbitrary continuous image of a circle, which could fill a whole disk.
-/

noncomputable section
open Set
open DifferentialGeometry.Topology.PiecewiseLinear

namespace RauzyN4.BingPAImageDiskInteriorAvoidance

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 3200000

private theorem plBall_dim_le_of_subset
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {n m : ℕ} {P Q : Set E} (hP : IsPLBall n P) (hQ : IsPLBall m Q) (hPQ : P ⊆ Q) :
    n ≤ m := by
  classical
  obtain ⟨K, hKfin, hKQ⟩ := hQ.isPolyhedron.exists_simplicialComplex
  let _ : Finite K.faces := hKfin.to_subtype
  obtain ⟨R, hRK, hRfin, hPcov⟩ := exists_isSubdivision_subcomplexes K
    (fun _ : Unit => P) (fun _ => hP.isPolyhedron) (fun _ => hPQ.trans hKQ.symm.subset)
  let _ : Finite R.faces := hRfin.to_subtype
  let S := restrict R P
  let _ : Finite S.faces := ((Set.toFinite R.faces).subset (restrict_faces_subset R P)).to_subtype
  have hSP : S.space = P := restrict_space_of_eq_biUnion R P (hPcov ())
  have hS : IsPLBall n S.space := hSP.symm ▸ hP
  have hR : IsPLBall m R.space := (hRK.space_eq.trans hKQ).symm ▸ hQ
  obtain ⟨x, hx⟩ := hS.nonempty
  obtain ⟨s, hs, _⟩ := S.mem_space_iff.mp hx
  obtain ⟨t, ht, _, hcard⟩ := exists_face_superset_card_eq_of_isPLBall S hS hs
  have hle := card_le_of_isPLBall R hR ((restrict_faces_subset R P) ht)
  omega

private theorem singleton_isPLBall_zero
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    (p : F) : IsPLBall 0 ({p} : Set F) := by
  classical
  have : Subsingleton ({p} : Finset F) :=
    ⟨fun a b => Subtype.ext ((Finset.mem_singleton.mp a.property).trans
      (Finset.mem_singleton.mp b.property).symm)⟩
  have h := isPLBall_convexHull_of_affineIndependent ({p} : Finset F)
    (affineIndependent_of_subsingleton ℝ _) (n := 0) (by simp)
  simpa only [Finset.coe_singleton, convexHull_singleton] using h

private theorem affine_face_image_has_dim_at_most_one
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    (A : E →ᵃ[ℝ] F) (s : Finset E) (hne : s.Nonempty) (hcard : s.card ≤ 2) :
    ∃ n : ℕ, n ≤ 1 ∧ IsPLBall n (A '' convexHull ℝ (s : Set E)) := by
  classical
  have hpos := Finset.card_pos.mpr hne
  have hcases : s.card = 1 ∨ s.card = 2 := by omega
  rcases hcases with h1 | h2
  · obtain ⟨x, hs⟩ := Finset.card_eq_one.mp h1
    refine ⟨0, by omega, ?_⟩
    rw [hs, Finset.coe_singleton, convexHull_singleton, image_singleton]
    exact singleton_isPLBall_zero (A x)
  · obtain ⟨x, y, _hxy, hs⟩ := Finset.card_eq_two.mp h2
    have himage : A '' convexHull ℝ (s : Set E) = segment ℝ (A x) (A y) := by
      rw [A.image_convexHull, hs, Finset.coe_pair, image_pair, convexHull_pair]
    by_cases heq : A x = A y
    · refine ⟨0, by omega, ?_⟩
      rw [himage, heq, segment_same]
      exact singleton_isPLBall_zero (A y)
    · exact ⟨1, le_rfl, himage.symm ▸ isPLBall_segment heq⟩

private theorem exists_finite_low_dimensional_cell_cover_of_PA_image
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces]
    (hK : ∀ s ∈ K.faces, s.card ≤ 2)
    (g : E → F) (hg : IsPiecewiseAffineOn g K.space) :
    ∃ (n : ℕ) (dim : Fin n → ℕ) (cell : Fin n → Set F),
      (∀ i, dim i ≤ 1) ∧ (∀ i, IsPLBall (dim i) (cell i)) ∧
      g '' K.space = ⋃ i, cell i := by
  classical
  obtain ⟨R, hRK, hRfin, hAffine⟩ := hg.exists_isSubdivision_affineOn_faces K
  letI : Finite R.faces := hRfin.to_subtype
  have hRcard : ∀ s ∈ R.faces, s.card ≤ 2 := by
    intro s hs
    obtain ⟨t, ht, hst⟩ := hRK.exists_face_subset hs
    have hposS := Finset.card_pos.mpr (R.nonempty_of_mem_faces hs)
    have hposT := Finset.card_pos.mpr (K.nonempty_of_mem_faces ht)
    have hBs : IsPLBall (s.card - 1) (convexHull ℝ (s : Set E)) :=
      isPLBall_convexHull_of_affineIndependent s (R.indep hs) (n := s.card - 1) (by omega)
    have hBt : IsPLBall (t.card - 1) (convexHull ℝ (t : Set E)) :=
      isPLBall_convexHull_of_affineIndependent t (K.indep ht) (n := t.card - 1) (by omega)
    have hdim := plBall_dim_le_of_subset hBs hBt hst
    have hbound := hK t ht
    omega
  choose A hA using hAffine
  let cell : R.faces → Set F := fun s => g '' convexHull ℝ ((s : Finset E) : Set E)
  have hcell : ∀ s : R.faces, ∃ n : ℕ, n ≤ 1 ∧ IsPLBall n (cell s) := by
    intro s
    obtain ⟨n, hn, hball⟩ := affine_face_image_has_dim_at_most_one (A s s.property) s
      (R.nonempty_of_mem_faces s.property) (hRcard s s.property)
    refine ⟨n, hn, ?_⟩
    have heq : cell s = (A s s.property) '' convexHull ℝ ((s : Finset E) : Set E) :=
      image_congr fun _ hx => hA s s.property hx
    exact heq.symm ▸ hball
  choose dim hdim hball using hcell
  have hcover : g '' K.space = ⋃ s : R.faces, cell s := by
    rw [← hRK.space_eq]
    apply Subset.antisymm
    · rintro y ⟨x, hx, rfl⟩
      obtain ⟨s, hs, hxs⟩ := R.mem_space_iff.mp hx
      exact mem_iUnion.mpr ⟨⟨s, hs⟩, x, hxs, rfl⟩
    · intro y hy
      obtain ⟨s, x, hx, rfl⟩ := mem_iUnion.mp hy
      exact ⟨x, R.convexHull_subset_space s.property hx, rfl⟩
  letI : Fintype R.faces := Fintype.ofFinite R.faces
  let e : Fin (Fintype.card R.faces) ≃ R.faces := (Fintype.equivFin R.faces).symm
  refine ⟨Fintype.card R.faces, fun i => dim (e i), fun i => cell (e i),
    fun i => hdim (e i), fun i => hball (e i), ?_⟩
  rw [hcover]
  apply Subset.antisymm
  · intro x hx
    obtain ⟨s, hxs⟩ := mem_iUnion.mp hx
    obtain ⟨i, hi⟩ := e.surjective s
    apply mem_iUnion.mpr
    refine ⟨i, ?_⟩
    simpa only [hi] using hxs
  · intro x hx
    obtain ⟨i, hxi⟩ := mem_iUnion.mp hx
    exact mem_iUnion.mpr ⟨e i, hxi⟩

/-- An actual finite one-dimensional PA image leaves a point strictly
inside every fully parametrized PL two-disk, without any containment
assumption on that image. The complete prescribed rim is also avoided. -/
theorem exists_disk_interior_point_avoiding_one_dimensional_PA_image
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces]
    (hK : ∀ s ∈ K.faces, s.card ≤ 2)
    (g : E → F) (hg : IsPiecewiseAffineOn g K.space)
    {D : Set F} {r : (Fin 3 → ℝ) → F}
    (hr : IsPLHomeomorphOn r (stdSimplex ℝ (Fin 3)) D) :
    ∃ a ∈ D \ r '' stdSimplexBoundary 2, a ∉ g '' K.space := by
  classical
  obtain ⟨n, dim, cell, hdim, hcell, hcover⟩ :=
    exists_finite_low_dimensional_cell_cover_of_PA_image K hK g hg
  let J : Set F := r '' stdSimplexBoundary 2
  have hJ : IsPLSphere 1 J :=
    DifferentialGeometry.Topology.PiecewiseLinear.IsPLHomeomorphOn.isPLSphere_image_stdSimplexBoundary
      (n := 1) (P := D) (f := r)
      (show IsPLHomeomorphOn r (stdSimplex ℝ (Fin 3)) D from hr)
  obtain ⟨L, hLfin, hLJ⟩ := hJ.isPolyhedron.exists_simplicialComplex
  letI : Finite L.faces := hLfin.to_subtype
  have hLcard : ∀ s ∈ L.faces, s.card ≤ 2 :=
    fun s hs => card_le_of_isPLSphere L (hLJ.symm ▸ hJ) hs
  have hid : IsPiecewiseAffineOn (id : F → F) L.space :=
    (isPolyhedron_space L).isPLHomeomorphOn_id.isPiecewiseAffineOn
  obtain ⟨m, dimJ, cellJ, hdimJ, hcellJ, hcoverJ'⟩ :=
    exists_finite_low_dimensional_cell_cover_of_PA_image L hLcard id hid
  have hcoverJ : J = ⋃ i, cellJ i := by
    simpa only [image_id, hLJ] using hcoverJ'
  let allDim : Fin n ⊕ Fin m → ℕ := Sum.elim dim dimJ
  let allCell : Fin n ⊕ Fin m → Set F := Sum.elim cell cellJ
  have hall : ∀ i, IsPLBall (allDim i) (allCell i) := by
    intro i
    cases i with
    | inl i => exact hcell i
    | inr i => exact hcellJ i
  have hbound : ∀ i, allDim i ≤ 1 := by
    intro i
    cases i with
    | inl i => exact hdim i
    | inr i => exact hdimJ i
  obtain ⟨a, haD, ha⟩ :=
    BingPLDiskAvoidsFiniteLowDimensionalCells.exists_disk_point_outside_finite_low_dimensional_cells
      (show IsPLBall 2 D from ⟨r, hr⟩) allDim allCell hall hbound
  refine ⟨a, ⟨haD, ?_⟩, ?_⟩
  · intro haJ
    change a ∈ J at haJ
    rw [hcoverJ] at haJ
    obtain ⟨i, hai⟩ := mem_iUnion.mp haJ
    exact ha (mem_iUnion.mpr ⟨Sum.inr i, hai⟩)
  · intro haImage
    rw [hcover] at haImage
    obtain ⟨i, hai⟩ := mem_iUnion.mp haImage
    exact ha (mem_iUnion.mpr ⟨Sum.inl i, hai⟩)

end RauzyN4.BingPAImageDiskInteriorAvoidance
