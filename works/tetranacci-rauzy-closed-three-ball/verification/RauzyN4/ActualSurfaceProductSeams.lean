import RauzyN4.ActualSurfaceProductCut

/-!
The seams of a finite proper surface-product cut are precisely the two
specified product end faces.  The intrinsic-boundary complement
formula is resolved here using the original properness and density of
the actual surface interior; no seam identification is an input.
-/

noncomputable section
open Set Topology Classical
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear

namespace RauzyN4.ActualSurfaceProductSeams

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [FiniteDimensional ℝ F]
  {N : Geometry.SimplicialComplex ℝ E} {A : Geometry.SimplicialComplex ℝ F}
  {f : F × ℝ → E} {W : Set E} {a b : ℝ}

private theorem pair_subset_interval (ha : 0 ≤ a) (hb : b ≤ 1) (hab : a ≤ b) :
    ({a, b} : Set ℝ) ⊆ Icc (0 : ℝ) 1 := by
  rintro t (rfl | rfl)
  · exact ⟨ha, hab.trans hb⟩
  · exact ⟨ha.trans hab, hb⟩

theorem boundary_minus_original
    (T : ActualSurfaceProductCut.Data N A f a b)
    (hproper : ∀ p ∈ A.space ×ˢ Icc (0 : ℝ) 1,
      f p ∈ (boundaryComplex 3 N).space ↔ p.1 ∈ (boundaryComplex 2 A).space)
    (ha : 0 ≤ a) (hb : b ≤ 1) (hab : a ≤ b) :
    (boundaryComplex 3 T.neighborhood).space \ (boundaryComplex 3 N).space =
      f '' ((A.space \ (boundaryComplex 2 A).space) ×ˢ {a, b}) := by
  apply Subset.antisymm
  · rintro x ⟨hx, hxN⟩
    obtain ⟨p, hp, rfl⟩ := T.neighborhood_boundary.subset hx
    rcases hp with hp | hp
    · have hpf : p ∈ A.space ×ˢ Icc (0 : ℝ) 1 :=
        ⟨hp.1, pair_subset_interval ha hb hab hp.2⟩
      exact ⟨p, ⟨⟨hp.1, fun h => hxN ((hproper p hpf).mpr h)⟩, hp.2⟩, rfl⟩
    · have hpf : p ∈ A.space ×ˢ Icc (0 : ℝ) 1 :=
        ⟨boundaryComplex_space_subset 2 A hp.1, ha.trans hp.2.1, hp.2.2.trans hb⟩
      exact False.elim (hxN ((hproper p hpf).mpr hp.1))
  · rintro x ⟨p, hp, rfl⟩
    have hpf : p ∈ A.space ×ˢ Icc (0 : ℝ) 1 :=
      ⟨hp.1.1, pair_subset_interval ha hb hab hp.2⟩
    exact ⟨T.neighborhood_boundary.symm.subset ⟨p, Or.inl ⟨hp.1.1, hp.2⟩, rfl⟩,
      fun h => hp.1.2 ((hproper p hpf).mp h)⟩

/-- The deleted lateral boundary leaves dense interiors of the two
end faces, whose actual closure restores the whole marked faces. -/
theorem actual_seam_eq_end_faces [Finite A.faces]
    (hA : IsCombinatorialManifoldWithBoundary 2 A)
    (T : ActualSurfaceProductCut.Data N A f a b)
    (hf : IsPLHomeomorphOn f (A.space ×ˢ Icc (0 : ℝ) 1) W)
    (hproper : ∀ p ∈ A.space ×ˢ Icc (0 : ℝ) 1,
      f p ∈ (boundaryComplex 3 N).space ↔ p.1 ∈ (boundaryComplex 2 A).space)
    (ha : 0 ≤ a) (hb : b ≤ 1) (hab : a ≤ b) :
    T.neighborhood.space ∩ T.remainder.space = f '' (A.space ×ˢ {a, b}) := by
  have hclA : closure (A.space \ (boundaryComplex 2 A).space) = A.space :=
    Subset.antisymm (closure_minimal sdiff_subset (isPolyhedron_space A).isClosed)
      hA.space_subset_closure_sdiff_boundaryComplex_space
  have hsub : (A.space \ (boundaryComplex 2 A).space) ×ˢ ({a, b} : Set ℝ) ⊆
      A.space ×ˢ Icc (0 : ℝ) 1 :=
    prod_mono sdiff_subset (pair_subset_interval ha hb hab)
  have hcompact : IsCompact (A.space ×ˢ Icc (0 : ℝ) 1) :=
    (isPolyhedron_space A).isCompact.prod isCompact_Icc
  have hcl : closure ((A.space \ (boundaryComplex 2 A).space) ×ˢ ({a, b} : Set ℝ)) =
      A.space ×ˢ {a, b} := by
    rw [closure_prod_eq, hclA, (Set.toFinite ({a, b} : Set ℝ)).isClosed.closure_eq]
  have h := hf.image_closure hcompact hsub
  rw [hcl] at h
  rw [T.seam_eq, boundary_minus_original T hproper ha hb hab]
  exact h.symm

theorem end_faces_subset_remainder [Finite A.faces]
    (hA : IsCombinatorialManifoldWithBoundary 2 A)
    (T : ActualSurfaceProductCut.Data N A f a b)
    (hf : IsPLHomeomorphOn f (A.space ×ˢ Icc (0 : ℝ) 1) W)
    (hproper : ∀ p ∈ A.space ×ˢ Icc (0 : ℝ) 1,
      f p ∈ (boundaryComplex 3 N).space ↔ p.1 ∈ (boundaryComplex 2 A).space)
    (ha : 0 ≤ a) (hb : b ≤ 1) (hab : a ≤ b) :
    f '' (A.space ×ˢ {a, b}) ⊆ T.remainder.space :=
  (actual_seam_eq_end_faces hA T hf hproper ha hb hab).symm.subset.trans inter_subset_right

end RauzyN4.ActualSurfaceProductSeams
