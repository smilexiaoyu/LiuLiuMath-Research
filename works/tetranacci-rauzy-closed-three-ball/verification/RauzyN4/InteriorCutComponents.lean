import RauzyN4.ExteriorCompressionThickening

/-!
# At most two actual components after cutting an interior disk

The cut carrier is the literal finite polyhedron `R.space`.  Its intersection
with the actual prism is the pair of actual end caps.  Connectedness of the
original union forces every component of `R.space` to meet an end cap.  Each
cap is connected by the supplied PL product parameterization, so the two caps
account for all components.  No connectedness or two-component hypothesis on
the cut carrier is assumed.
-/

noncomputable section

open Set Topology
open DifferentialGeometry.Topology.PiecewiseLinear

namespace RauzyN4.InteriorCutComponents

set_option autoImplicit false
set_option Elab.async false

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E]

/-- In a connected actual union, every component of a finite polyhedron
meets the nonempty closed attached set.  Closedness of all the other
components is supplied by the finite-polyhedron theorem. -/
theorem connectedComponent_meets_attached_closed_set
    (R : Geometry.SimplicialComplex ℝ E) [Finite R.faces]
    {B : Set E} (hB : IsClosed B) (hBne : B.Nonempty)
    (hconn : IsPreconnected (R.space ∪ B))
    (c : ConnectedComponents R.space) :
    ((connectedComponentComplex R c).space ∩ B).Nonempty := by
  classical
  let S := (connectedComponentComplex R c).space
  letI : Finite (connectedComponentComplex R c).faces :=
    (connectedComponentComplex_faces_finite R c).to_subtype
  have hS : IsClosed S := (isPolyhedron_space (connectedComponentComplex R c)).isClosed
  have hrest : IsClosed (R.space \ S) :=
    ExteriorCompressionGeometry.isClosed_sdiff_connectedComponentComplex R c
  have hSR : S ⊆ R.space := by
    intro x hx
    exact (iUnion_connectedComponentComplex_space R).subset (mem_iUnion.mpr ⟨c, hx⟩)
  have hcover : R.space ∪ B ⊆ S ∪ ((R.space \ S) ∪ B) := by
    rintro x (hxR | hxB)
    · by_cases hxS : x ∈ S
      · exact Or.inl hxS
      · exact Or.inr (Or.inl ⟨hxR, hxS⟩)
    · exact Or.inr (Or.inr hxB)
  obtain ⟨x, hxS⟩ := (isConnected_connectedComponentComplex_space R c).nonempty
  obtain ⟨y, hyB⟩ := hBne
  obtain ⟨z, _, hzS, hzrest⟩ := isPreconnected_closed_iff.mp hconn
    S ((R.space \ S) ∪ B) hS (hrest.union hB) hcover
    ⟨x, Or.inl (hSR hxS), hxS⟩ ⟨y, Or.inr hyB, Or.inr hyB⟩
  rcases hzrest with hzrest | hzB
  · exact False.elim (hzrest.2 hzS)
  · exact ⟨z, hzS, hzB⟩

/-- A nonempty connected actual subset lies in one actual carrier component. -/
theorem exists_component_containing_connected_subset
    (R : Geometry.SimplicialComplex ℝ E) {D : Set E}
    (hD : IsConnected D) (hDR : D ⊆ R.space) :
    ∃ c : ConnectedComponents R.space,
      D ⊆ (connectedComponentComplex R c).space := by
  obtain ⟨x, hxD⟩ := hD.nonempty
  refine ⟨ConnectedComponents.mk (⟨x, hDR hxD⟩ : R.space), ?_⟩
  rw [connectedComponentComplex_mk, restrict_connectedComponentIn_space]
  exact hD.isPreconnected.subset_connectedComponentIn hxD hDR

/-- Connectedness and nonemptiness of every actual horizontal prism slice
are paid by the original product parameterization. -/
theorem isConnected_actual_prism_slice
    {B : Set E} {f : (Fin 3 → ℝ) × ℝ → E}
    (hf : IsPLHomeomorphOn f (stdSimplex ℝ (Fin 3) ×ˢ Icc (-1 : ℝ) 1) B)
    {t : ℝ} (ht : t ∈ Icc (-1 : ℝ) 1) :
    IsConnected (f '' (stdSimplex ℝ (Fin 3) ×ˢ {t})) := by
  have hs : IsConnected (stdSimplex ℝ (Fin 3)) :=
    (convex_stdSimplex ℝ (Fin 3)).isConnected
      ⟨Pi.single (0 : Fin 3) 1, single_mem_stdSimplex ℝ 0⟩
  apply (hs.prod isConnected_singleton).image f
  apply hf.isPiecewiseAffineOn.continuousOn.mono
  rintro p ⟨hp, hpt⟩
  exact ⟨hp, (mem_singleton_iff.mp hpt).symm ▸ ht⟩

/-- The two concrete end caps determine all actual connected components of
the cut polyhedron.  They may determine the same component. -/
theorem exists_two_components_of_actual_prism
    (R : Geometry.SimplicialComplex ℝ E) [Finite R.faces]
    {N B : Set E} {f : (Fin 3 → ℝ) × ℝ → E}
    (hN : IsConnected N) (hNset : N = R.space ∪ B)
    (hf : IsPLHomeomorphOn f (stdSimplex ℝ (Fin 3) ×ˢ Icc (-1 : ℝ) 1) B)
    (hRB : R.space ∩ B =
      f '' (stdSimplex ℝ (Fin 3) ×ˢ ({(-1 : ℝ), 1} : Set ℝ))) :
    ∃ cMinus cPlus : ConnectedComponents R.space,
      f '' (stdSimplex ℝ (Fin 3) ×ˢ {(-1 : ℝ)}) ⊆
        (connectedComponentComplex R cMinus).space ∧
      f '' (stdSimplex ℝ (Fin 3) ×ˢ {(1 : ℝ)}) ⊆
        (connectedComponentComplex R cPlus).space ∧
      ∀ c : ConnectedComponents R.space, c = cMinus ∨ c = cPlus := by
  classical
  let DMinus := f '' (stdSimplex ℝ (Fin 3) ×ˢ {(-1 : ℝ)})
  let DPlus := f '' (stdSimplex ℝ (Fin 3) ×ˢ {(1 : ℝ)})
  have hDMinus : IsConnected DMinus := isConnected_actual_prism_slice hf (by norm_num)
  have hDPlus : IsConnected DPlus := isConnected_actual_prism_slice hf (by norm_num)
  have hcaps : f '' (stdSimplex ℝ (Fin 3) ×ˢ ({(-1 : ℝ), 1} : Set ℝ)) =
      DMinus ∪ DPlus := by
    ext z
    constructor
    · rintro ⟨p, ⟨hp, hpt⟩, rfl⟩
      rcases mem_insert_iff.mp hpt with hm | hp'
      · exact Or.inl ⟨p, ⟨hp, mem_singleton_iff.mpr hm⟩, rfl⟩
      · exact Or.inr ⟨p, ⟨hp, hp'⟩, rfl⟩
    · rintro (hz | hz)
      · obtain ⟨p, ⟨hp, hpt⟩, rfl⟩ := hz
        exact ⟨p, ⟨hp, mem_insert_iff.mpr (Or.inl (mem_singleton_iff.mp hpt))⟩, rfl⟩
      · obtain ⟨p, ⟨hp, hpt⟩, rfl⟩ := hz
        exact ⟨p, ⟨hp, mem_insert_iff.mpr (Or.inr hpt)⟩, rfl⟩
  have htrace : R.space ∩ B = DMinus ∪ DPlus := hRB.trans hcaps
  have hDMinusR : DMinus ⊆ R.space := fun _ hx => (htrace.symm.subset (Or.inl hx)).1
  have hDPlusR : DPlus ⊆ R.space := fun _ hx => (htrace.symm.subset (Or.inr hx)).1
  obtain ⟨cMinus, hcMinus⟩ := exists_component_containing_connected_subset R hDMinus hDMinusR
  obtain ⟨cPlus, hcPlus⟩ := exists_component_containing_connected_subset R hDPlus hDPlusR
  have hB : IsClosed B := by
    rw [← hf.image_eq]
    exact (((isCompact_stdSimplex ℝ (Fin 3)).prod isCompact_Icc).image_of_continuousOn
      hf.isPiecewiseAffineOn.continuousOn).isClosed
  have hBne : B.Nonempty := by
    obtain ⟨x, hx⟩ := hDMinus.nonempty
    exact ⟨x, (htrace.symm.subset (Or.inl hx)).2⟩
  have hconn : IsPreconnected (R.space ∪ B) := hNset ▸ hN.isPreconnected
  refine ⟨cMinus, cPlus, hcMinus, hcPlus, ?_⟩
  intro c
  obtain ⟨z, hzc, hzB⟩ := connectedComponent_meets_attached_closed_set R hB hBne hconn c
  have hzR : z ∈ R.space :=
    (iUnion_connectedComponentComplex_space R).subset (mem_iUnion.mpr ⟨c, hzc⟩)
  rcases htrace.subset ⟨hzR, hzB⟩ with hzMinus | hzPlus
  · left
    by_contra hne
    exact disjoint_left.mp (pairwise_disjoint_connectedComponentComplex_space R hne)
      hzc (hcMinus hzMinus)
  · right
    by_contra hne
    exact disjoint_left.mp (pairwise_disjoint_connectedComponentComplex_space R hne)
      hzc (hcPlus hzPlus)

/-- The actual finite PL cut has at most two connected components. -/
theorem card_connectedComponents_le_two_of_actual_prism
    (R : Geometry.SimplicialComplex ℝ E) [Finite R.faces]
    {N B : Set E} {f : (Fin 3 → ℝ) × ℝ → E}
    (hN : IsConnected N) (hNset : N = R.space ∪ B)
    (hf : IsPLHomeomorphOn f (stdSimplex ℝ (Fin 3) ×ˢ Icc (-1 : ℝ) 1) B)
    (hRB : R.space ∩ B =
      f '' (stdSimplex ℝ (Fin 3) ×ˢ ({(-1 : ℝ), 1} : Set ℝ))) :
    Nat.card (ConnectedComponents R.space) ≤ 2 := by
  classical
  obtain ⟨cMinus, cPlus, _, _, hall⟩ := exists_two_components_of_actual_prism R hN hNset hf hRB
  let cover : Bool → ConnectedComponents R.space
    | false => cMinus
    | true => cPlus
  have hcover : Function.Surjective cover := by
    intro c
    rcases hall c with rfl | rfl
    · exact ⟨false, rfl⟩
    · exact ⟨true, rfl⟩
  have hcard := Nat.card_le_card_of_surjective cover hcover
  simpa only [Nat.card_eq_fintype_card, Fintype.card_bool] using hcard

end RauzyN4.InteriorCutComponents
