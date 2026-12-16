import RauzyN4.InteriorCompressionCutGeometry

/-!
# Euler change for the literal interior cut

The calculation uses the actual restoration and intersection equalities.
It does not introduce an abstract surface split or assume that the cut is
connected.  The Euler characteristic of the entire boundary increases by two.
This is not, on its own, a well-founded complexity for iterated compression.
-/

noncomputable section

open Set Topology
open DifferentialGeometry.Topology
open DifferentialGeometry.Topology.PiecewiseLinear

namespace RauzyN4.InteriorCompressionGeometry

set_option autoImplicit false
set_option Elab.async false

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E]

/-- The two literal, disjoint end caps have total Euler characteristic two. -/
theorem simplexPrism_caps_eulerChar {B : Set E} {f : (Fin 3 → ℝ) × ℝ → E}
    (hf : IsPLHomeomorphOn f (stdSimplex ℝ (Fin 3) ×ˢ Icc (-1 : ℝ) 1) B) :
    DifferentialGeometry.Homology.eulerChar ℚ
      (TopCat.of ↥(f '' (stdSimplex ℝ (Fin 3) ×ˢ ({-1, 1} : Set ℝ)))) = 2 := by
  let D₀ := f '' (stdSimplex ℝ (Fin 3) ×ˢ {(-1 : ℝ)})
  let D₁ := f '' (stdSimplex ℝ (Fin 3) ×ˢ {(1 : ℝ)})
  have hD₀ : IsPLBall 2 D₀ := (isPLBall_stdSimplex 2).of_isPLHomeomorphOn
    (simplexPrism_slice hf (-1) (by norm_num))
  have hD₁ : IsPLBall 2 D₁ := (isPLBall_stdSimplex 2).of_isPLHomeomorphOn
    (simplexPrism_slice hf 1 (by norm_num))
  have hdis : Disjoint D₀ D₁ := simplexPrism_caps_disjoint hf
  obtain ⟨A₀, hA₀fin, hA₀space⟩ := hD₀.isPolyhedron.exists_simplicialComplex
  obtain ⟨A₁, hA₁fin, hA₁space⟩ := hD₁.isPolyhedron.exists_simplicialComplex
  letI : Finite A₀.faces := hA₀fin.to_subtype
  letI : Finite A₁.faces := hA₁fin.to_subtype
  have hχ₀ : DifferentialGeometry.Homology.eulerChar ℚ (TopCat.of D₀) = 1 := by
    rw [← hA₀space, ← eulerChar_eq_singular A₀ ℚ]
    exact eulerChar_of_isPLBall A₀ (hA₀space.symm ▸ hD₀)
  have hχ₁ : DifferentialGeometry.Homology.eulerChar ℚ (TopCat.of D₁) = 1 := by
    rw [← hA₁space, ← eulerChar_eq_singular A₁ ℚ]
    exact eulerChar_of_isPLBall A₁ (hA₁space.symm ▸ hD₁)
  have hcaps : D₀ ∪ D₁ = f '' (stdSimplex ℝ (Fin 3) ×ˢ ({-1, 1} : Set ℝ)) := by
    change f '' (stdSimplex ℝ (Fin 3) ×ˢ {(-1 : ℝ)}) ∪
      f '' (stdSimplex ℝ (Fin 3) ×ˢ {(1 : ℝ)}) = _
    rw [← image_union, ← prod_union, singleton_union]
  rw [← hcaps, hD₀.isPolyhedron.eulerChar_union_of_disjoint hD₁.isPolyhedron hdis ℚ,
    hχ₀, hχ₁]
  norm_num

/-- Removing an actual interior compression ball raises the Euler
characteristic of the entire remaining core by one. -/
theorem eulerChar_cut_eq_add_one
    (N R : Geometry.SimplicialComplex ℝ E) [Finite N.faces] [Finite R.faces]
    {B : Set E} {f : (Fin 3 → ℝ) × ℝ → E}
    (hB : IsPLBall 3 B)
    (hf : IsPLHomeomorphOn f (stdSimplex ℝ (Fin 3) ×ˢ Icc (-1 : ℝ) 1) B)
    (hunion : R.space ∪ B = N.space)
    (hinter : R.space ∩ B = f '' (stdSimplex ℝ (Fin 3) ×ˢ ({-1, 1} : Set ℝ))) :
    eulerChar R = eulerChar N + 1 := by
  obtain ⟨A, hAfin, hAspace⟩ := hB.isPolyhedron.exists_simplicialComplex
  letI : Finite A.faces := hAfin.to_subtype
  have hχB : DifferentialGeometry.Homology.eulerChar ℚ (TopCat.of B) = 1 := by
    rw [← hAspace, ← eulerChar_eq_singular A ℚ]
    exact eulerChar_of_isPLBall A (hAspace.symm ▸ hB)
  have hχ := (isPolyhedron_space R).eulerChar_union_add_inter hB.isPolyhedron ℚ
  rw [hunion, hinter, simplexPrism_caps_eulerChar hf,
    ← eulerChar_eq_singular N ℚ, ← eulerChar_eq_singular R ℚ, hχB] at hχ
  omega

open Classical in
/-- The exact change of the whole boundary Euler characteristic follows
without a connectedness or orientability assumption on the cut. -/
theorem boundary_eulerChar_cut_eq_add_two
    (N R : Geometry.SimplicialComplex ℝ E) [Finite N.faces] [Finite R.faces]
    (hN : IsCombinatorialManifoldWithBoundary 3 N)
    (hR : IsCombinatorialManifoldWithBoundary 3 R)
    {B : Set E} {f : (Fin 3 → ℝ) × ℝ → E}
    (hB : IsPLBall 3 B)
    (hf : IsPLHomeomorphOn f (stdSimplex ℝ (Fin 3) ×ˢ Icc (-1 : ℝ) 1) B)
    (hunion : R.space ∪ B = N.space)
    (hinter : R.space ∩ B = f '' (stdSimplex ℝ (Fin 3) ×ˢ ({-1, 1} : Set ℝ))) :
    eulerChar (boundaryComplex 3 R) = eulerChar (boundaryComplex 3 N) + 2 := by
  rw [eulerChar_boundaryComplex_eq_two_mul R hR,
    eulerChar_boundaryComplex_eq_two_mul N hN,
    eulerChar_cut_eq_add_one N R hB hf hunion hinter]
  omega

end RauzyN4.InteriorCompressionGeometry
