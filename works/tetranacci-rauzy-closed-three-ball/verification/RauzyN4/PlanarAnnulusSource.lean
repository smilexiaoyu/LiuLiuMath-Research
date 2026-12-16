import RauzyN4.PinnedLoopCompatible

/-!
An actual planar PL model of the entire standard annulus.  It is
constructed inside a fixed planar square from the paid bicollar of a
smaller square boundary.  The target three-manifold and its desired
embedded annulus do not occur in this construction.

The exact frontier is derived from finite circle-prism geometry and
PL invariance of the intrinsic boundary.  In particular every strict
middle level is in the ambient planar interior, which makes the paid
two-dimensional normal-crossing lemmas applicable to an annular source.
-/

noncomputable section
open Set Topology Classical
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear

namespace RauzyN4.PlanarAnnulusSource

local instance : DecidableEq (ℝ × ℝ) := fun a b => Classical.propDecidable (a = b)
local instance : DecidableEq (Fin 3 → ℝ) := fun a b => Classical.propDecidable (a = b)
local instance : DecidableEq ((Fin 3 → ℝ) × ℝ) := fun a b => Classical.propDecidable (a = b)

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000

/-- Replayed declarations may retain different decidable equality
instances on the same ambient space.  The intrinsic boundary is
unchanged, since those instances are propositionally equal. -/
private theorem boundaryComplex_eq_canonical
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (d : DecidableEq F) (n : ℕ) (K : Geometry.SimplicialComplex ℝ F) :
    @boundaryComplex F _ _ d n K = @boundaryComplex F _ _ (Classical.decEq F) n K := by
  exact congrArg (fun d' : DecidableEq F => @boundaryComplex F _ _ d' n K)
    (Subsingleton.elim d (Classical.decEq F))

/-- The whole source annulus has a finite planar PL realization.
Its two boundary circles, and not only one collar germ, are retained. -/
theorem exists_planar_pl_model :
    ∃ (P : Set (ℝ × ℝ)) (φ : (Fin 3 → ℝ) × ℝ → ℝ × ℝ),
      IsPolyhedron P ∧
      IsPLHomeomorphOn φ (stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1) P := by
  let Q : Set (ℝ × ℝ) := Icc (-2 : ℝ) 2 ×ˢ Icc (-2 : ℝ) 2
  have hQ : IsPLBall 2 Q :=
    isPLBall_two_prod (isPLBall_Icc (by norm_num)) (isPLBall_Icc (by norm_num))
  obtain ⟨K, hKfin, hKspace⟩ := hQ.isPolyhedron.exists_simplicialComplex
  letI : Finite K.faces := hKfin.to_subtype
  have hKball : IsPLBall 2 K.space := hKspace.symm ▸ hQ
  have hK : IsCombinatorialManifoldWithBoundary 2 K :=
    hKball.isCombinatorialManifoldWithBoundary
  obtain ⟨D, hDfin, hDspace⟩ := isHPolytope_spliceSquare.isPolyhedron.exists_simplicialComplex
  letI : Finite D.faces := hDfin.to_subtype
  have hDball : IsPLBall 2 D.space := hDspace.symm ▸ isPLBall_spliceSquare
  have hJ : IsPLSphere 1 spliceSquareBoundary := by
    rw [← boundaryComplex_space_of_space_eq_spliceSquare D hDspace]
    simpa only [boundaryComplex_eq_canonical] using
      isPLSphere_boundaryComplex_space_of_isPLBall D hDball
  have hJint : spliceSquareBoundary ⊆ interior K.space := by
    rw [hKspace]
    intro x hx
    have hxs := (mem_spliceSquareBoundary.mp hx).1
    change x ∈ Icc (-1 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1 at hxs
    change x ∈ interior (Icc (-2 : ℝ) 2 ×ˢ Icc (-2 : ℝ) 2)
    rw [interior_prod_eq, interior_Icc]
    exact ⟨⟨by linarith [hxs.1.1], by linarith [hxs.1.2]⟩,
      ⟨by linarith [hxs.2.1], by linarith [hxs.2.2]⟩⟩
  have hJK : spliceSquareBoundary ⊆ K.space := hJint.trans interior_subset
  have hJbd : Disjoint spliceSquareBoundary (boundaryComplex 2 K).space := by
    rw [← frontier_space_eq_boundaryComplex_space_of_finrank
      (by simp [Module.finrank_prod]) K hK]
    exact disjoint_left.mpr fun x hx hxf =>
      (mem_interior_iff_notMem_frontier (hJK hx)).mp (hJint hx) hxf
  obtain ⟨P, ρ, hP, _, _, _, hρ, _⟩ :=
    hK.exists_bicollar_of_isPLSphere_one K (isOrientable_of_isPLBall hKball)
      hJ hJK hJbd (show (univ : Set (ℝ × ℝ)) ∈ 𝓝ˢ[K.space] spliceSquareBoundary
        from Filter.univ_mem)
  obtain ⟨g, hg⟩ := hJ
  have ht : IsPLHomeomorphOn (fun t : ℝ => 2 * t + (-1))
      (Icc (0 : ℝ) 1) (Icc (-1 : ℝ) 1) :=
    isPLHomeomorphOn_mul_add_Icc (m := 2) (c := -1)
      (a := 0) (b := 1) (a' := -1) (b' := 1)
      (by norm_num) (by norm_num) (by norm_num)
  exact ⟨P, ρ ∘ Prod.map g (fun t : ℝ => 2 * t + (-1)), hP,
    (hg.prodMap ht).trans hρ⟩

/-- Every actual PL realization of the standard annulus carries the
finite surface structure and the exact intrinsic boundary of the source. -/
theorem finite_manifold_and_boundary_of_standard_annulus
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces]
    {φ : (Fin 3 → ℝ) × ℝ → E}
    (hφ : IsPLHomeomorphOn φ (stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1) K.space) :
    IsCombinatorialManifoldWithBoundary 2 K ∧
      (boundaryComplex 2 K).space =
        φ '' (stdSimplexBoundary 2 ×ˢ ({0, 1} : Set ℝ)) := by
  let C := simplexBoundary (stdVertices 1) (stdVertices_affineIndependent 1)
  letI : Finite C.faces := (simplexBoundary_faces_finite _ _).to_subtype
  have hCspace : C.space = stdSimplexBoundary 2 := simplexBoundary_stdVertices_space 1
  have hC : IsCombinatorialManifold 1 C :=
    (isPLSphere_simplexBoundary_std 1).isCombinatorialManifold
  have hCbd : (boundaryComplex 1 C).space = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro x hx
    obtain ⟨s, hs, _⟩ := (boundaryComplex 1 C).mem_space_iff.mp hx
    have hfaces : (boundaryComplex 1 C).faces = ∅ := by
      simpa only [boundaryComplex_eq_canonical] using hC.boundaryComplex_faces_eq_empty C
    rw [hfaces] at hs
    exact hs
  have hApoly : IsPolyhedron (C.space ×ˢ Icc (0 : ℝ) 1) :=
    (isPolyhedron_space C).prod isHPolytope_Icc.isPolyhedron
  obtain ⟨A, hAfin, hAspace⟩ := hApoly.exists_simplicialComplex
  letI : Finite A.faces := hAfin.to_subtype
  have hA : IsCombinatorialManifoldWithBoundary 2 A :=
    hC.isCombinatorialManifoldWithBoundary.prod_Icc_one C zero_lt_one A hAspace
  have hφA : IsPLHomeomorphOn φ A.space K.space := by
    rw [hAspace, hCspace]
    exact hφ
  have hAbd : (boundaryComplex 2 A).space =
      stdSimplexBoundary 2 ×ˢ ({0, 1} : Set ℝ) := by
    have hprod := boundaryComplex_space_prod_Icc_one C hC.isCombinatorialManifoldWithBoundary
      zero_lt_one A hAspace
    have hCbd' := hCbd
    simp only [boundaryComplex_eq_canonical] at hprod hCbd' ⊢
    rw [hprod, hCspace, hCbd', empty_prod, union_empty]
  exact ⟨hA.of_isPLHomeomorphOn hφA, by
    have htrans := boundaryComplex_space_of_isPLHomeomorphOn A K hA hφA
    have hAbd' := hAbd
    simp only [boundaryComplex_eq_canonical] at htrans hAbd' ⊢
    rw [htrans, hAbd']⟩

/-- The actual planar realization has exactly the two end circles as
its ambient frontier.  Every strict middle level lies in its interior. -/
theorem exists_planar_pl_model_with_frontier :
    ∃ (K : Geometry.SimplicialComplex ℝ (ℝ × ℝ)) (_ : Finite K.faces)
      (φ : (Fin 3 → ℝ) × ℝ → ℝ × ℝ),
      IsCombinatorialManifoldWithBoundary 2 K ∧
      IsPLHomeomorphOn φ (stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1) K.space ∧
      frontier K.space = φ '' (stdSimplexBoundary 2 ×ˢ ({0, 1} : Set ℝ)) ∧
      MapsTo φ (stdSimplexBoundary 2 ×ˢ Ioo (0 : ℝ) 1) (interior K.space) := by
  obtain ⟨P, φ, hP, hφ⟩ := exists_planar_pl_model
  obtain ⟨K, hKfin, hKspace⟩ := hP.exists_simplicialComplex
  letI : Finite K.faces := hKfin.to_subtype
  have hφK : IsPLHomeomorphOn φ (stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1) K.space :=
    hKspace.symm ▸ hφ
  obtain ⟨hK, hKbd⟩ := finite_manifold_and_boundary_of_standard_annulus K hφK
  have hfront : frontier K.space =
      φ '' (stdSimplexBoundary 2 ×ˢ ({0, 1} : Set ℝ)) :=
    (frontier_space_eq_boundaryComplex_space_of_finrank
      (by simp [Module.finrank_prod]) K hK).trans hKbd
  refine ⟨K, inferInstance, φ, hK, hφK, hfront, ?_⟩
  intro p hp
  have hpA : p ∈ stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1 :=
    ⟨hp.1, hp.2.1.le, hp.2.2.le⟩
  apply (mem_interior_iff_notMem_frontier (hφK.bijOn.mapsTo hpA)).mpr
  rw [hfront]
  rintro ⟨q, hq, heq⟩
  have hqA : q ∈ stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1 := by
    rcases hq.2 with h0 | h1
    · exact ⟨hq.1, by rw [h0]; norm_num⟩
    · exact ⟨hq.1, by rw [h1]; norm_num⟩
  have hqp : q = p := hφK.bijOn.injOn hqA hpA heq
  subst q
  rcases hq.2 with h0 | h1
  · exact (ne_of_gt hp.2.1) h0
  · exact (ne_of_lt hp.2.2) h1

end RauzyN4.PlanarAnnulusSource
