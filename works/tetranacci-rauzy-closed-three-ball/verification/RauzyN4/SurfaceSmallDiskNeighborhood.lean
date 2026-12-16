import RauzyN4.PinnedLoopCompatible

/-!
A compact disk in the intrinsic interior of an actual finite PL
surface has an actual larger disk in every prescribed open
neighborhood.  The construction first produces a small actual finite
surface neighborhood, then takes the derived neighborhood of the
actual triangulated disk.  No disk neighborhood or enlargement is an
input.
-/

noncomputable section
open Set Topology Classical Filter
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear

namespace RauzyN4.SurfaceSmallDiskNeighborhood

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]

private theorem boundaryComplex_eq_canonical
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (d : DecidableEq F) (n : ℕ) (K : Geometry.SimplicialComplex ℝ F) :
    @boundaryComplex F _ _ d n K = @boundaryComplex F _ _ (Classical.decEq F) n K :=
  congrArg (fun d' : DecidableEq F => @boundaryComplex F _ _ d' n K)
    (Subsingleton.elim d (Classical.decEq F))

theorem exists_actual_neighborhood
    (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces]
    (hK : IsCombinatorialManifoldWithBoundary 2 K)
    {D U : Set E} (hD : IsPLBall 2 D)
    (hDK : D ⊆ K.space \ (boundaryComplex 2 K).space)
    (hU : IsOpen U) (hDU : D ⊆ U) :
    ∃ (M : Geometry.SimplicialComplex ℝ E) (hMfin : M.faces.Finite),
      letI : Finite M.faces := hMfin.to_subtype
      IsPLBall 2 M.space ∧ M.space ⊆ K.space \ (boundaryComplex 2 K).space ∧
      M.space ⊆ U ∧ D ⊆ M.space \ (boundaryComplex 2 M).space ∧
      ∀ x ∈ D, M.space ∈ 𝓝[K.space] x := by
  classical
  letI : DecidableEq E := Classical.decEq _
  letI : Finite (boundaryComplex 2 K).faces :=
    (boundaryComplex_faces_finite 2 K).to_subtype
  let O := U \ (boundaryComplex 2 K).space
  have hO : IsOpen O := hU.sdiff (isPolyhedron_space (boundaryComplex 2 K)).isClosed
  have hDO : D ⊆ O := fun x hx => ⟨hDU hx, (hDK hx).2⟩
  obtain ⟨K', L, hK', hK'fin, hLK', hL, hLO, hLnhds⟩ :=
    hK.exists_isSubdivision_neighborhood hD.isPolyhedron.isCompact
      (fun _ hx => (hDK hx).1) hO hDO
  letI : Finite L.faces := (hK'fin.subset hLK').to_subtype
  have hLK : L.space ⊆ K.space :=
    (space_mono_of_faces_subset hLK').trans hK'.space_eq.subset
  have hDL : D ⊆ L.space := fun x hx =>
    mem_of_mem_nhdsWithin (hDK hx).1 (hLnhds x hx)
  obtain ⟨R, A, P, φ, ψ, hR, hRfin, hAR, hAfin, hAD, hPfin, hP, hIso, -⟩ :=
    exists_isSubdivision_subcomplex_isGlueIso_planar L hD hDL
  letI : Finite R.faces := hRfin.to_subtype
  letI : Finite A.faces := hAfin.to_subtype
  letI : Finite P.faces := hPfin.to_subtype
  let M := PiecewiseLinear.derivedNeighborhood R A
  have hMfin : M.faces.Finite := derivedNeighborhood_faces_finite R A
  letI : Finite M.faces := hMfin.to_subtype
  have hRm : IsCombinatorialManifoldWithBoundary 2 R := hL.of_isSubdivision hR
  have hM : IsPLBall 2 M.space :=
    hRm.isPLBall_derivedNeighborhood_of_isGlueIso_planar_subcomplex_in_surface hAR hP hIso
  have hMR : M.space ⊆ R.space := derivedNeighborhood_space_subset R A
  have hML : M.space ⊆ L.space := hMR.trans hR.space_eq.subset
  have hMK : M.space ⊆ K.space := hML.trans hLK
  have hAM : A.space ⊆ M.space := by
    rw [← iUnion_derivedNeighborhoodCell_space R A hAR]
    exact space_subset_iUnion_derivedNeighborhoodCell_space R A hAR
  have hDM : D ⊆ M.space := hAD.symm.subset.trans hAM
  have hnhdsL (x : E) (hx : x ∈ D) : M.space ∈ 𝓝[L.space] x := by
    rw [← hR.space_eq]
    exact derivedNeighborhood_mem_nhdsWithin hAR (hAD.symm.subset hx)
  have hnhds (x : E) (hx : x ∈ D) : M.space ∈ 𝓝[K.space] x := by
    have hle : 𝓝[K.space] x ≤ 𝓝[L.space] x :=
      le_inf nhdsWithin_le_nhds (Filter.le_principal_iff.mpr (hLnhds x hx))
    exact hle (hnhdsL x hx)
  have hDint : D ⊆ M.space \ (boundaryComplex 2 M).space := by
    intro x hx
    refine ⟨hDM hx, ?_⟩
    intro hxB
    exact (hDK hx).2
      ((mem_boundaryComplex_space_iff_of_space_mem_nhdsWithin K M hK
        hM.isCombinatorialManifoldWithBoundary hMK (hDM hx) (hnhds x hx)).mp hxB)
  exact ⟨M, hMfin, hM,
    (fun x hx => ⟨hMK hx, (hLO (hML hx)).2⟩),
    (fun x hx => (hLO (hML hx)).1), hDint, hnhds⟩

/-- A planar parameter for the actual enlarged disk, together with
the literal preimage of the original disk in its planar interior.
This is used to combine a local seam disk with the separate source
of the original spanning disk. -/
theorem exists_actual_planar_neighborhood
    (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces]
    (hK : IsCombinatorialManifoldWithBoundary 2 K)
    {D U : Set E} (hD : IsPLBall 2 D)
    (hDK : D ⊆ K.space \ (boundaryComplex 2 K).space)
    (hU : IsOpen U) (hDU : D ⊆ U) :
    ∃ (M : Geometry.SimplicialComplex ℝ E)
      (P : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin 2)))
      (f : EuclideanSpace ℝ (Fin 2) → E),
      M.faces.Finite ∧ P.faces.Finite ∧ IsPLBall 2 M.space ∧ IsPLBall 2 P.space ∧
      IsPLHomeomorphOn f P.space M.space ∧
      M.space ⊆ K.space \ (boundaryComplex 2 K).space ∧ M.space ⊆ U ∧
      D ⊆ M.space ∧ P.space ∩ f ⁻¹' D ⊆ interior P.space ∧
      ∀ x ∈ D, M.space ∈ 𝓝[K.space] x := by
  classical
  letI : DecidableEq E := Classical.decEq _
  letI : DecidableEq (EuclideanSpace ℝ (Fin 2)) := Classical.decEq _
  obtain ⟨M, hMfin, hM, hMK, hMU, hDint, hnhds⟩ :=
    exists_actual_neighborhood K hK hD hDK hU hDU
  letI : Finite M.faces := hMfin.to_subtype
  obtain ⟨A, P, φ, ψ, hA, hAfin, hPfin, hP, hIso⟩ :=
    exists_isSubdivision_isGlueIso_planar M hM
  letI : Finite A.faces := hAfin.to_subtype
  letI : Finite P.faces := hPfin.to_subtype
  let f : EuclideanSpace ℝ (Fin 2) → E := simplicialMap P ψ
  have hf : IsPLHomeomorphOn f P.space M.space := by
    rw [← hA.space_eq]
    exact hIso.symm.isPLHomeomorphOn
  have hfront : frontier P.space = (boundaryComplex 2 P).space := by
    have hh := frontier_space_eq_boundaryComplex_space_of_finrank (by simp) P
      hP.isCombinatorialManifoldWithBoundary
    simpa only [boundaryComplex_eq_canonical] using hh
  have hbd : f '' (boundaryComplex 2 P).space = (boundaryComplex 2 M).space := by
    have hh := (boundaryComplex_space_of_isPLHomeomorphOn P M
      hP.isCombinatorialManifoldWithBoundary hf).symm
    simpa only [boundaryComplex_eq_canonical] using hh
  refine ⟨M, P, f, hMfin, hPfin, hM, hP, hf, hMK, hMU,
    (fun _ hx => (hDint hx).1), ?_, hnhds⟩
  rintro x ⟨hxP, hxD⟩
  apply (mem_interior_iff_notMem_frontier hxP).mpr
  intro hxB
  exact (hDint hxD).2 (hbd.subset (mem_image_of_mem f (hfront.subset hxB)))

end RauzyN4.SurfaceSmallDiskNeighborhood
