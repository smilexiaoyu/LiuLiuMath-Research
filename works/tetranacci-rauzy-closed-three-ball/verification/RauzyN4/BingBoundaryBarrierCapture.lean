import RauzyN4.MarkedNullBoundaryDisk
import DifferentialGeometry.Topology.PiecewiseLinear.BoundaryComplement
import DifferentialGeometry.Topology.PiecewiseLinear.ManifoldComplement
import DifferentialGeometry.Topology.PiecewiseLinear.ManifoldSubcomplexBoundary
import DifferentialGeometry.Topology.PiecewiseLinear.SeparatingSurface
import DifferentialGeometry.Topology.PiecewiseLinear.BallHomotopy

/-!
Capture a singular filling in a small actual three-manifold with its
prescribed circle on the actual boundary, using an explicit one-sided
boundary barrier. The barrier is an input finite PL three-manifold B.
The filling may touch the boundary of B, but must avoid its interior.

This file constructs the containing manifold; it does not assume one.
It does not construct B from a collar, nor assert that an arbitrary
nullhomotopic interior knot has such a barrier.
-/

noncomputable section
open Set Topology Classical
open scoped ContinuousMap
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear

namespace RauzyN4.BingBoundaryBarrierCapture

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]

/-- An arbitrary compact set C meeting an actual barrier B only in its
boundary has arbitrarily small finite manifold neighborhoods on the
complementary side. Every prescribed subset J of C in the boundary of B
remains on the actual boundary of the new neighborhood. The entire trace
of B in the new neighborhood is also on that actual boundary. -/
theorem exists_manifold_neighborhood_of_boundary_barrier
    (hdim : Module.finrank ℝ E = 3)
    (B : Geometry.SimplicialComplex ℝ E) [Finite B.faces]
    (hB : IsCombinatorialManifoldWithBoundary 3 B)
    {C J U : Set E} (hC : IsCompact C) (hU : IsOpen U) (hCU : C ⊆ U)
    (hJC : J ⊆ C) (hJB : J ⊆ (boundaryComplex 3 B).space)
    (hcontact : C ∩ B.space ⊆ (boundaryComplex 3 B).space) :
    ∃ (K : Geometry.SimplicialComplex ℝ E) (hKfin : K.faces.Finite),
      letI := hKfin.to_subtype
      IsCombinatorialManifoldWithBoundary 3 K ∧ IsOrientable 3 K ∧
      K.space ⊆ U ∧ C ⊆ K.space ∧ J ⊆ (boundaryComplex 3 K).space ∧
      K.space ∩ B.space ⊆ (boundaryComplex 3 K).space := by
  obtain ⟨M, hMfin, hM, hCM, -⟩ :=
    exists_isCombinatorialManifoldWithBoundary_neighborhood hdim
      (hC.union (isPolyhedron_space B).isCompact) isOpen_univ (subset_univ _)
  letI : Finite M.faces := hMfin.to_subtype
  have hBint : B.space ⊆ interior M.space := subset_union_right.trans hCM
  have hBM : B.space ⊆ M.space := hBint.trans interior_subset
  have hBdis : Disjoint B.space (boundaryComplex 3 M).space := by
    apply disjoint_left.mpr
    intro x hxB hxBd
    apply disjoint_left.mp disjoint_interior_frontier (hBint hxB)
    rwa [frontier_space_eq_boundaryComplex_space_of_finrank hdim M hM]
  obtain ⟨T, hT, hTfin, hTB⟩ :=
    exists_isSubdivision_restrict_isSubdivision M B hBM
  letI : Finite T.faces := hTfin.to_subtype
  let A := restrict T B.space
  letI : Finite A.faces := (restrict_faces_finite T B.space).to_subtype
  have hTm : IsCombinatorialManifoldWithBoundary 3 T := hM.of_isSubdivision hT
  have hAspace : A.space = B.space := hTB.space_eq
  have hAm : IsCombinatorialManifoldWithBoundary 3 A := hB.of_isSubdivision hTB
  have hAT : A.faces ⊆ T.faces := restrict_faces_subset T B.space
  have hAdis : Disjoint A.space (boundaryComplex 3 T).space := by
    rw [hAspace, boundaryComplex_space_of_isSubdivision M T hM hT]
    exact hBdis
  have hemptyTrace : IsCombinatorialManifoldWithBoundary 2
      (restrict A (boundaryComplex 3 T).space) := by
    intro v hv
    have hvA : v ∈ A.space := A.convexHull_subset_space hv.1 (by simp)
    have hvBd : v ∈ (boundaryComplex 3 T).space := hv.2 (by simp)
    exact (disjoint_left.mp hAdis hvA hvBd).elim
  let R := subcomplexGeneratedBy T A.facesᶜ
  letI : Finite R.faces := (subcomplexGeneratedBy_faces_finite T A.facesᶜ).to_subtype
  have hRm : IsCombinatorialManifoldWithBoundary 3 R :=
    hTm.complement T A hAm hAT hemptyTrace
  have hRspace : R.space = closure (M.space \ B.space) := by
    dsimp only [R]
    rw [← closure_space_sdiff_space_eq_subcomplexGeneratedBy T T A
      Subset.rfl hAT, hT.space_eq, hAspace]
  have hBbdR : (boundaryComplex 3 B).space ⊆ (boundaryComplex 3 R).space := by
    intro x hxB
    change x ∈ (boundaryComplex 3 (subcomplexGeneratedBy T A.facesᶜ)).space
    rw [boundaryComplex_complement_space T A hTm hAm hAT hRm]
    apply Or.inr
    apply subset_closure
    refine ⟨?_, ?_⟩
    · rw [boundaryComplex_space_of_isSubdivision B A hB hTB]
      exact hxB
    · intro hxT
      apply disjoint_left.mp hAdis ?_ hxT
      rw [hAspace]
      exact boundaryComplex_space_subset 3 B hxB
  have hCR : C ⊆ R.space := by
    intro x hxC
    by_cases hxB : x ∈ B.space
    · exact boundaryComplex_space_subset 3 R (hBbdR (hcontact ⟨hxC, hxB⟩))
    · rw [hRspace]
      exact subset_closure ⟨interior_subset (hCM (Or.inl hxC)), hxB⟩
  have hRtrace : R.space ∩ B.space ⊆ (boundaryComplex 3 R).space := by
    intro x hx
    exact inter_space_complement_subset_boundaryComplex M B R hM hB hBM hRm hRspace
      ⟨hx.2, hx.1⟩
  obtain ⟨T', K, hT', hT'fin, hKT', hKm, hKU, hKnhds⟩ :=
    hRm.exists_isSubdivision_neighborhood hC hCR hU hCU
  have hKfin : K.faces.Finite := hT'fin.subset hKT'
  letI : Finite K.faces := hKfin.to_subtype
  have hKR : K.space ⊆ R.space := hT'.space_eq ▸ space_mono_of_faces_subset hKT'
  have hCK : C ⊆ K.space := fun x hx =>
    mem_of_mem_nhdsWithin (hCR hx) (hKnhds x hx)
  have hmon : K.space ∩ (boundaryComplex 3 R).space ⊆ (boundaryComplex 3 K).space :=
    inter_boundaryComplex_space_subset_of_subset R K hRm hKm hKR
  obtain ⟨V, -, hVcard, hKV⟩ := exists_affineIndependent_openSimplex_superset 3 hdim
    (isPolyhedron_space K).isCompact.isBounded
  have hKo : IsOrientable 3 K := isOrientable_of_space_subset_convexHull K hKm V hVcard
    (hKV.trans (openSimplex_subset_convexHull V))
  refine ⟨K, hKfin, hKm, hKo, hKU, hCK, ?_, ?_⟩
  · intro x hxJ
    exact hmon ⟨hCK (hJC hxJ), hBbdR (hJB hxJ)⟩
  · intro x hx
    exact hmon ⟨hx.1, hRtrace ⟨hKR hx.1, hx.2⟩⟩

/-- The exact boundary parameter of a continuous singular disk is null in
the containing manifold. Contractibility is used only for the source disk. -/
theorem nullhomotopic_boundary_parameter_of_filling
    (K : Geometry.SimplicialComplex ℝ E)
    {J : Set E} {gamma f : (Fin 3 → ℝ) → E}
    (hgamma : IsPLHomeomorphOn gamma (stdSimplexBoundary 2) J)
    (hJbd : J ⊆ (boundaryComplex 3 K).space)
    (hf : ContinuousOn f (stdSimplex ℝ (Fin 3)))
    (hfK : MapsTo f (stdSimplex ℝ (Fin 3)) K.space)
    (hfix : EqOn f gamma (stdSimplexBoundary 2)) :
    (MarkedNullBoundaryDisk.boundaryParameterMap K hgamma hJbd).Nullhomotopic := by
  letI : ContractibleSpace (stdSimplex ℝ (Fin 3)) :=
    (isPLBall_stdSimplex 2).contractibleSpace
  let F : C(stdSimplex ℝ (Fin 3), K.space) :=
    ⟨fun z => ⟨f z, hfK z.property⟩, hf.domRestrict.subtype_mk _⟩
  let i : C(stdSimplexBoundary 2, stdSimplex ℝ (Fin 3)) :=
    ContinuousMap.inclusion (fun _ hz => hz.1)
  have hFi : F.comp i = MarkedNullBoundaryDisk.boundaryParameterMap K hgamma hJbd := by
    ext z
    exact hfix z.property
  have hnull := ((id_nullhomotopic (stdSimplex ℝ (Fin 3))).comp_right F).comp_left i
  change (F.comp i).Nullhomotopic at hnull
  rwa [hFi] at hnull

/-- Construct the exact input manifold for the marked-boundary Dehn
consumer from a continuous singular disk and a genuine boundary barrier.
The construction is relative to any prescribed open U containing the
whole singular image; no initial containing manifold is assumed. -/
theorem exists_controlled_manifold_for_filling
    (hdim : Module.finrank ℝ E = 3)
    (B : Geometry.SimplicialComplex ℝ E) [Finite B.faces]
    (hB : IsCombinatorialManifoldWithBoundary 3 B)
    {J U : Set E} {gamma f : (Fin 3 → ℝ) → E}
    (hgamma : IsPLHomeomorphOn gamma (stdSimplexBoundary 2) J)
    (hf : ContinuousOn f (stdSimplex ℝ (Fin 3)))
    (hU : IsOpen U) (hfU : MapsTo f (stdSimplex ℝ (Fin 3)) U)
    (hfix : EqOn f gamma (stdSimplexBoundary 2))
    (hJB : J ⊆ (boundaryComplex 3 B).space)
    (hcontact : (f '' stdSimplex ℝ (Fin 3)) ∩ B.space ⊆
      (boundaryComplex 3 B).space) :
    ∃ (K : Geometry.SimplicialComplex ℝ E) (hKfin : K.faces.Finite),
      letI := hKfin.to_subtype
      IsCombinatorialManifoldWithBoundary 3 K ∧ IsOrientable 3 K ∧
      K.space ⊆ U ∧ MapsTo f (stdSimplex ℝ (Fin 3)) K.space ∧
      K.space ∩ B.space ⊆ (boundaryComplex 3 K).space ∧
      ∃ hJbd : J ⊆ (boundaryComplex 3 K).space,
        (MarkedNullBoundaryDisk.boundaryParameterMap K hgamma hJbd).Nullhomotopic := by
  have hC : IsCompact (f '' stdSimplex ℝ (Fin 3)) :=
    (isCompact_stdSimplex ℝ (Fin 3)).image_of_continuousOn hf
  have hJC : J ⊆ f '' stdSimplex ℝ (Fin 3) := by
    intro y hy
    obtain ⟨z, hz, rfl⟩ := hgamma.bijOn.surjOn hy
    exact ⟨z, hz.1, hfix hz⟩
  obtain ⟨K, hKfin, hKm, hKo, hKU, hCK, hJbd, htrace⟩ :=
    exists_manifold_neighborhood_of_boundary_barrier hdim B hB hC hU hfU.image_subset
      hJC hJB hcontact
  letI : Finite K.faces := hKfin.to_subtype
  have hfK : MapsTo f (stdSimplex ℝ (Fin 3)) K.space :=
    fun z hz => hCK (mem_image_of_mem f hz)
  exact ⟨K, hKfin, hKm, hKo, hKU, hfK, htrace, hJbd,
    nullhomotopic_boundary_parameter_of_filling K hgamma hJbd hf hfK hfix⟩

/-- Controlled Dehn repair on the complementary side of an actual
boundary barrier. The embedded disk has precisely the prescribed
parameters and meets the entire barrier only in the prescribed circle. -/
theorem exists_controlled_disk_of_boundary_barrier
    (hdim : Module.finrank ℝ E = 3)
    (B : Geometry.SimplicialComplex ℝ E) [Finite B.faces]
    (hB : IsCombinatorialManifoldWithBoundary 3 B)
    {J U : Set E} {gamma f : (Fin 3 → ℝ) → E}
    (hgamma : IsPLHomeomorphOn gamma (stdSimplexBoundary 2) J)
    (hf : ContinuousOn f (stdSimplex ℝ (Fin 3)))
    (hU : IsOpen U) (hfU : MapsTo f (stdSimplex ℝ (Fin 3)) U)
    (hfix : EqOn f gamma (stdSimplexBoundary 2))
    (hJB : J ⊆ (boundaryComplex 3 B).space)
    (hcontact : (f '' stdSimplex ℝ (Fin 3)) ∩ B.space ⊆
      (boundaryComplex 3 B).space) :
    ∃ (D : Set E) (r : (Fin 3 → ℝ) → E),
      IsPLHomeomorphOn r (stdSimplex ℝ (Fin 3)) D ∧ D ⊆ U ∧
      D ∩ B.space = J ∧ EqOn r gamma (stdSimplexBoundary 2) := by
  obtain ⟨K, hKfin, hKm, hKo, hKU, -, htrace, hJbd, hnull⟩ :=
    exists_controlled_manifold_for_filling hdim B hB hgamma hf hU hfU hfix hJB hcontact
  letI : Finite K.faces := hKfin.to_subtype
  obtain ⟨D, r, hr, hDK, hproper, hrfix⟩ :=
    MarkedNullBoundaryDisk.exists_proper_disk_of_null_boundary_parameter
      K hKm hKo hgamma hJbd hnull
  refine ⟨D, r, hr, hDK.trans hKU, ?_, hrfix⟩
  apply Subset.antisymm
  · intro x hx
    exact hproper.subset ⟨hx.1, htrace ⟨hDK hx.1, hx.2⟩⟩
  · intro x hx
    exact ⟨(hproper.symm.subset hx).1, boundaryComplex_space_subset 3 B (hJB hx)⟩

end RauzyN4.BingBoundaryBarrierCapture
