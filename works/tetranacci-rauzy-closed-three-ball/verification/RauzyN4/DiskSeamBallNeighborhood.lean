import RauzyN4.PinnedLoopCompatible

/-!
A single actual three-ball neighbourhood of an embedded disk, together
with its actual intersection with a specified surface.  The surface
trace is a finite PL surface produced by the same derived subdivision.
This works in arbitrary finite-dimensional ambient space, including the
ambient space of the actual partial double.
-/
noncomputable section

open Set Topology Classical
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear

namespace RauzyN4.DiskSeamBallNeighborhood

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]

/-- Both the ball and its surface trace are made internally.  The last
conclusions record the exact intrinsic boundary germs along the original
disk and along its actual intersection with the original surface. -/
theorem exists_ball_and_actual_surface_trace
    (K F : Geometry.SimplicialComplex ℝ E) [Finite K.faces] [Finite F.faces]
    (hK : IsCombinatorialManifoldWithBoundary 3 K)
    (hF : IsCombinatorialManifoldWithBoundary 2 F) (hFK : F.space ⊆ K.space)
    {D : Set E} (hD : IsPLBall 2 D) (hDK : D ⊆ K.space) :
    ∃ N L : Geometry.SimplicialComplex ℝ E,
      N.faces.Finite ∧ L.faces.Finite ∧ IsPLBall 3 N.space ∧
      IsCombinatorialManifoldWithBoundary 2 L ∧
      D ⊆ N.space ∧ N.space ⊆ K.space ∧
      N.space ∩ F.space = L.space ∧
      (∀ x ∈ D, N.space ∈ 𝓝[K.space] x) ∧
      (∀ x ∈ D, x ∈ (boundaryComplex 3 N).space ↔
        x ∈ (boundaryComplex 3 K).space) ∧
      (∀ x ∈ D ∩ F.space, L.space ∈ 𝓝[F.space] x) ∧
      ∀ x ∈ D ∩ F.space, x ∈ (boundaryComplex 2 L).space ↔
        x ∈ (boundaryComplex 2 F).space := by
  classical
  obtain ⟨K₀, hK₀, hK₀fin, hF₀⟩ :=
    exists_isSubdivision_restrict_isSubdivision K F hFK
  letI : Finite K₀.faces := hK₀fin.to_subtype
  let F₀ := restrict K₀ F.space
  have hF₀K₀ : F₀.faces ⊆ K₀.faces := restrict_faces_subset K₀ F.space
  letI : Finite F₀.faces := (hK₀fin.subset hF₀K₀).to_subtype
  have hF₀space : F₀.space = F.space := hF₀.space_eq
  have hF₀man : IsCombinatorialManifoldWithBoundary 2 F₀ := hF.of_isSubdivision hF₀
  have hDK₀ : D ⊆ K₀.space := by rw [hK₀.space_eq]; exact hDK
  obtain ⟨R, A, hR, hRfin, hAR, hAfin, hAD, hNball, hDN, hNK₀, hnhds₀⟩ :=
    (hK.of_isSubdivision hK₀).exists_isPLBall_derivedNeighborhood_disk hD hDK₀
  letI : Finite R.faces := hRfin.to_subtype
  letI : Finite A.faces := hAfin.to_subtype
  let Fᵣ := restrict R F₀.space
  have hFᵣR : Fᵣ.faces ⊆ R.faces := restrict_faces_subset R F₀.space
  letI : Finite Fᵣ.faces := (hRfin.subset hFᵣR).to_subtype
  have hFᵣ : IsSubdivision Fᵣ F₀ := hR.restrict F₀ hF₀K₀
  have hFᵣspace : Fᵣ.space = F.space := hFᵣ.space_eq.trans hF₀space
  let N := PiecewiseLinear.derivedNeighborhood R A
  let L := PiecewiseLinear.derivedNeighborhood Fᵣ A
  have hNfin : N.faces.Finite := derivedNeighborhood_faces_finite R A
  have hLfin : L.faces.Finite := derivedNeighborhood_faces_finite Fᵣ A
  letI : Finite N.faces := hNfin.to_subtype
  letI : Finite L.faces := hLfin.to_subtype
  have hNm : IsCombinatorialManifoldWithBoundary 3 N :=
    hNball.isCombinatorialManifoldWithBoundary
  have hLm : IsCombinatorialManifoldWithBoundary 2 L :=
    (hF₀man.of_isSubdivision hFᵣ).derivedNeighborhood A
  have hNK : N.space ⊆ K.space := hNK₀.trans hK₀.space_eq.subset
  have htrace : N.space ∩ F.space = L.space := by
    rw [← hFᵣspace]
    exact derivedNeighborhood_space_inter_subcomplex R Fᵣ A hFᵣR
  have hLF : L.space ⊆ F.space := by
    rw [← htrace]
    exact inter_subset_right
  have hnhds : ∀ x ∈ D, N.space ∈ 𝓝[K.space] x := by
    intro x hx
    have h := hnhds₀ x hx
    rwa [hK₀.space_eq] at h
  have hLnhds : ∀ x ∈ D ∩ F.space, L.space ∈ 𝓝[F.space] x := by
    intro x hx
    rw [← htrace]
    exact Filter.inter_mem ((nhdsWithin_mono x hFK) (hnhds x hx.1))
      self_mem_nhdsWithin
  refine ⟨N, L, hNfin, hLfin, hNball, hLm, hDN, hNK, htrace, hnhds, ?_,
    hLnhds, ?_⟩
  · intro x hx
    exact mem_boundaryComplex_space_iff_of_space_mem_nhdsWithin K N hK hNm
      hNK (hDN hx) (hnhds x hx)
  · intro x hx
    have hxL : x ∈ L.space := htrace.subset ⟨hDN hx.1, hx.2⟩
    exact mem_boundaryComplex_space_iff_of_space_mem_nhdsWithin F L hF hLm
      hLF hxL (hLnhds x hx)

end RauzyN4.DiskSeamBallNeighborhood
