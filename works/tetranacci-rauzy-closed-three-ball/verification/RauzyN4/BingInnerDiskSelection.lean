import RauzyN4.BingPlanarInnerDisk
import RauzyN4.AnnulusBandUniqueness

/-!
Select an actual inner PL disk from a collar-shaped submanifold of a PL
disk.  The inner disk is produced by the paid planar Jordan theorem.  Its
intersection with the collar is then proved from connectedness and density
of the collar's manifold interior, rather than assumed as a disk input.
-/

noncomputable section
open Set Topology Classical
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear

namespace RauzyN4.BingInnerDiskSelection

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]

/-- A connected surface neighborhood of the old boundary, with a disjoint
new boundary circle J, leaves an actual PL disk meeting it exactly in J. -/
theorem exists_inner_disk_of_boundary_band
    (S Q : Geometry.SimplicialComplex ℝ E) [Finite S.faces] [Finite Q.faces]
    (hS : IsPLBall 2 S.space)
    (hQ : IsCombinatorialManifoldWithBoundary 2 Q)
    (hconn : IsPreconnected Q.space) (hQS : Q.space ⊆ S.space)
    {J : Set E} (hJ : IsPLSphere 1 J)
    (hboundary : (boundaryComplex 2 Q).space = (boundaryComplex 2 S).space ∪ J)
    (hdis : Disjoint J (boundaryComplex 2 S).space) :
    ∃ (D : Set E) (r : (Fin 3 → ℝ) → E),
      IsPLHomeomorphOn r (stdSimplex ℝ (Fin 3)) D ∧ D ⊆ S.space ∧
      r '' stdSimplexBoundary 2 = J ∧ D ∩ Q.space = J ∧
      Disjoint D (boundaryComplex 2 S).space := by
  obtain ⟨s, hs⟩ := hS
  have hSbd : (boundaryComplex 2 S).space = s '' stdSimplexBoundary 2 := by
    rw [boundaryComplex_space_of_isPLHomeomorphOn_stdSimplex S hs,
      simplexBoundary_stdVertices_space]
  have hCQ : (boundaryComplex 2 S).space ⊆ Q.space :=
    (subset_union_left.trans hboundary.symm.subset).trans (boundaryComplex_space_subset 2 Q)
  have hJQ : J ⊆ Q.space :=
    (subset_union_right.trans hboundary.symm.subset).trans (boundaryComplex_space_subset 2 Q)
  obtain ⟨R, D, r, hR, hr, hcover, hmeet, hrbd, hCR⟩ :=
    BingPlanarInnerDisk.exists_disk_complement_of_circle hs hJ (hJQ.trans hQS) (by rwa [← hSbd])
  have hD : IsPLBall 2 D := ⟨r, hr⟩
  have hCR' : (boundaryComplex 2 S).space ⊆ R := hSbd.subset.trans hCR
  have hDdis : Disjoint D (boundaryComplex 2 S).space := by
    apply disjoint_left.mpr
    intro x hxD hxC
    exact disjoint_left.mp hdis (hmeet.subset ⟨hCR' hxC, hxD⟩) hxC
  have hCnonempty : (boundaryComplex 2 S).space.Nonempty := by
    rw [hSbd]
    exact hs.isPLSphere_image_stdSimplexBoundary.isConnected.nonempty
  have hQconnected : IsConnected Q.space := ⟨hCnonempty.mono hCQ, hconn⟩
  have hQint := (hQ.isConnected_sdiff_boundaryComplex_space hQconnected).isPreconnected
  have hQcover : Q.space \ (boundaryComplex 2 Q).space ⊆ R ∪ D :=
    sdiff_subset.trans (hQS.trans hcover.symm.subset)
  have hQsep : (Q.space \ (boundaryComplex 2 Q).space) ∩ (R ∩ D) = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro x hx
    exact hx.1.2 (hboundary.symm.subset (Or.inr (hmeet.subset hx.2)))
  have hQR : Q.space ⊆ R := by
    rcases isPreconnected_iff_subset_of_disjoint_closed.mp hQint R D
        hR.isClosed hD.isPolyhedron.isClosed hQcover hQsep with hleft | hright
    · exact hQ.space_subset_closure_sdiff_boundaryComplex_space.trans
        (closure_minimal hleft hR.isClosed)
    · have hQD : Q.space ⊆ D :=
        hQ.space_subset_closure_sdiff_boundaryComplex_space.trans
          (closure_minimal hright hD.isPolyhedron.isClosed)
      obtain ⟨x, hx⟩ := hs.isPLSphere_image_stdSimplexBoundary.isConnected.nonempty
      have hxC : x ∈ (boundaryComplex 2 S).space := hSbd.symm.subset hx
      exact (disjoint_left.mp hDdis (hQD (hCQ hxC)) hxC).elim
  refine ⟨D, r, hr, subset_union_right.trans hcover.subset, hrbd, ?_, hDdis⟩
  apply Subset.antisymm
  · intro x hx
    exact hmeet.subset ⟨hQR hx.2, hx.1⟩
  · intro x hx
    exact ⟨(hmeet.symm.subset hx).2, hJQ hx⟩

/-- The image of the modified core is avoided by the actual tube. Outside
that core the original map is fixed, so the selected inner disk meets the
tube only on its new rim, and that complete rim remains fixed. -/
theorem filling_trace_of_fixed_outside_core
    {S D N J K : Set E} {f : E → E}
    (hDS : D ⊆ S) (hDN : D ∩ N = J)
    (hfix : EqOn f id (S \ K))
    (hNK : Disjoint N K) (hNfK : Disjoint N (f '' K)) :
    (f '' D) ∩ N ⊆ J ∧ EqOn f id J := by
  constructor
  · rintro y ⟨⟨x, hxD, rfl⟩, hfxN⟩
    by_cases hxK : x ∈ K
    · exact (disjoint_left.mp hNfK hfxN (mem_image_of_mem f hxK)).elim
    · have heq : f x = x := hfix ⟨hDS hxD, hxK⟩
      rw [heq] at hfxN ⊢
      exact hDN.subset ⟨hxD, hfxN⟩
  · intro x hxJ
    obtain ⟨hxD, hxN⟩ := hDN.symm.subset hxJ
    exact hfix ⟨hDS hxD, fun hxK => disjoint_left.mp hNK hxN hxK⟩

end RauzyN4.BingInnerDiskSelection
