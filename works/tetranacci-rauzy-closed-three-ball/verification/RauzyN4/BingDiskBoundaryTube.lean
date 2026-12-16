import RauzyN4.RelativeAnnulusBoundaryTrace
import RauzyN4.BingBoundaryBarrierCapture

/-!
An actual ambient tube around the boundary of an embedded PL disk.

The ambient three-manifold is constructed, not supplied as a barrier.
The common derived neighborhood retains the exact surface trace.  The
relative trace formula distinguishes the original disk boundary, which
lies in the ambient interior, from the other rim, which lies on the
actual boundary of the ambient three-manifold.

This module does not claim that a singular filling has a clean collar.
That condition is used only by subsequent applications, after this
independent geometric producer has supplied the actual tube.
-/

noncomputable section
open Set Topology Classical
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear

namespace RauzyN4.BingDiskBoundaryTube

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]

/-- Make a single compatible sufficiently fine subdivision for a
polyhedral core and its containing surface.  This small constructor uses
the accepted subdivision and derived-neighborhood APIs directly; it does
not import the separate unpinned common-circle module. -/
theorem exists_common_derivedNeighborhood_with_surface_trace
    (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces]
    {J S U : Set E} (hJ : IsPolyhedron J) (hS : IsPolyhedron S)
    (hJK : J ⊆ K.space) (hSK : S ⊆ K.space) (hJS : J ⊆ S)
    (hU : IsOpen U) (hJU : J ⊆ U) :
    ∃ R L P : Geometry.SimplicialComplex ℝ E,
      R.faces.Finite ∧ L.faces.Finite ∧ P.faces.Finite ∧
      IsSubdivision R K ∧ L.space = J ∧ P.space = S ∧
      P.faces ⊆ R.faces ∧ L.faces ⊆ P.faces ∧
      (derivedNeighborhood R L).space ⊆ U ∧
      (derivedNeighborhood R L).space ∈ nhdsSetWithin J K.space ∧
      (derivedNeighborhood R L).space ∩ S = (derivedNeighborhood P L).space := by
  obtain ⟨K0, hK0, hK0fin, hS0space⟩ :=
    exists_isSubdivision_restrict_space K hS hSK
  letI : Finite K0.faces := hK0fin.to_subtype
  have hJK0 : J ⊆ K0.space := hJK.trans hK0.space_eq.symm.subset
  obtain ⟨R0, hR0, hR0fin, hJspace⟩ :=
    exists_isSubdivision_restrict_space K0 hJ hJK0
  letI : Finite R0.faces := hR0fin.to_subtype
  let L0 := restrict R0 J
  let T0 := restrict K0 S
  let Q0 := restrict R0 T0.space
  have hQ0sub : IsSubdivision Q0 T0 :=
    hR0.restrict T0 (restrict_faces_subset K0 S)
  have hQ0space : Q0.space = S := hQ0sub.space_eq.trans hS0space
  obtain ⟨delta, hdelta, hthick⟩ := hJ.isCompact.exists_cthickening_subset_open hU hJU
  obtain ⟨R, hR, hRfin, hdiam, hLsub⟩ :=
    exists_isSubdivision_diam_lt_restrict_isSubdivision R0 L0
      (restrict_faces_subset R0 J) hdelta
  letI : Finite R.faces := hRfin.to_subtype
  let L := restrict R L0.space
  let P := restrict R Q0.space
  have hLfin := restrict_faces_finite R L0.space
  have hPfin := restrict_faces_finite R Q0.space
  have hPsub : IsSubdivision P Q0 := hR.restrict Q0 (restrict_faces_subset R0 T0.space)
  have hLspace : L.space = J := hLsub.space_eq.trans hJspace
  have hPspace : P.space = S := hPsub.space_eq.trans hQ0space
  have hLP : L.faces ⊆ P.faces := by
    rintro s ⟨hsR, hsL⟩
    exact ⟨hsR, hsL.trans (hJspace.subset.trans (hJS.trans hQ0space.symm.subset))⟩
  have hRK : IsSubdivision R K := hR.trans (hR0.trans hK0)
  have hNU : (derivedNeighborhood R L).space ⊆ U := by
    apply derivedNeighborhood_space_subset_of_forall_face
    intro s hs t ht hst z hzt
    apply hthick
    apply Metric.mem_cthickening_of_dist_le z (s.centroid ℝ id) delta J
      (hLspace.subset (L.convexHull_subset_space hs
        (s.centroid_mem_convexHull (L.nonempty_of_mem_faces hs))))
    exact ((Metric.dist_le_diam_of_mem (t.finite_toSet.isCompact_convexHull ℝ).isBounded
      hzt hst).trans_lt (hdiam t ht)).le
  have hpoint : ∀ x ∈ J, (derivedNeighborhood R L).space ∈ 𝓝[K.space] x := by
    intro x hx
    rw [← hRK.space_eq]
    exact derivedNeighborhood_mem_nhdsWithin (restrict_faces_subset R L0.space)
      (hLspace.symm.subset hx)
  have hnhds : (derivedNeighborhood R L).space ∈ nhdsSetWithin J K.space := by
    choose O hOopen hxO hOsub using fun x : J => mem_nhdsWithin.mp (hpoint x x.2)
    refine mem_nhdsSetWithin.mpr ⟨⋃ x : J, O x, isOpen_iUnion hOopen, ?_, ?_⟩
    · intro x hx
      exact mem_iUnion.mpr ⟨⟨x, hx⟩, hxO ⟨x, hx⟩⟩
    · rintro x ⟨hxO, hxK⟩
      obtain ⟨y, hxy⟩ := mem_iUnion.mp hxO
      exact hOsub y ⟨hxy, hxK⟩
  have htrace : (derivedNeighborhood R L).space ∩ S = (derivedNeighborhood P L).space := by
    rw [← hPspace]
    exact derivedNeighborhood_space_inter_subcomplex R P L (restrict_faces_subset R Q0.space)
  exact ⟨R, L, P, hRfin, hLfin, hPfin, hRK, hLspace, hPspace,
    restrict_faces_subset R Q0.space, hLP, hNU, hnhds, htrace⟩

/-- Relative boundary trace when the surface's old boundary inside the
derived neighborhood belongs to the core.  The core itself is excluded
from the actual ambient boundary, since it has a relative neighborhood. -/
theorem derivedNeighborhood_surface_inter_boundaryComplex_relative
    (K A S : Geometry.SimplicialComplex ℝ E) [Finite K.faces] [Finite S.faces]
    (hK : IsCombinatorialManifoldWithBoundary 3 K)
    (hS : IsCombinatorialManifoldWithBoundary 2 S)
    (hSK : S.faces ⊆ K.faces) (hAS : A.faces ⊆ S.faces)
    (hNdis : Disjoint (derivedNeighborhood K A).space (boundaryComplex 3 K).space)
    (hOld : (derivedNeighborhood S A).space ∩ (boundaryComplex 2 S).space ⊆ A.space) :
    (derivedNeighborhood S A).space ∩
        (boundaryComplex 3 (derivedNeighborhood K A)).space =
      (boundaryComplex 2 (derivedNeighborhood S A)).space \ A.space := by
  let N := derivedNeighborhood K A
  let Q := derivedNeighborhood S A
  letI : Finite N.faces := (derivedNeighborhood_faces_finite K A).to_subtype
  letI : Finite Q.faces := (derivedNeighborhood_faces_finite S A).to_subtype
  have hN := hK.derivedNeighborhood A
  have hQ := hS.derivedNeighborhood A
  have hNK : N.space ⊆ K.space := derivedNeighborhood_space_subset K A
  have hQS : Q.space ⊆ S.space := derivedNeighborhood_space_subset S A
  have hQN : Q.space ⊆ N.space := by
    intro x hx
    exact ((derivedNeighborhood_space_inter_subcomplex K S A hSK).symm.subset hx).1
  have hboundaryN := inter_closure_sdiff_eq_boundaryComplex_of_disjoint_boundary
    K N hK hN hNK hNdis
  have htrace := space_inter_closure_sdiff_derivedNeighborhood_eq K A S hSK
  have hrelative : Q.space ∩ (boundaryComplex 3 N).space =
      Q.space ∩ closure (S.space \ Q.space) := by
    rw [← hboundaryN, ← htrace]
    ext x
    simp only [mem_inter_iff]
    constructor
    · rintro ⟨hxQ, -, hxC⟩
      exact ⟨hxQ, hQS hxQ, hxC⟩
    · rintro ⟨hxQ, -, hxC⟩
      exact ⟨hxQ, hQN hxQ, hxC⟩
  change Q.space ∩ (boundaryComplex 3 N).space =
    (boundaryComplex 2 Q).space \ A.space
  rw [hrelative]
  apply Subset.antisymm
  · intro x hx
    refine ⟨inter_closure_sdiff_subset_boundaryComplex S Q hS hQ hQS hx, ?_⟩
    intro hxA
    have hnhds : Q.space ∈ 𝓝[S.space] x := derivedNeighborhood_mem_nhdsWithin hAS hxA
    obtain ⟨O, hO, hxO, hOQ⟩ := mem_nhdsWithin.mp hnhds
    obtain ⟨y, hyO, hyS, hyQ⟩ := mem_closure_iff.mp hx.2 O hO hxO
    exact hyQ (hOQ ⟨hyO, hyS⟩)
  · rintro x ⟨hxB, hxA⟩
    have hxQ : x ∈ Q.space := boundaryComplex_space_subset 2 Q hxB
    refine ⟨hxQ, ?_⟩
    by_contra hxnot
    have hnhds : Q.space ∈ 𝓝[S.space] x := by
      have hO := isClosed_closure.isOpen_compl.mem_nhds hxnot
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds hO] with y hyS hyO
      by_contra hyQ
      exact hyO (subset_closure ⟨hyS, hyQ⟩)
    have hxOld : x ∈ (boundaryComplex 2 S).space :=
      (mem_boundaryComplex_space_iff_of_space_mem_nhdsWithin S Q hS hQ hQS
        hxQ hnhds).mp hxB
    exact hxA (hOld ⟨hxQ, hxOld⟩)

/-- A specified PL circle contained in the boundary of an actual annulus
is one entire end.  The complementary boundary is the other PL circle. -/
theorem exists_other_boundary_circle_of_annulus
    (Q : Geometry.SimplicialComplex ℝ E) [Finite Q.faces]
    {phi : (Fin 3 → ℝ) × ℝ → E}
    (hphi : IsPLHomeomorphOn phi (stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1) Q.space)
    {C : Set E} (hC : IsPLSphere 1 C)
    (hCbd : C ⊆ (boundaryComplex 2 Q).space) :
    ∃ J : Set E, IsPLSphere 1 J ∧ Disjoint C J ∧
      (boundaryComplex 2 Q).space = C ∪ J := by
  have hstd : IsPLSphere 1 (stdSimplexBoundary 2) := by
    simpa only [simplexBoundary_stdVertices_space] using isPLSphere_simplexBoundary_std 1
  let E0 := phi '' (stdSimplexBoundary 2 ×ˢ {(0 : ℝ)})
  let E1 := phi '' (stdSimplexBoundary 2 ×ˢ {(1 : ℝ)})
  have hend (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      IsPLSphere 1 (phi '' (stdSimplexBoundary 2 ×ˢ {t})) := by
    have hslice : stdSimplexBoundary 2 ×ˢ {t} ⊆ stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1 := by
      rintro p ⟨hp, hpt⟩
      exact ⟨hp, (mem_singleton_iff.mp hpt).symm ▸ ht⟩
    exact hstd.of_isPLHomeomorphOn
      ((hstd.isPolyhedron.isPLHomeomorphOn_prod_const t).trans
        (hphi.restrict (hstd.isPolyhedron.prod (isHPolytope_singleton t).isPolyhedron) hslice))
  have hE0 : IsPLSphere 1 E0 := hend 0 ⟨le_rfl, zero_le_one⟩
  have hE1 : IsPLSphere 1 E1 := hend 1 ⟨zero_le_one, le_rfl⟩
  have h01 : Disjoint E0 E1 := by
    apply disjoint_left.mpr
    rintro x ⟨p, hp, hpx⟩ ⟨q, hq, hqx⟩
    have hp0 : p.2 = 0 := hp.2
    have hq1 : q.2 = 1 := hq.2
    have hpdom : p ∈ stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1 := by
      refine ⟨hp.1, ?_⟩
      rw [hp0]
      exact ⟨le_rfl, zero_le_one⟩
    have hqdom : q ∈ stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1 := by
      refine ⟨hq.1, ?_⟩
      rw [hq1]
      exact ⟨zero_le_one, le_rfl⟩
    have hpq := hphi.bijOn.injOn hpdom hqdom (hpx.trans hqx.symm)
    exact zero_ne_one (hp0.symm.trans ((congrArg Prod.snd hpq).trans hq1))
  have hbd : (boundaryComplex 2 Q).space = E0 ∪ E1 := by
    have hends := (PlanarAnnulusSource.finite_manifold_and_boundary_of_standard_annulus Q hphi).2
    have hpair : stdSimplexBoundary 2 ×ˢ ({0, 1} : Set ℝ) =
        (stdSimplexBoundary 2 ×ˢ {(0 : ℝ)}) ∪
          (stdSimplexBoundary 2 ×ˢ {(1 : ℝ)}) := by
      ext p
      simp only [mem_prod, mem_insert_iff, mem_singleton_iff, mem_union]
      tauto
    rw [hends, hpair, image_union]
  have hdis : C ∩ (E0 ∩ E1) = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    rintro x ⟨-, hx0, hx1⟩
    exact disjoint_left.mp h01 hx0 hx1
  rcases isPreconnected_iff_subset_of_disjoint_closed.mp hC.isConnected.isPreconnected
      E0 E1 hE0.isPolyhedron.isClosed hE1.isPolyhedron.isClosed
      (hCbd.trans hbd.subset) hdis with h | h
  · have heq : C = E0 := eq_of_subset_of_isPLSphere_one hC hE0 h
    refine ⟨E1, hE1, ?_, ?_⟩
    · rwa [heq]
    · rw [heq]
      exact hbd
  · have heq : C = E1 := eq_of_subset_of_isPLSphere_one hC hE1 h
    refine ⟨E0, hE0, ?_, ?_⟩
    · rw [heq]
      exact h01.symm
    · rw [heq, union_comm]
      exact hbd

/-- In any open neighborhood of the boundary of an embedded PL disk,
construct a finite ambient three-manifold N whose exact disk trace Q is
an annulus.  The original boundary is in the ambient interior of N; the
other annular rim is precisely Q's trace on the actual boundary of N.

No ambient collar, thickening, barrier, or filling is a premise. -/
theorem exists_actual_disk_boundary_tube
    (hdim : Module.finrank ℝ E = 3)
    (S : Geometry.SimplicialComplex ℝ E) [Finite S.faces]
    (hS : IsPLBall 2 S.space) {U : Set E} (hU : IsOpen U)
    (hCU : (boundaryComplex 2 S).space ⊆ U) :
    ∃ (N Q : Geometry.SimplicialComplex ℝ E) (J : Set E),
      N.faces.Finite ∧ Q.faces.Finite ∧
      IsCombinatorialManifoldWithBoundary 3 N ∧
      IsCombinatorialManifoldWithBoundary 2 Q ∧
      N.space ⊆ U ∧ N.space ∩ S.space = Q.space ∧
      (boundaryComplex 2 S).space ⊆ interior N.space ∧
      IsPLSphere 1 J ∧ Disjoint (boundaryComplex 2 S).space J ∧
      (boundaryComplex 2 Q).space = (boundaryComplex 2 S).space ∪ J ∧
      Q.space ∩ (boundaryComplex 3 N).space = J ∧
      Q.space \ J ⊆ interior N.space ∧
      ∃ phi : (Fin 3 → ℝ) × ℝ → E,
        IsPLHomeomorphOn phi (stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1) Q.space := by
  let C := (boundaryComplex 2 S).space
  have hC : IsPLSphere 1 C := isPLSphere_boundaryComplex_space_of_isPLBall S hS
  have hCS : C ⊆ S.space := boundaryComplex_space_subset 2 S
  obtain ⟨M, hMfin, hM, hSM, -⟩ :=
    exists_isCombinatorialManifoldWithBoundary_neighborhood hdim
      hS.isPolyhedron.isCompact isOpen_univ (subset_univ _)
  letI : Finite M.faces := hMfin.to_subtype
  have hCM : C ⊆ interior M.space := hCS.trans hSM
  obtain ⟨R, L, P, hRfin, hLfin, hPfin, hRM, hLC,
      hPS, hPR, hLP, hNsub, hNnhds, htrace⟩ :=
    exists_common_derivedNeighborhood_with_surface_trace M
      hC.isPolyhedron hS.isPolyhedron
      (hCM.trans interior_subset) (hSM.trans interior_subset)
      hCS (hU.inter isOpen_interior) (fun x hx => ⟨hCU hx, hCM hx⟩)
  letI : Finite R.faces := hRfin.to_subtype
  letI : Finite L.faces := hLfin.to_subtype
  letI : Finite P.faces := hPfin.to_subtype
  let N := derivedNeighborhood R L
  let Q := derivedNeighborhood P L
  have hNfin : N.faces.Finite := derivedNeighborhood_faces_finite R L
  have hQfin : Q.faces.Finite := derivedNeighborhood_faces_finite P L
  letI : Finite N.faces := hNfin.to_subtype
  letI : Finite Q.faces := hQfin.to_subtype
  have hRman : IsCombinatorialManifoldWithBoundary 3 R := hM.of_isSubdivision hRM
  have hPball : IsPLBall 2 P.space := hPS.symm ▸ hS
  have hPman : IsCombinatorialManifoldWithBoundary 2 P := hPball.isCombinatorialManifoldWithBoundary
  have hNman : IsCombinatorialManifoldWithBoundary 3 N := hRman.derivedNeighborhood L
  have hQman : IsCombinatorialManifoldWithBoundary 2 Q := hPman.derivedNeighborhood L
  have hQP : Q.space ⊆ P.space := derivedNeighborhood_space_subset P L
  have hLN : IsPLSphere 1 L.space := hLC.symm ▸ hC
  obtain ⟨phi, hphi⟩ := exists_isPLHomeomorphOn_annulus_derivedNeighborhood_circle P L
    hPman hLP hLN.isCombinatorialManifold hLN.isConnected (isOrientable_of_isPLBall hPball)
  have hPbd : (boundaryComplex 2 P).space = C := by
    have hid : IsPLHomeomorphOn id S.space P.space := by
      rw [hPS]
      exact hS.isPolyhedron.isPLHomeomorphOn_id
    simpa only [image_id] using
      boundaryComplex_space_of_isPLHomeomorphOn S P hS.isCombinatorialManifoldWithBoundary hid
  have hNint : C ⊆ interior N.space := by
    obtain ⟨O, hO, hCO, hOMN⟩ := mem_nhdsSetWithin.mp hNnhds
    have hsub : O ∩ interior M.space ⊆ N.space := by
      rintro x ⟨hxO, hxM⟩
      exact hOMN ⟨hxO, interior_subset hxM⟩
    intro x hx
    apply interior_mono hsub
    rw [(hO.inter isOpen_interior).interior_eq]
    exact ⟨hCO hx, hCM hx⟩
  have hCQ : C ⊆ Q.space := by
    intro x hx
    exact htrace.subset ⟨interior_subset (hNint hx), hCS hx⟩
  have hCbdQ : C ⊆ (boundaryComplex 2 Q).space := by
    intro x hx
    exact inter_boundaryComplex_space_subset_of_subset P Q hPman hQman hQP
      ⟨hCQ hx, hPbd.symm.subset hx⟩
  obtain ⟨J, hJ, hCJ, hQbd⟩ := exists_other_boundary_circle_of_annulus Q hphi hC hCbdQ
  have hNdis : Disjoint N.space (boundaryComplex 3 R).space := by
    rw [boundaryComplex_space_of_isSubdivision M R hM hRM]
    apply disjoint_left.mpr
    intro x hxN hxB
    apply disjoint_left.mp disjoint_interior_frontier (hNsub hxN).2
    rwa [frontier_space_eq_boundaryComplex_space_of_finrank hdim M hM]
  have hOld : Q.space ∩ (boundaryComplex 2 P).space ⊆ L.space := by
    rintro x ⟨-, hxB⟩
    exact hLC.symm.subset (hPbd.subset hxB)
  have hboundary : Q.space ∩ (boundaryComplex 3 N).space = J := by
    have hrel := derivedNeighborhood_surface_inter_boundaryComplex_relative R L P
      hRman hPman hPR hLP hNdis hOld
    change Q.space ∩ (boundaryComplex 3 N).space = (boundaryComplex 2 Q).space \ L.space at hrel
    rw [hrel, hQbd, hLC]
    ext x
    simp only [mem_sdiff, mem_union]
    constructor
    · rintro ⟨hx | hx, hxC⟩
      · exact (hxC hx).elim
      · exact hx
    · intro hxJ
      exact ⟨Or.inr hxJ, fun hxC => disjoint_left.mp hCJ hxC hxJ⟩
  have hQint : Q.space \ J ⊆ interior N.space := by
    rintro x ⟨hxQ, hxJ⟩
    have hxN : x ∈ N.space := (htrace.symm.subset hxQ).1
    by_contra hxnot
    have hxF : x ∈ frontier N.space := ⟨subset_closure hxN, hxnot⟩
    have hxB : x ∈ (boundaryComplex 3 N).space := by
      rwa [frontier_space_eq_boundaryComplex_space_of_finrank hdim N hNman] at hxF
    exact hxJ (hboundary.subset ⟨hxQ, hxB⟩)
  exact ⟨N, Q, J, hNfin, hQfin, hNman, hQman,
    hNsub.trans inter_subset_left, htrace, hNint, hJ, hCJ, hQbd, hboundary, hQint, phi, hphi⟩

end RauzyN4.BingDiskBoundaryTube
