import RauzyN4.PinnedLoopCompatible

/-!
An actual proper PL arc in a finite PL surface has an actual disk
neighborhood in that same surface.  The disk is the derived
neighborhood of the internally constructed arc subcomplex.  Its
boundary agrees with the original surface boundary near both ends.

The face-order argument is the interval version of the accepted
cyclic derived-cell construction.  No disk or strip is supplied by
the caller.
-/

noncomputable section
open Set Topology Classical
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear

namespace RauzyN4.SurfaceArcDiskNeighborhood

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2600000

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]

theorem exists_linear_face_order
    (L : Geometry.SimplicialComplex ℝ E) [Finite L.faces]
    (hL : IsPLBall 1 L.space) :
    ∃ m : ℕ, 0 < m ∧ ∃ e : Fin m ≃ L.faces,
      ∀ i j, (SimpleGraph.pathGraph m).Adj i j ↔
        e i ≠ e j ∧ ((e i).val ⊆ (e j).val ∨ (e j).val ⊆ (e i).val) := by
  let B := barycentricSubdivision L
  letI : Fintype B.vertices := (SimplicialComplex.finite_vertices B).fintype
  letI : Finite (boundaryComplex 1 B).faces := (boundaryComplex_faces_finite 1 B).to_subtype
  have hBball : IsPLBall 1 B.space :=
    (barycentricSubdivision_isSubdivision L).space_eq.symm ▸ hL
  have hB := hBball.isCombinatorialManifoldWithBoundary
  have hBc : (SimplicialComplex.edgeGraph B).Connected :=
    edgeGraph_connected_of_isConnected_space B hBball.isConnected
  have hdegree (v : B.vertices) :
      ((SimplicialComplex.edgeGraph B).neighborSet v).ncard = 1 ∨
        ((SimplicialComplex.edgeGraph B).neighborSet v).ncard = 2 := by
    rw [SimplicialComplex.ncard_neighborSet_edgeGraph]
    rcases (isCombinatorialManifoldWithBoundary_one_iff B).mp hB |>.2 v v.property with h | h
    · exact Or.inl (Set.ncard_eq_one.mpr h)
    · exact Or.inr (Set.ncard_eq_two.mpr h)
  obtain ⟨x, hx⟩ := (isPLSphere_boundaryComplex_space_of_isPLBall B hBball).nonempty
  obtain ⟨s, hs, -⟩ := (boundaryComplex 1 B).mem_space_iff.mp hx
  obtain ⟨v, hv⟩ := (boundaryComplex 1 B).nonempty_of_mem_faces hs
  have hvBd : v ∈ (boundaryComplex 1 B).vertices :=
    (boundaryComplex 1 B).down_closed hs (Finset.singleton_subset_iff.mpr hv)
      (Finset.singleton_nonempty v)
  have hvB : v ∈ B.vertices := boundaryComplex_faces_subset 1 B hvBd
  have hleaf : ((SimplicialComplex.edgeGraph B).neighborSet ⟨v, hvB⟩).ncard = 1 :=
    (mem_boundaryComplex_vertices_iff_edgeGraph_neighborSet_ncard_eq_one B hB ⟨v, hvB⟩).mp hvBd
  obtain ⟨g⟩ := (SimplicialComplex.edgeGraph B).exists_pathGraphIsoOfConnectedDegreeOneOrTwo
    hBc hdegree ⟨⟨v, hvB⟩, hleaf⟩
  let e := g.toEquiv.trans (barycentricVertexEquiv L).symm
  refine ⟨Fintype.card B.vertices, Fintype.card_pos_iff.mpr ⟨⟨v, hvB⟩⟩, e, ?_⟩
  intro i j
  have hgi : barycentricVertexEquiv L (e i) = g i :=
    (barycentricVertexEquiv L).apply_symm_apply _
  have hgj : barycentricVertexEquiv L (e j) = g j :=
    (barycentricVertexEquiv L).apply_symm_apply _
  rw [← edgeGraph_barycentricVertexEquiv_adj_iff, hgi, hgj]
  exact g.map_rel_iff.symm

/-- The actual surface derived neighborhood of a finite arc
subcomplex is a disk. -/
theorem isPLBall_derived_neighborhood_of_arc
    (K L : Geometry.SimplicialComplex ℝ E) [Finite K.faces] [Finite L.faces]
    (hK : IsCombinatorialManifoldWithBoundary 2 K) (hLK : L.faces ⊆ K.faces)
    (hL : IsPLBall 1 L.space) :
    IsPLBall 2 (PiecewiseLinear.derivedNeighborhood K L).space := by
  obtain ⟨m, hm, e, he⟩ := exists_linear_face_order L hL
  cases m with
  | zero => omega
  | succ n =>
    have hcover : (⋃ i : Fin (n + 1), (derivedNeighborhoodCell K (e i).val).space) =
        (PiecewiseLinear.derivedNeighborhood K L).space := by
      calc
        (⋃ i : Fin (n + 1), (derivedNeighborhoodCell K (e i).val).space) =
            ⋃ s : L.faces, (derivedNeighborhoodCell K s.val).space :=
          e.surjective.iUnion_comp (fun s : L.faces => (derivedNeighborhoodCell K s.val).space)
        _ = (PiecewiseLinear.derivedNeighborhood K L).space := by
          simpa only [iUnion_subtype] using iUnion_derivedNeighborhoodCell_space K L hLK
    rw [← hcover]
    apply hK.isPLBall_two_iUnion_of_chain
      (fun i : Fin (n + 1) => (derivedNeighborhoodCell K (e i).val).space)
      (fun i => hK.isPLBall_derivedNeighborhoodCell (hLK (e i).property))
      (fun i => derivedNeighborhoodCell_space_subset K (e i).val)
    · intro i
      have hadj : (SimpleGraph.pathGraph (n + 1)).Adj i.castSucc i.succ :=
        SimpleGraph.pathGraph_adj.mpr (Or.inl rfl)
      have hp := (he i.castSucc i.succ).mp hadj
      exact hK.isPLBall_derivedNeighborhoodCell_inter (hLK (e i.castSucc).property)
        (hLK (e i.succ).property) (fun h => hp.1 (Subtype.ext h)) hp.2
    · intro i j hij
      have hne : i ≠ j := by
        intro h
        have hv := congrArg Fin.val h
        omega
      have hnotadj : ¬ (SimpleGraph.pathGraph (n + 1)).Adj i j := by
        intro h
        rcases SimpleGraph.pathGraph_adj.mp h with h | h <;> omega
      apply disjoint_derivedNeighborhoodCell_space K (hLK (e i).property) (hLK (e j).property)
      · intro h
        exact hnotadj ((he i j).mpr ⟨e.injective.ne hne, Or.inl h⟩)
      · intro h
        exact hnotadj ((he i j).mpr ⟨e.injective.ne hne, Or.inr h⟩)

/-- The arc's disk neighborhood and both boundary germs are
constructed in the original finite surface. -/
theorem exists_actual_disk_neighborhood
    (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces]
    (hK : IsCombinatorialManifoldWithBoundary 2 K)
    {A : Set E} {γ : ℝ → E}
    (hγ : IsPLHomeomorphOn γ (Icc (0 : ℝ) 1) A) (hAK : A ⊆ K.space)
    (hproper : A ∩ (boundaryComplex 2 K).space = {γ 0, γ 1}) :
    ∃ (M : Geometry.SimplicialComplex ℝ E) (hMfin : M.faces.Finite),
      letI := hMfin.to_subtype
      IsPLBall 2 M.space ∧ M.space ⊆ K.space ∧ A ⊆ M.space ∧
      (∀ x ∈ A, M.space ∈ 𝓝[K.space] x) ∧
      A ∩ (boundaryComplex 2 M).space = {γ 0, γ 1} ∧
      ∀ x ∈ ({γ 0, γ 1} : Set E),
        (boundaryComplex 2 K).space ∈ 𝓝[(boundaryComplex 2 M).space] x := by
  have hA : IsPLBall 1 A := (isPLBall_Icc zero_lt_one).of_isPLHomeomorphOn hγ
  obtain ⟨R, hR, hRfin, hAsp⟩ := exists_isSubdivision_restrict_space K hA.isPolyhedron hAK
  letI : Finite R.faces := hRfin.to_subtype
  let L := PiecewiseLinear.restrict R A
  letI : Finite L.faces := (restrict_faces_finite R A).to_subtype
  have hLR : L.faces ⊆ R.faces := restrict_faces_subset R A
  have hL : IsPLBall 1 L.space := hAsp.symm ▸ hA
  let M := PiecewiseLinear.derivedNeighborhood R L
  have hMfin : M.faces.Finite := derivedNeighborhood_faces_finite R L
  letI : Finite M.faces := hMfin.to_subtype
  have hM : IsPLBall 2 M.space :=
    isPLBall_derived_neighborhood_of_arc R L (hK.of_isSubdivision hR) hLR hL
  have hMK : M.space ⊆ K.space :=
    (derivedNeighborhood_space_subset R L).trans hR.space_eq.subset
  have hLM : L.space ⊆ M.space := by
    rw [← iUnion_derivedNeighborhoodCell_space R L hLR]
    exact space_subset_iUnion_derivedNeighborhoodCell_space R L hLR
  have hAM : A ⊆ M.space := hAsp.symm.subset.trans hLM
  have hnhds : ∀ x ∈ A, M.space ∈ 𝓝[K.space] x := by
    intro x hx
    have hn := derivedNeighborhood_mem_nhdsWithin hLR (hAsp.symm.subset hx)
    rwa [hR.space_eq] at hn
  have hboundary : ∀ x ∈ A,
      x ∈ (boundaryComplex 2 M).space ↔ x ∈ (boundaryComplex 2 K).space := by
    intro x hx
    exact mem_boundaryComplex_space_iff_of_space_mem_nhdsWithin K M hK
      hM.isCombinatorialManifoldWithBoundary hMK (hAM hx) (hnhds x hx)
  have hmeet : A ∩ (boundaryComplex 2 M).space = {γ 0, γ 1} := by
    rw [← hproper]
    ext x
    constructor
    · rintro ⟨hxA, hxB⟩
      exact ⟨hxA, (hboundary x hxA).mp hxB⟩
    · rintro ⟨hxA, hxB⟩
      exact ⟨hxA, (hboundary x hxA).mpr hxB⟩
  refine ⟨M, hMfin, hM, hMK, hAM, hnhds, hmeet, ?_⟩
  intro x hx
  have hxA : x ∈ A := (hproper.symm.subset hx).1
  obtain ⟨O, hO, hxO, hOM⟩ := mem_nhdsWithin.mp (hnhds x hxA)
  refine mem_nhdsWithin.mpr ⟨O, hO, hxO, ?_⟩
  rintro y ⟨hyO, hyB⟩
  have hyM : y ∈ M.space :=
    space_mono_of_faces_subset (boundaryComplex_faces_subset 2 M) hyB
  have hyN : M.space ∈ 𝓝[K.space] y := mem_nhdsWithin.mpr ⟨O, hO, hyO, hOM⟩
  exact (mem_boundaryComplex_space_iff_of_space_mem_nhdsWithin K M hK
    hM.isCombinatorialManifoldWithBoundary hMK hyM hyN).mp hyB

end RauzyN4.SurfaceArcDiskNeighborhood
