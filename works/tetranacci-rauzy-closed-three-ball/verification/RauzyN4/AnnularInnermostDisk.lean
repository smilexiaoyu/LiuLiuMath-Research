import RauzyN4.PinnedLoopCompatible

/-!
Actual innermost inessential circles in an arbitrary planar annular
source.  The source is never treated as a disk and no target map is
extended across its missing cap.  A disk is produced inside the actual
source, and all returning arcs are excluded by their actual anchors.
-/
noncomputable section
open Set Topology Classical
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear

namespace RauzyN4.AnnularInnermostDisk

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000

local notation "Plane" => EuclideanSpace ℝ (Fin 2)

private theorem disk_eq_of_frontier_eq
    {Q R : Set Plane} (hQ : IsPLBall 2 Q) (hR : IsPLBall 2 R)
    (heq : frontier Q = frontier R) : Q = R := by
  have hQclosure : closure (Schoenflies.inside (frontier Q)) = Q :=
    PlanarJordan.closure_inside_frontier_eq_of_isCompact hQ.isPolyhedron.isCompact
      (isJordanCurve_of_isPLSphere_one hQ.isPLSphere_frontier) hQ.interior_nonempty
  have hRclosure : closure (Schoenflies.inside (frontier R)) = R :=
    PlanarJordan.closure_inside_frontier_eq_of_isCompact hR.isPolyhedron.isCompact
      (isJordanCurve_of_isPLSphere_one hR.isPLSphere_frontier) hR.interior_nonempty
  rw [heq] at hQclosure
  exact hQclosure.symm.trans hRclosure

/-- The finite innermost choice is made only among circles that really
bound a disk inside P.  Essential circles cannot enter the selected
disk: any such circle would itself bound a still smaller disk in P. -/
theorem exists_innermost_disk_in_actual_source
    {P : Set Plane} {C : Set (Set Plane)} (hC : C.Finite)
    (hsphere : ∀ J ∈ C, IsPLSphere 1 J)
    (hinside : ∀ J ∈ C, J ⊆ interior P) (hdisjoint : C.PairwiseDisjoint id)
    (hne : ∃ J ∈ C, ∃ Q : Set Plane,
      IsPLBall 2 Q ∧ Q ⊆ P ∧ frontier Q = J) :
    ∃ J ∈ C, ∃ Q : Set Plane,
      IsPLBall 2 Q ∧ Q ⊆ interior P ∧ frontier Q = J ∧
      (⋃₀ C) ∩ Q = J ∧ (⋃₀ C) ∩ interior Q = ∅ := by
  let C₀ : Set (Set Plane) := {J | J ∈ C ∧ ∃ Q : Set Plane,
    IsPLBall 2 Q ∧ Q ⊆ P ∧ frontier Q = J}
  have hC₀ : C₀.Finite := hC.subset fun _ h => h.1
  have hC₀ne : C₀.Nonempty := by
    obtain ⟨J, hJ, Q, hQ, hQP, hfront⟩ := hne
    exact ⟨J, hJ, Q, hQ, hQP, hfront⟩
  obtain ⟨J, hJ₀, Q, hQ, hfront, hclean₀⟩ := exists_innermost_isPLBall
    hC₀ hC₀ne (fun T hT => hsphere T hT.1) (0 : Plane)
      (fun T hT U hU hTU => (hdisjoint hT.1 hU.1 hTU).le_bot.trans (empty_subset _))
  have hJC : J ∈ C := hJ₀.1
  obtain ⟨Q₀, hQ₀, hQ₀P, hfront₀⟩ := hJ₀.2
  have hQQ₀ : Q = Q₀ := disk_eq_of_frontier_eq hQ hQ₀ (hfront.trans hfront₀.symm)
  have hQP : Q ⊆ P := hQQ₀.subset.trans hQ₀P
  have hQinside : Q ⊆ interior P := by
    intro x hx
    by_cases hxb : x ∈ frontier Q
    · exact hinside J hJC (hfront.subset hxb)
    · exact interior_mono hQP ((mem_interior_iff_notMem_frontier hx).mpr hxb)
  have hclean : (⋃₀ C) ∩ Q = J := by
    apply Subset.antisymm
    · rintro x ⟨hxC, hxQ⟩
      obtain ⟨T, hTC, hxT⟩ := mem_sUnion.mp hxC
      by_cases hTJ : T = J
      · exact hTJ ▸ hxT
      have hTfront : Disjoint T (frontier Q) := by
        rw [hfront]
        exact hdisjoint hTC hJC hTJ
      have hxint : x ∈ interior Q :=
        (mem_interior_iff_notMem_frontier hxQ).mpr
          (fun hxb => disjoint_left.mp hTfront hxT hxb)
      have hTQ : T ⊆ interior Q :=
        IsPreconnected.subset_interior_of_disjoint_frontier
          (hsphere T hTC).isConnected.isPreconnected hTfront ⟨x, hxT, hxint⟩
      obtain ⟨R, hR, hRfront, _⟩ := isPLBall_of_isPLSphere_one (hsphere T hTC)
      have hRQ : R ⊆ interior Q :=
        isPLBall_subset_interior_of_frontier_subset_interior hR hQ (hRfront.symm ▸ hTQ)
      have hTC₀ : T ∈ C₀ :=
        ⟨hTC, R, hR, hRQ.trans (interior_subset.trans hQP), hRfront⟩
      exact hclean₀.subset ⟨mem_sUnion.mpr ⟨T, hTC₀, hxT⟩, hxQ⟩
    · intro x hxJ
      refine ⟨mem_sUnion.mpr ⟨J, hJC, hxJ⟩, ?_⟩
      exact hQ.isPolyhedron.isClosed.closure_eq ▸ frontier_subset_closure (hfront.symm.subset hxJ)
  refine ⟨J, hJC, Q, hQ, hQinside, hfront, hclean, ?_⟩
  apply eq_empty_iff_forall_notMem.mpr
  rintro x ⟨hxC, hxint⟩
  have hxJ := hclean.subset ⟨hxC, interior_subset hxint⟩
  exact (mem_interior_iff_notMem_frontier (interior_subset hxint)).mp hxint
    (hfront.symm.subset hxJ)

/-- A connected returning branch cannot enter a disk whose boundary it
avoids when it has an actual anchor outside the source interior. -/
theorem disjoint_disk_of_connected_anchor
    {P Q H : Set Plane} (hQinside : Q ⊆ interior P)
    (hH : IsPreconnected H) (hdisjoint : Disjoint H (frontier Q))
    (hanchor : ∃ a ∈ H, a ∉ interior P) : Disjoint H Q := by
  apply disjoint_left.mpr
  intro x hxH hxQ
  have hxint : x ∈ interior Q :=
    (mem_interior_iff_notMem_frontier hxQ).mpr
      (fun hxb => disjoint_left.mp hdisjoint hxH hxb)
  have hHQ : H ⊆ interior Q :=
    IsPreconnected.subset_interior_of_disjoint_frontier hH hdisjoint ⟨x, hxH, hxint⟩
  obtain ⟨a, ha, haout⟩ := hanchor
  exact haout (hQinside (interior_subset (hHQ ha)))

/-- From the actual circle-and-returning-arc decomposition, internally
produce a nonsingular PL disk in the original source and target.  The
interior of its image misses every original double point. -/
theorem exists_innermost_embedded_disk
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {P : Set Plane} {f : Plane → E} (hf : IsPiecewiseAffineOn f P)
    {C : Set (Set Plane)} (hC : C.Finite)
    (hsphere : ∀ J ∈ C, IsPLSphere 1 J)
    (hinside : ∀ J ∈ C, J ⊆ interior P) (hdisjoint : C.PairwiseDisjoint id)
    (hinjective : ∀ J ∈ C, InjOn f J)
    {ι : Type*} (H : ι → Set Plane)
    (hH : ∀ i, IsPreconnected (H i))
    (hHC : ∀ i, ∀ J ∈ C, Disjoint (H i) J)
    (hanchor : ∀ i, ∃ a ∈ H i, a ∉ interior P)
    (hdecomp : doublePointPreimage f P = (⋃₀ C) ∪ ⋃ i, H i)
    (hne : ∃ J ∈ C, ∃ Q : Set Plane,
      IsPLBall 2 Q ∧ Q ⊆ P ∧ frontier Q = J) :
    ∃ J ∈ C, ∃ Q : Set Plane,
      IsPLBall 2 Q ∧ Q ⊆ interior P ∧ frontier Q = J ∧
      doublePointPreimage f P ∩ Q = J ∧
      IsPLHomeomorphOn f Q (f '' Q) ∧ IsPLBall 2 (f '' Q) ∧
      f '' Q ∩ doublePointSet f P = f '' J ∧
      f '' interior Q ∩ doublePointSet f P = ∅ := by
  obtain ⟨J, hJC, Q, hQ, hQinside, hfront, hcircles, _⟩ :=
    exists_innermost_disk_in_actual_source hC hsphere hinside hdisjoint hne
  have hHQ : ∀ i, Disjoint (H i) Q := by
    intro i
    exact disjoint_disk_of_connected_anchor hQinside (hH i)
      (hfront.symm ▸ hHC i J hJC) (hanchor i)
  have hfull : doublePointPreimage f P ∩ Q = J := by
    rw [hdecomp]
    apply Subset.antisymm
    · rintro x ⟨hxC | hxH, hxQ⟩
      · exact hcircles.subset ⟨hxC, hxQ⟩
      · obtain ⟨i, hxi⟩ := mem_iUnion.mp hxH
        exact (disjoint_left.mp (hHQ i) hxi hxQ).elim
    · intro x hxJ
      have hx := hcircles.superset hxJ
      exact ⟨Or.inl hx.1, hx.2⟩
  have hQP : Q ⊆ P := hQinside.trans interior_subset
  have hinj : InjOn f Q :=
    injOn_of_doublePointPreimage_inter_subset hQP hfull.subset (hinjective J hJC)
  have hpl : IsPLHomeomorphOn f Q (f '' Q) :=
    isPLHomeomorphOn_of_isPiecewiseAffineOn_of_bijOn hQ.isPolyhedron
      (hf.mono_of_isPolyhedron hQ.isPolyhedron hQP) hinj.bijOn_image
  have hfullFront : doublePointPreimage f P ∩ Q = frontier Q := hfull.trans hfront.symm
  exact ⟨J, hJC, Q, hQ, hQinside, hfront, hfull, hpl, hQ.of_isPLHomeomorphOn hpl,
    (image_inter_doublePointSet_eq_image_frontier_of_inter_eq_frontier hQP hfullFront).trans
      (congrArg (fun A => f '' A) hfront),
    image_interior_inter_doublePointSet_eq_empty_of_inter_subset_frontier hQP hfullFront.subset⟩

end RauzyN4.AnnularInnermostDisk
