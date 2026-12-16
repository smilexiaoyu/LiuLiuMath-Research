import RauzyN4.RetainedRelativeInnerStep

/-! SAME supplied proper essential disk, actual support ball, and actual
cut. The support contains that disk, avoids the protected root, and the
entire old carrier is unchanged outside it. Not just an existential surgery. -/
noncomputable section
open Set Topology Classical
open scoped ContinuousMap
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear
namespace RauzyN4.SuppliedDiskRetainedSurgery
open MixedCoreGoal MixedCoreDiskGeometry RelativeInnerCoreGoal RelativeBoundaryProtection
open BoundaryDeletionRetention
set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2300000
variable {E:Type}[NormedAddCommGroup E][NormedSpace ℝ E][FiniteDimensional ℝ E]{U:Set E}

theorem operate_supplied_disk
    (hdim : Module.finrank ℝ E = 3) (C : MultiCoreIn U)
    (c : ConnectedComponents (boundaryComplex 3 C.complex).space)
    (D : Set E) (r : (Fin 3 → ℝ) → E)
    (hr : IsPLHomeomorphOn r (stdSimplex ℝ (Fin 3)) D)
    (hDC : D ⊆ C.carrier)
    (hDfront : D ∩ frontier C.carrier = r '' stdSimplexBoundary 2)
    (hboundary : r '' stdSimplexBoundary 2 ⊆
      (connectedComponentComplex (boundaryComplex 3 C.complex) c).space)
    (hnon : ¬ (ContinuousMap.inclusion hboundary).Nullhomotopic) :
    ∀j:ConnectedComponents (boundaryComplex 3 C.complex).space,j≠c →
    ∃(T:MultiCoreIn U)(B:Set E),ActualComponentMixedStep T C ∧ Retains C.carrier T.carrier ∧
      IsPLBall 3 B ∧ D⊆B ∧ B⊆C.carrier ∧
      Disjoint B (connectedComponentComplex (boundaryComplex 3 C.complex) j).space ∧
      T.carrier∩Bᶜ=C.carrier∩Bᶜ := by
  intro j hjc
  obtain ⟨a, cA, hcomponent, hSA⟩ := exists_boundary_component_owner C.complex c
  let A := connectedComponentComplex C.complex a
  letI : Finite A.faces := (connectedComponentComplex_faces_finite C.complex a).to_subtype
  have hA : IsCombinatorialManifoldWithBoundary 3 A := C.manifold.connectedComponentComplex a
  have hAc : IsConnected A.space := isConnected_connectedComponentComplex_space C.complex a
  have hAU : A.space ⊆ U := (ActualCoreComponents.component_subset C.complex a).trans C.inside
  obtain ⟨hboundaryA, hnonA⟩ := essential_rim_transport hcomponent.symm hboundary hnon
  have hDball : IsPLBall 2 D := ⟨r, hr⟩
  obtain ⟨y, hy⟩ := rim_nonempty r
  have hDA : D ⊆ A.space := connected_subset_component_of_meets
    C.complex a hDball.isConnected hDC
      ⟨y, (hDfront.symm.subset hy).1, hSA (hboundary hy)⟩
  have hDfrontA : D ∩ frontier A.space = r '' stdSimplexBoundary 2 := by
    have heq : D ∩ frontier A.space = D ∩ frontier C.carrier := by
      rw [frontier_space_eq_boundaryComplex_space_of_finrank hdim A hA,
        ActualCoreComponents.boundary_component_space,
        ← frontier_space_eq_boundaryComplex_space_of_finrank hdim C.complex C.manifold]
      apply Subset.antisymm
      · exact fun _ hx => ⟨hx.1, hx.2.1⟩
      · exact fun _ hx => ⟨hx.1, hx.2, hDA hx.1⟩
    exact heq.trans hDfront
  obtain ⟨B, hBfin, hB, hBspace, hcover, hdis, _hBboundary, _hboundaryOld, _he⟩ :=
    ActualComponentRemainder.exists_actual_remainder C.complex C.manifold a
  letI : Finite B.faces := hBfin.to_subtype
  obtain ⟨d0,_,_⟩ := HandleReconstructionCertified.actual_interior_compression_with_reconstruction
    A hA hAc hdim cA D univ r hr hDA hDfrontA hboundaryA isOpen_univ (subset_univ _)
  let d:=RelativeInteriorRetarget.retarget d0 hAU
  obtain ⟨hsep,hnsep⟩:=RelativeInteriorRetarget.reconstruction d0 hAU hAc
  letI : Finite d.cut.faces := d.finite_faces.to_subtype
  have hcutdis : Disjoint d.cut.space B.space := hdis.mono d.cut_in_core Subset.rfl
  obtain ⟨L, hLfin, hL, hLspace, _hLboundary⟩ :=
    d.manifold.exists_space_disjoint_union d.cut B hB hcutdis
  have hBU : B.space ⊆ U := (hBspace.subset.trans sdiff_subset).trans C.inside
  let T : MultiCoreIn U := {
    complex := L
    finite_faces := hLfin
    manifold := hL
    inside := by rw [hLspace]; exact union_subset d.cut_in_open hBU }
  have hstep:ActualComponentMixedStep T C:=by
    refine ⟨a,B,hBfin,hB,hBspace,cA,D,r,hr,hboundaryA,hnonA,Or.inl ?_⟩
    exact ⟨hDA,hDfrontA,d,hsep,hnsep,hLspace⟩
  have hTC:T.carrier⊆C.carrier:=by
    rw [show T.carrier=L.space from rfl,hLspace]
    exact union_subset (d.cut_in_core.trans (ActualCoreComponents.component_subset C.complex a))
      (hBspace.subset.trans sdiff_subset)
  have hballS:Disjoint d.ball (connectedComponentComplex (boundaryComplex 3 C.complex) j).space:=by
    apply disjoint_left.mpr
    intro x hxB hxS
    have hxF:x∈frontier C.carrier:=by
      rw [frontier_space_eq_boundaryComplex_space_of_finrank hdim C.complex C.manifold]
      exact ActualCoreComponents.component_subset (boundaryComplex 3 C.complex) j hxS
    have hxFA:x∈frontier A.space:=by
      rw [frontier_space_eq_boundaryComplex_space_of_finrank hdim A hA,
        ActualCoreComponents.boundary_component_space,
        ←frontier_space_eq_boundaryComplex_space_of_finrank hdim C.complex C.manifold]
      exact ⟨hxF,d.ball_in_core hxB⟩
    have hxWall:=d.boundary_trace.subset ⟨hxB,hxFA⟩
    have hxc:=hcomponent.subset
      (ActualBoundarySurgery.wall_subset_selected_boundary_component hA hdim d cA hboundaryA hxWall)
    exact disjoint_left.mp (pairwise_disjoint_connectedComponentComplex_space
      (boundaryComplex 3 C.complex) hjc) hxS hxc
  have hmeet:(d.ball∩frontier C.carrier).Nonempty:=by
    obtain ⟨z,hz⟩:=rim_nonempty r
    exact ⟨z,d.disk_in_ball ((hDfront.symm.subset hz).1),(hDfront.symm.subset hz).2⟩
  have hdel:=ActualCutRetention.actual_whole_cut_deletion hdim C T a B hBspace D r d hLspace hmeet
  refine ⟨T,d.ball,hstep,BoundaryDeletionRetention.deletion_retains hdel,d.ball_isPLBall,
    d.disk_in_ball,d.ball_in_core.trans (ActualCoreComponents.component_subset C.complex a),hballS,?_⟩
  apply Subset.antisymm
  · exact inter_subset_inter_left _ hTC
  · rintro x ⟨hx,hxb⟩
    refine ⟨?_,hxb⟩
    change x∈L.space
    rw [hLspace]
    rcases hcover.subset hx with hxa|hxr
    · exact Or.inl ((d.restoration.symm.subset hxa).resolve_right hxb)
    · exact Or.inr hxr


end RauzyN4.SuppliedDiskRetainedSurgery
