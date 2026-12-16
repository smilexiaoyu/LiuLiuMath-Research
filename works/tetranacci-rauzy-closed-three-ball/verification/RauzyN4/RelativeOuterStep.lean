import RauzyN4.RelativeClosedSideDisk
import RauzyN4.RelativeSupportedExteriorHandle

/-! Actual exterior handles supported in the open part of the SAME closed
side. Untouched components and the literal early boundary germ are retained. -/
noncomputable section
open Set Topology Classical
open scoped ContinuousMap
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear
namespace RauzyN4.RelativeOuterStep
open MixedCoreGoal MixedCoreDiskGeometry RelativeInnerCoreGoal RelativeClosedSideGoal
open RelativeClosedSideBarrier RelativeClosedSideDisk
set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000
variable {E:Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {V U S:Set E}

theorem exists_outer_step_in_closed_side
    (h:ClosedSide V U S) (hdim : Module.finrank ℝ E = 3) (C : MultiCoreIn U)
    (c : ConnectedComponents (boundaryComplex 3 C.complex).space)
    (D : Set E) (r : (Fin 3 → ℝ) → E)
    (hr : IsPLHomeomorphOn r (stdSimplex ℝ (Fin 3)) D)
    (hDC : D ∩ C.carrier = r '' stdSimplexBoundary 2) (hDU : D ⊆ U∩Sᶜ)
    (hboundary : r '' stdSimplexBoundary 2 ⊆
      (connectedComponentComplex (boundaryComplex 3 C.complex) c).space)
    (hnon : ¬ (ContinuousMap.inclusion hboundary).Nullhomotopic) :
    ∃T:MultiCoreIn U,ActualComponentMixedStep T C ∧ C.carrier⊆T.carrier ∧
      ∃W:Set E,IsOpen W ∧ S⊆W ∧ T.carrier∩W=C.carrier∩W := by
  obtain ⟨a, cA, hcomponent, hSA⟩ := exists_boundary_component_owner C.complex c
  let A := connectedComponentComplex C.complex a
  letI : Finite A.faces := (connectedComponentComplex_faces_finite C.complex a).to_subtype
  have hA : IsCombinatorialManifoldWithBoundary 3 A := C.manifold.connectedComponentComplex a
  have hAc : IsConnected A.space := isConnected_connectedComponentComplex_space C.complex a
  have hAC : A.space ⊆ C.carrier := ActualCoreComponents.component_subset C.complex a
  obtain ⟨hboundaryA, hnonA⟩ := essential_rim_transport hcomponent.symm hboundary hnon
  obtain ⟨B, hBfin, hB, hBspace, hcover, hdis, _hBboundary, _hboundaryOld, _he⟩ :=
    ActualComponentRemainder.exists_actual_remainder C.complex C.manifold a
  letI : Finite B.faces := hBfin.to_subtype
  have hDA : D ∩ A.space = r '' stdSimplexBoundary 2 := by
    apply Subset.antisymm
    · exact fun _ hx => hDC.subset ⟨hx.1, hAC hx.2⟩
    · exact fun _ hx => ⟨(hDC.symm.subset hx).1, hSA (hboundary hx)⟩
  have hDB : Disjoint D B.space := by
    apply disjoint_left.mpr
    intro x hxD hxB
    have hxrim := hDC.subset ⟨hxD, (hBspace.subset hxB).1⟩
    exact (hBspace.subset hxB).2 (hSA (hboundary hxrim))
  let P:Set E:=(U∩Sᶜ)∩B.spaceᶜ
  have hP:IsOpen P:=h.inner_open.inter (isPolyhedron_space B).isClosed.isOpen_compl
  have hDP:D⊆P:=fun x hx=>⟨hDU hx,disjoint_left.mp hDB hx⟩
  have hAU':A.space⊆U∩B.spaceᶜ:=fun x hx=>⟨C.inside (hAC hx),disjoint_left.mp hdis hx⟩
  obtain ⟨d,hball⟩:=RelativeSupportedExteriorHandle.actual_exterior_handle_supported
    A hA hAc hdim cA D (U∩B.spaceᶜ) r hr hDA hboundaryA
    P hP hDP (fun _ hx=>⟨hx.1.1,hx.2⟩) hAU'
  letI : Finite d.complex.faces := d.finite_faces.to_subtype
  have hnewdis : Disjoint d.complex.space B.space := by
    apply disjoint_left.mpr
    intro x hx hxB
    exact (d.union_inside (d.union_eq.subset hx)).2 hxB
  obtain ⟨L, hLfin, hL, hLspace, _hLboundary⟩ :=
    d.manifold.exists_space_disjoint_union d.complex B hB hnewdis
  have hnewU : d.complex.space ⊆ U := fun x hx => (d.union_inside (d.union_eq.subset hx)).1
  have hBU : B.space ⊆ U := (hBspace.subset.trans sdiff_subset).trans C.inside
  let T : MultiCoreIn U := {
    complex := L
    finite_faces := hLfin
    manifold := hL
    inside := by rw [hLspace]; exact union_subset hnewU hBU }
  have hs:ActualComponentMixedStep T C:=by
    refine ⟨a,B,hBfin,hB,hBspace,cA,D,r,hr,hboundaryA,hnonA,Or.inr ?_⟩
    exact ⟨hDC,fun _ hx=>(hDU hx).1,d,hLspace⟩
  have hCT:C.carrier⊆T.carrier:=by
    rw [show T.carrier=L.space from rfl,hLspace,d.union_eq]
    intro x hx
    rcases hcover.subset hx with ha|hb
    · exact Or.inl (Or.inl ha)
    · exact Or.inr hb
  refine ⟨T,hs,hCT,d.ballᶜ,d.ball_isPLBall.isPolyhedron.isClosed.isOpen_compl,?_,?_⟩
  · intro x hx hb
    exact (hball hb).1.2 hx
  · rw [show T.carrier=L.space from rfl,hLspace,d.union_eq]
    ext x
    constructor
    · rintro ⟨(ha|hball')|hb,hn⟩
      · exact ⟨hcover.symm.subset (Or.inl ha),hn⟩
      · exact (hn hball').elim
      · exact ⟨hcover.symm.subset (Or.inr hb),hn⟩
    · rintro ⟨hx,hn⟩
      refine ⟨?_,hn⟩
      rcases hcover.subset hx with ha|hb
      · exact Or.inl (Or.inl ha)
      · exact Or.inr hb

theorem exists_relative_mixed_step (h:ClosedSide V U S)(hdim:Module.finrank ℝ E=3)
    (C:MultiCoreIn U)(hP:Protected S C)(hbad:¬BiIncompressible hdim C) :
    ∃T:MultiCoreIn U,ActualComponentMixedStep T C ∧ Protected S T ∧
      ∃W:Set E,IsOpen W ∧ S⊆W ∧ T.carrier∩W=C.carrier∩W := by
  by_cases hI:InnerIncompressible C
  · have hO:¬OuterIncompressible hdim C:=fun ho=>hbad ⟨hI,ho⟩
    unfold OuterIncompressible at hO
    push_neg at hO
    obtain ⟨c,x,hx⟩:=hO
    obtain ⟨D,r,hr,hDC,hDU,hb,hne⟩:=disk_from_closed_side_noninjectivity h hdim C hP c x hx
    obtain ⟨T,hs,_,W,hW,hSW,hg⟩:=exists_outer_step_in_closed_side h hdim C c D r hr hDC hDU hb hne
    exact ⟨T,hs,protected_of_germ h C T hdim hP W hW hSW hg,W,hW,hSW,hg⟩
  · obtain ⟨T,hs,_,hT,W,hW,hSW,hg⟩:=
      RelativeInnerStep.exists_step_preserving_protected_surface hdim S C hP hI
    exact ⟨T,hs,hT,W,hW,hSW,hg⟩

end RauzyN4.RelativeOuterStep
