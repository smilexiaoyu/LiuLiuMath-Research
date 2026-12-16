import RauzyN4.RelativeClosedSideBarrier

/-! Failure of the closed ORIGINAL-side boundary map produces a genuine
disk in that same side away from its protected root. The open ambient is
used to produce the disk, then the separation barrier proves exact support. -/
noncomputable section
open Set Topology Classical
open scoped ContinuousMap
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear
namespace RauzyN4.RelativeClosedSideDisk
open MixedCoreGoal RelativeInnerCoreGoal RelativeClosedSideGoal RelativeClosedSideBarrier
open MixedCoreDiskGeometry ExteriorBoundaryInjectivity
set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000
variable {E:Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {V U S:Set E}

def ambientCore (h:ClosedSide V U S)(C:MultiCoreIn U) : MultiCoreIn V where
  complex:=C.complex
  finite_faces:=C.finite_faces
  manifold:=C.manifold
  inside:=C.inside.trans h.inside

theorem disk_from_closed_side_noninjectivity (h:ClosedSide V U S)
    (hdim:Module.finrank ℝ E=3)(C:MultiCoreIn U)(hP:Protected S C)
    (c:ConnectedComponents (boundaryComplex 3 C.complex).space)
    (x:(connectedComponentComplex (boundaryComplex 3 C.complex) c).space)
    (hbad:¬Function.Injective (FundamentalGroup.map
      (boundaryComponentExteriorInclusion C.complex C.manifold hdim U C.inside c) x)) :
    ∃(D:Set E)(r:(Fin 3→ℝ)→E),IsPLHomeomorphOn r (stdSimplex ℝ (Fin 3)) D ∧
      D∩C.carrier=r '' stdSimplexBoundary 2 ∧ D⊆U∩Sᶜ ∧
      ∃hb:r '' stdSimplexBoundary 2⊆(connectedComponentComplex (boundaryComplex 3 C.complex) c).space,
        ¬(ContinuousMap.inclusion hb).Nullhomotopic := by
  obtain ⟨j,hj,_⟩:=hP
  have hcj:c≠j:=by
    intro he
    subst c
    exact hbad (root_outer_injective h C hdim j hj x)
  have hk:∃g:FundamentalGroup (connectedComponentComplex (boundaryComplex 3 C.complex) c).space x,
      g≠1 ∧ FundamentalGroup.map
        (boundaryComponentExteriorInclusion C.complex C.manifold hdim U C.inside c) x g=1:=by
    by_contra hn
    apply hbad
    apply (injective_iff_map_eq_one _).mpr
    intro g hg
    by_contra hne
    exact hn ⟨g,hne,hg⟩
  obtain ⟨g,hg,hn⟩:=hk
  let A:=ambientCore h C
  let f:=boundaryComponentExteriorInclusion C.complex C.manifold hdim U C.inside c
  let q:C(↥(U∩(interior C.carrier)ᶜ),↥(V∩(interior C.carrier)ᶜ)):=
    ContinuousMap.inclusion (fun _ hx=>⟨h.inside hx.1,hx.2⟩)
  have hnV:FundamentalGroup.map
      (boundaryComponentExteriorInclusion A.complex A.manifold hdim V A.inside c) x g=1:=by
    have ht:FundamentalGroup.map
        (boundaryComponentExteriorInclusion A.complex A.manifold hdim V A.inside c) x g=
          FundamentalGroup.map q (f x) (FundamentalGroup.map f x g):=by
      induction g using Path.Homotopic.Quotient.ind with
      | mk a=>rfl
    rw [ht,show FundamentalGroup.map f x g=1 from hn,map_one]
  obtain ⟨D,r,hr,hDC,hDV,hb,hessential⟩:=whole_core_exterior_disk_of_nontrivial_kernel
    V h.ambient_open hdim A c x g hg hnV
  have hSC:S⊆C.carrier:=hj.symm.subset.trans
    ((ActualCoreComponents.component_subset _ j).trans (boundaryComplex_space_subset 3 C.complex))
  have hdis:Disjoint D S:=by
    apply disjoint_left.mpr
    intro z hz hs
    have hc:=hb (hDC.subset ⟨hz,hSC hs⟩)
    exact disjoint_left.mp (pairwise_disjoint_connectedComponentComplex_space
      (boundaryComplex 3 C.complex) hcj) hc (hj.symm.subset hs)
  obtain ⟨z,hz⟩:=rim_nonempty r
  have hm:(D∩U).Nonempty:=⟨z,(hDC.symm.subset hz).1,C.inside (hDC.symm.subset hz).2⟩
  have hDU:=connected_trapped h (show IsPLBall 2 D from ⟨r,hr⟩).isConnected hDV hdis hm
  exact ⟨D,r,hr,hDC,hDU,hb,hessential⟩

end RauzyN4.RelativeClosedSideDisk
