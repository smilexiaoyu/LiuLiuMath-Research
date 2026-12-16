import RauzyN4.RelativeClosedSideBarrier

/-! All closed-side barrier inputs are PROVED for the original selected
closed end in the fixed omitted-point chart. The source/target are unchanged. -/
noncomputable section
open Set Topology Classical
open scoped ContinuousMap
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear
namespace RauzyN4.OriginalClosedSideGeometry
open SphericalCoreDomains OriginalPLSurfaceCore OriginalSurfaceCoreExhaustion
open OriginalComplementComponents OriginalFiniteTails OriginalIncompressibleEndSurfaces
open OriginalRegionLayerGeometry OriginalRelativeLayerSource RelativeClosedSideGoal
set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2300000
local instance : DecidableEq R3Coordinates:=Classical.decEq _
variable {O:Set SphereThree}{hO:ControlledDomain O}{p:SphereThree}

def ambientCoordinates (O:Set SphereThree)(p:SphereThree):Set R3Coordinates:=coordinateChart p ⁻¹' O
def endCoordinates (C:EndSurfaceCore O hO p)(i:Index O):Set R3Coordinates:=
  coordinateChart p ⁻¹' closedEndBranch C i

theorem end_image (C:EndSurfaceCore O hO p)(hp:p∉O)(i:Index O) :
    coordinateChart p '' endCoordinates C i=closedEndBranch C i := by
  apply image_preimage_eq_of_subset
  intro x hx
  obtain ⟨y,hy⟩:=domain_subset_range O p hp ((branchSubsetExterior C i hx).1)
  exact ⟨stableChart y,by simpa only [coordinateChart,Function.comp_apply,stableChart.symm_apply_apply] using hy⟩

theorem original_closed_side (C:EndSurfaceCore O hO p)(hp:p∉O)(i:Index O) :
    ClosedSide (ambientCoordinates O p) (endCoordinates C i) (rootCoordinates C i) := by
  let f:=coordinateChart p
  have hf:=coordinateChart_open p
  let S:=rootCoordinates C i
  let U:=endCoordinates C i
  let LC:=connectedComponentComplex (boundaryComplex 3 C.complex) (surfaceIndex C i)
  letI:Finite LC.faces:=(connectedComponentComplex_faces_finite _ _).to_subtype
  have hSU:S⊆U:=fun x hx=>Or.inl ⟨x,hx,rfl⟩
  have hinner:U∩Sᶜ=f ⁻¹' tail O C.carrier i:=by
    ext x
    constructor
    · rintro ⟨hu,hs⟩
      rcases hu with hr|ht
      · obtain ⟨y,hy,he⟩:=hr
        have heq:y=x:=hf.injective he
        exact (hs (heq ▸ hy)).elim
      · exact ht
    · intro ht
      refine ⟨Or.inr ht,?_⟩
      intro hs
      exact connectedComponentIn_subset _ _ ht.1
        (surface_subset_core C i ⟨x,hs,rfl⟩)
  have hout:ambientCoordinates O p∩Uᶜ=f ⁻¹' (O∩(closure (regionOf C i))ᶜ):=by
    change (f ⁻¹' O)∩(f ⁻¹' closedEndBranch C i)ᶜ=_
    rw [closedEndBranch_eq_original_relative_closure]
    ext x
    simp only [mem_inter_iff,mem_preimage,mem_compl_iff]
    tauto
  refine {
    ambient_open := hO.open_domain.preimage hf.continuous
    inside := fun x hx=>(branchSubsetExterior C i hx).1
    root_closed := (isPolyhedron_space LC).isClosed
    root_inside := hSU
    inner_open := ?_
    outer_open := ?_
    root_injective := ?_ }
  · rw [hinner]
    exact ((regionOf_open C i).inter hO.open_domain).preimage hf.continuous
  · rw [hout]
    exact (hO.open_domain.inter isClosed_closure.isOpen_compl).preimage hf.continuous
  · let e:S≃ₜsurface C i:=hf.isEmbedding.homeomorphImage S
    let es:C(S,surface C i):=⟨e,e.continuous⟩
    let a:C(S,U):=ContinuousMap.inclusion hSU
    let t:C(U,closedEndBranch C i):=
      ⟨fun x=>⟨f x.val,x.property⟩,(hf.continuous.comp continuous_subtype_val).subtype_mk _⟩
    intro b g z he
    have hinj:Function.Injective (FundamentalGroup.map es b):=
      (bijective_fundamentalGroup_map_of_homotopyEquiv_leftInverse
        e.symm.toHomotopyEquiv es (fun x=>e.symm_apply_apply x) b).1
    apply hinj
    apply selected_original_branch_pi1_injective C hp i (es b)
    have ht (w:FundamentalGroup S b):
        FundamentalGroup.map (surfaceToBranch C i) (es b) (FundamentalGroup.map es b w)=
          FundamentalGroup.map t (a b) (FundamentalGroup.map a b w):=by
      induction w using Path.Homotopic.Quotient.ind with
      | mk q=>rfl
    rw [ht g,ht z,he]

end RauzyN4.OriginalClosedSideGeometry
