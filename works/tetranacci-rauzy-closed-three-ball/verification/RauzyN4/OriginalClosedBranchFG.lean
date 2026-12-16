import RauzyN4.OriginalClosedExteriorFG

/-! Original closed end branches are clopen retracts of the cleaned closed
exterior. This supplies their actual nonabelian finite generation without
asserting that arbitrary subgroups of finitely generated groups are fg. -/
noncomputable section
open Set Topology Classical
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear
namespace RauzyN4.OriginalClosedBranchFG
open SphericalCoreDomains OriginalFiniteEnds OriginalPLSurfaceCore OriginalSurfaceCoreExhaustion
open OriginalComplementComponents OriginalFiniteTails OriginalIncompressibleEndSurfaces
open OriginalCleanCoreGeometry OriginalCleanEndExhaustion
set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
local instance : LocallyPathConnectedSpace SphereThree:=
  ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 3)) SphereThree
variable {O:Set SphereThree}{hO:ControlledDomain O}{p:SphereThree}

theorem branches_disjoint (C:EndSurfaceCore O hO p) :
    Pairwise fun i j=>Disjoint (closedEndBranch C i) (closedEndBranch C j) := by
  letI:=actualComplementFinite O hO
  intro i j hij
  apply disjoint_left.mpr
  intro z hz hw
  rcases hz with hs|ht <;> rcases hw with hs'|ht'
  · exact disjoint_left.mp (OriginalSurfaceCoreExhaustion.surfaces_disjoint C hij) hs hs'
  · exact connectedComponentIn_subset _ _ ht'.1 (surface_subset_core C i hs)
  · exact connectedComponentIn_subset _ _ ht.1 (surface_subset_core C j hs')
  · exact disjoint_left.mp (regions_disjoint O hO.open_domain C.carrier C.inside
      (originalBase O hO) C.contains_separator hij) ht.1 ht'.1

theorem clean_closed_exterior_partition (C:EndSurfaceCore O hO p)
    (hfix:filledCore O C.carrier=C.carrier) :
    O∩(interior C.carrier)ᶜ=⋃i:Index O,closedEndBranch C i := by
  letI:=actualComplementFinite O hO
  have hfr:frontier C.carrier=⋃i:Index O,surface C i:=
    (congrArg frontier hfix).symm.trans (filled_frontier C)
  apply Subset.antisymm
  · rintro z ⟨hzO,hzI⟩
    by_cases hzC:z∈C.carrier
    · obtain ⟨i,hi⟩:=mem_iUnion.mp (hfr.subset ⟨subset_closure hzC,hzI⟩)
      exact mem_iUnion.mpr ⟨i,Or.inl hi⟩
    · have hu:z∈⋃i:Index O,OriginalFiniteTails.region O C.carrier i:=by
        by_contra hn
        exact hzC (hfix.subset hn)
      obtain ⟨i,hi⟩:=mem_iUnion.mp hu
      exact mem_iUnion.mpr ⟨i,Or.inr ⟨hi,hzO⟩⟩
  · exact iUnion_subset (fun i=>branchSubsetExterior C i)

theorem branch_closed_in_exterior (C:EndSurfaceCore O hO p)(i:Index O) :
    IsClosed {z:↥(O∩(interior C.carrier)ᶜ) | z.val∈closedEndBranch C i} := by
  let j:↥(O∩(interior C.carrier)ᶜ)→↥O:=fun z=>⟨z.val,z.property.1⟩
  have hj:Continuous j:=continuous_subtype_val.subtype_mk _
  exact (closedEndBranch_isClosed_in_original_domain C i).preimage hj

theorem clean_branch_clopen (C:EndSurfaceCore O hO p)
    (hfix:filledCore O C.carrier=C.carrier)(i:Index O) :
    IsClopen {z:↥(O∩(interior C.carrier)ᶜ) | z.val∈closedEndBranch C i} := by
  letI:=actualComplementFinite O hO
  let D:=O∩(interior C.carrier)ᶜ
  let V:Set D:={z | z.val∈closedEndBranch C i}
  have he:Vᶜ=⋃j:{j:Index O // j≠i},{z:D | z.val∈closedEndBranch C j.val}:=by
    ext z
    constructor
    · intro hz
      obtain ⟨j,hj⟩:=mem_iUnion.mp ((clean_closed_exterior_partition C hfix).subset z.property)
      refine mem_iUnion.mpr ⟨⟨j,?_⟩,hj⟩
      intro h
      apply hz
      change z.val∈closedEndBranch C i
      exact h ▸ hj
    · intro hz
      obtain ⟨j,hj⟩:=mem_iUnion.mp hz
      exact disjoint_left.mp (branches_disjoint C j.property) hj
  have hcomp:IsClosed Vᶜ:=by
    rw [he]
    exact isClosed_iUnion_of_finite (fun j=>branch_closed_in_exterior C j.val)
  exact ⟨branch_closed_in_exterior C i,isClosed_compl_iff.mp hcomp⟩

theorem closed_branch_fg_of_filled (C:EndSurfaceCore O hO p)(hp:p∉O)
    (hfix:filledCore O C.carrier=C.carrier)(i:Index O)(x:closedEndBranch C i) :
    Group.FG (FundamentalGroup (closedEndBranch C i) x) := by
  let hsub:=branchSubsetExterior C i
  obtain ⟨r,hr⟩:=InteriorHandlePi1.exists_retraction_of_clopen_subcarrier hsub
    (clean_branch_clopen C hfix i) x
  let j:=ContinuousMap.inclusion hsub
  letI:=OriginalClosedExteriorFG.original_closed_exterior_fg C hp (j x)
  exact DisconnectedCoverFG.fg_of_retraction r j hr x

/-- No filling or finite-generation hypothesis is requested from the caller.
The canonical clean core has the SAME actual original closed end branch. -/
theorem original_closed_branch_fg (C:EndSurfaceCore O hO p)(hp:p∉O)
    (i:Index O)(x:closedEndBranch C i) :
    Group.FG (FundamentalGroup (closedEndBranch C i) x) := by
  let D:=clean C hp
  have hg:∀y:closedEndBranch D i,Group.FG (FundamentalGroup (closedEndBranch D i) y):=
    closed_branch_fg_of_filled D hp (clean_filling_fixed C hp) i
  exact EndClosedExteriorFG.fg_homeomorph (Homeomorph.setCongr (clean_closed_branch C hp i)) hg x

end RauzyN4.OriginalClosedBranchFG
