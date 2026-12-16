import RauzyN4.OriginalPLBallComplementConnected
import RauzyN4.FrozenObstructedEssentialEndGoal

/-! Identify the actual filling side of a selected ORIGINAL end sphere.
The same filling ball must contain the entire original core, and its
complement is exactly the original ambient region of that end label. -/
noncomputable section
open Set Topology Classical
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear
namespace RauzyN4.OriginalEndSphereEngulfing
open R148ActualSphereCompactification SphericalCoreDomains FiniteCapDecomposition
open OriginalFiniteEnds OriginalPLSurfaceCore OriginalSurfaceCoreExhaustion
open OriginalComplementComponents OriginalFiniteTails OriginalRegionLayerGeometry
open ObstructedEssentialEndGoal
set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000
local instance : DecidableEq R3Coordinates:=Classical.decEq _
local instance : LocallyPathConnectedSpace SphereThree:=
  ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 3)) SphereThree
variable {O:Set SphereThree}{hO:ControlledDomain O}{p:SphereThree}

theorem actual_filling_side (C:EndSurfaceCore O hO p)(i:Index O)
    (B:Set stablePlane)(hBc:IsCompact B)(hB:IsPLBall 3 (planeEuclideanHomeomorph '' B))
    (hBO:chartMap p '' B⊆O)(hfr:frontier (chartMap p '' B)=surface C i):
    regionOf C i=(chartMap p '' B)ᶜ ∧ C.carrier⊆chartMap p '' B:=by
  letI:=actualComplementFinite O hO
  let Q:Set SphereThree:=chartMap p '' B
  have hc:IsConnected (regionOf C i):=region_connected O C.carrier C.inside i
  have hq:IsClosed Q:=(hBc.image (chartMap p).continuous).isClosed
  have hd:Disjoint (regionOf C i) (frontier Q):=by
    rw [hfr]
    apply disjoint_left.mpr
    intro x hr hs
    exact connectedComponentIn_subset _ _ hr (surface_subset_core C i hs)
  have hRQ:regionOf C i⊆Qᶜ:=by
    rcases EssentialAnchorSeparation.connected_avoiding_frontier hc.isPreconnected hq hd with hi|ho
    · have hr:(representative O i).val∈regionOf C i:=
        mem_connectedComponentIn (representative_outside_core O C.carrier C.inside i)
      exact ((representative O i).property (hBO (interior_subset (hi hr)))).elim
    · exact ho
  have he:regionOf C i=Qᶜ:=FrontierSideIdentity.region_eq_complement
    (regionOf_open C i) (OriginalPLBallComplementConnected.original_chart_ball_complement p B hB).isPreconnected
    (((surface_ambient_region_frontier C i).trans hfr.symm).subset.trans hq.frontier_subset)
    hRQ hc.nonempty
  refine ⟨he,?_⟩
  intro x hx
  by_contra hn
  exact connectedComponentIn_subset _ _ (he.symm.subset hn) hx

def planeSurface (C:EndSurfaceCore O hO p)(i:Index O):Set stablePlane:=
  stableChart.symm '' (surfaceComplex C i).space

theorem surface_image (C:EndSurfaceCore O hO p)(i:Index O):
    chartMap p '' planeSurface C i=surface C i:=by
  rw [planeSurface,image_image]
  rfl

theorem planeSurface_sphere (C:EndSurfaceCore O hO p)(i:Index O)
    (h:IsPLSphere 2 (surfaceComplex C i).space):
    IsPLSphere 2 (planeEuclideanHomeomorph '' planeSurface C i):=by
  let e:R3Coordinates≃L[ℝ]EuclideanSpace ℝ (Fin 3):=(EuclideanSpace.equiv (Fin 3) ℝ).symm
  have hpl:IsPLHomeomorphOn e (surfaceComplex C i).space (e '' (surfaceComplex C i).space):=
    isPLHomeomorphOn_of_isPiecewiseAffineOn_of_bijOn h.isPolyhedron
      ((isPiecewiseAffineOn_of_affine e.toLinearMap.toAffineMap isOpen_univ).mono_of_isPolyhedron
        h.isPolyhedron (subset_univ _)) e.injective.injOn.bijOn_image
  have him:planeEuclideanHomeomorph '' planeSurface C i=e '' (surfaceComplex C i).space:=by
    rw [planeSurface,image_image]
    apply congrArg (fun f:R3Coordinates→EuclideanSpace ℝ (Fin 3)=>f '' (surfaceComplex C i).space)
    funext x
    ext j
    fin_cases j <;> rfl
  rw [him]
  exact h.of_isPLHomeomorphOn hpl

theorem selected_sphere_engulfs_original_core (C:EndSurfaceCore O hO p)(hp:p∉O)
    (hSF:ChartwiseSphereFilling O)(i:Index O)(hs:IsPLSphere 2 (surfaceComplex C i).space):
    ∃B:Set stablePlane,IsCompact B ∧ IsPLBall 3 (planeEuclideanHomeomorph '' B) ∧
      chartMap p '' B⊆O ∧ frontier (chartMap p '' B)=surface C i ∧
      regionOf C i=(chartMap p '' B)ᶜ ∧ C.carrier⊆chartMap p '' B:=by
  have hSO:planeSurface C i⊆chartDomain O p:=by
    intro x hx
    exact C.inside (surface_subset_core C i ((surface_image C i).subset ⟨x,hx,rfl⟩))
  obtain ⟨B,hBc,hBS,hB,hBO⟩:=hSF p hp (planeSurface C i) (planeSurface_sphere C i hs) hSO
  have hb:chartMap p '' B⊆O:=by rintro x ⟨y,hy,rfl⟩;exact hBO hy
  have hfr:frontier (chartMap p '' B)=surface C i:=by
    have he:(chartMap p) ⁻¹' frontier (chartMap p '' B)=frontier B:=by
      rw [(chartMap_openEmbedding p).isOpenMap.preimage_frontier_eq_frontier_preimage
        (chartMap p).continuous,Set.preimage_image_eq _ (chartMap_openEmbedding p).injective]
    have him:frontier (chartMap p '' B)=chartMap p '' frontier B:=by
      apply Subset.antisymm
      · intro x hx
        obtain ⟨y,hy,rfl⟩:=(hBc.image (chartMap p).continuous).isClosed.frontier_subset hx
        exact ⟨y,he.subset hx,rfl⟩
      · rintro x ⟨y,hy,rfl⟩
        exact he.symm.subset hy
    rw [him,hBS,surface_image]
  have he:=actual_filling_side C i B hBc hB hb hfr
  exact ⟨B,hBc,hB,hb,hfr,he⟩

end RauzyN4.OriginalEndSphereEngulfing
