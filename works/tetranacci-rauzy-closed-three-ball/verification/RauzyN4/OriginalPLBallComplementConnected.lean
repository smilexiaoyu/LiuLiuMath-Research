import RauzyN4.BallCompletionReduction
import RauzyN4.FrontierSideIdentity

/-! Literal complement of an original chart PL ball is connected in S3.
Only the accepted finite PL frontier/component theorem is reused. -/
noncomputable section
open Set Topology Classical
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear
namespace RauzyN4.OriginalPLBallComplementConnected
open SphericalCoreDomains R148ActualSphereCompactification OriginalPLSurfaceCore
set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
local instance : LocallyPathConnectedSpace SphereThree:=
  ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 3)) SphereThree
abbrev E:=EuclideanSpace ℝ (Fin 3)
local instance : DecidableEq E:=Classical.decEq _

theorem image_ball_complement_connected
    (f:E→SphereThree)(hf:IsOpenEmbedding f)(B:Set E)(hB:IsPLBall 3 B)
    (hne:(f '' B)ᶜ.Nonempty):IsConnected (f '' B)ᶜ:=by
  obtain ⟨N,hNf,hNB⟩:=hB.isPolyhedron.exists_simplicialComplex
  letI:Finite N.faces:=hNf.to_subtype
  have hNB':IsPLBall 3 N.space:=hNB.symm ▸ hB
  have hN:=hNB'.isCombinatorialManifoldWithBoundary
  have hnc:IsConnected N.space:=hNB'.isConnected
  have hbd:IsPLSphere 2 (boundaryComplex 3 N).space:=
    isPLSphere_boundaryComplex_space_of_isPLBall N hNB'
  letI:ConnectedSpace (boundaryComplex 3 N).space:=
    isConnected_iff_connectedSpace.mp hbd.isConnected
  obtain ⟨x,hx⟩:=hne
  have hxx:x∉f '' N.space:=by rwa [hNB]
  have eqcomp:∀y∈(f '' B)ᶜ,connectedComponentIn (f '' B)ᶜ y=connectedComponentIn (f '' B)ᶜ x:=by
    intro y hy
    have hyy:y∉f '' N.space:=by rwa [hNB]
    obtain ⟨i,hi,_⟩:=ActualPLExteriorFrontier.actual_frontier_unique_component N hN (by simp) hnc f hf hxx
    obtain ⟨j,hj,_⟩:=ActualPLExteriorFrontier.actual_frontier_unique_component N hN (by simp) hnc f hf hyy
    have hij:i=j:=Subsingleton.elim _ _
    have he:frontier (connectedComponentIn (f '' N.space)ᶜ y)=
        frontier (connectedComponentIn (f '' N.space)ᶜ x):=by rw [hi,hj,hij]
    have hh:=ActualPLExteriorFrontier.actual_component_eq_of_frontier_eq N hN (by simp) hnc f hf hyy hxx he
    rwa [hNB] at hh
  have heq:(f '' B)ᶜ=connectedComponentIn (f '' B)ᶜ x:=by
    apply Subset.antisymm
    · intro y hy
      rw [←eqcomp y hy]
      exact mem_connectedComponentIn hy
    · exact connectedComponentIn_subset _ _
  rw [heq]
  exact isConnected_connectedComponentIn_iff.mpr hx

theorem original_chart_ball_complement (p:SphereThree)(B:Set stablePlane)
    (hB:IsPLBall 3 (planeEuclideanHomeomorph '' B)):
    IsConnected (chartMap p '' B)ᶜ:=by
  let f:E→SphereThree:=chartMap p ∘ planeEuclideanHomeomorph.symm
  have hf:IsOpenEmbedding f:=(chartMap_openEmbedding p).comp planeEuclideanHomeomorph.symm.isOpenEmbedding
  have he:f '' (planeEuclideanHomeomorph '' B)=chartMap p '' B:=by
    rw [image_image]
    apply congrArg (fun g:stablePlane→SphereThree=>g '' B)
    funext x
    simp only [f,Function.comp_apply,planeEuclideanHomeomorph.symm_apply_apply]
  have hn:(chartMap p '' B)ᶜ.Nonempty:=by
    refine ⟨p,?_⟩
    rintro ⟨x,_,hx⟩
    exact PointCompletionCore.puncture_ne (chartMap p) p (chartMap_range p) x hx
  rw [←he] at hn ⊢
  exact image_ball_complement_connected f hf _ hB hn

end RauzyN4.OriginalPLBallComplementConnected
