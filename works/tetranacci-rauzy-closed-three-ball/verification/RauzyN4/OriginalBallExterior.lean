import RauzyN4.PLBallExterior
import RauzyN4.BallExhaustionPi1Cores

/-! The PL-ball exterior theorem is transported back to the ORIGINAL
spherical open domain, using the exact omitted-point chart and exact
image of the given ball. Chart transitions are not assumed PL. -/
noncomputable section
open Set Topology Classical
open scoped ContinuousMap
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear
namespace RauzyN4.OriginalBallExterior
open R148ActualSphereCompactification SphericalCoreDomains
set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
abbrev E:=EuclideanSpace ℝ (Fin 3)

def chart (p:SphereThree):E→SphereThree:=chartMap p ∘ planeEuclideanHomeomorph.symm

theorem chart_open (p:SphereThree):IsOpenEmbedding (chart p):=
  (chartMap_openEmbedding p).comp planeEuclideanHomeomorph.symm.isOpenEmbedding

theorem chart_ball_image (p:SphereThree)(B:Set stablePlane):
    chart p '' (planeEuclideanHomeomorph '' B)=chartMap p '' B:=by
  rw [image_image]
  apply congrArg (fun f:stablePlane→SphereThree=>f '' B)
  funext x
  simp only [chart,Function.comp_apply,planeEuclideanHomeomorph.symm_apply_apply]

theorem chart_domain_image (O:Set SphereThree)(p:SphereThree)(hp:p∉O):
    chart p '' (chart p ⁻¹' O)=O:=by
  apply image_preimage_eq_of_subset
  intro x hx
  obtain ⟨y,hy⟩:=domain_subset_range O p hp hx
  refine ⟨planeEuclideanHomeomorph y,?_⟩
  simpa only [chart,Function.comp_apply,planeEuclideanHomeomorph.symm_apply_apply] using hy

theorem transport_inclusion_injective {X:Type*}[TopologicalSpace X]
    {A B A' B':Set X}(hA:A=A')(hB:B=B')(hAB:A⊆B)(hAB':A'⊆B')
    (h:∀x:A,Function.Injective (FundamentalGroup.map (ContinuousMap.inclusion hAB) x)):
    ∀x:A',Function.Injective (FundamentalGroup.map (ContinuousMap.inclusion hAB') x):=by
  subst A'
  subst B'
  exact h

theorem original_exterior_injective (O:Set SphereThree)(hO:ControlledDomain O)
    (p:SphereThree)(hp:p∉O)(B:Set stablePlane)
    (hB:IsPLBall 3 (planeEuclideanHomeomorph '' B))(hBO:chartMap p '' B⊆O)
    (x:↥(O∩(interior (chartMap p '' B))ᶜ)):
    Function.Injective (FundamentalGroup.map
      (ContinuousMap.inclusion (inter_subset_left:O∩(interior (chartMap p '' B))ᶜ⊆O)) x):=by
  let V:Set E:=chart p ⁻¹' O
  let P:Set E:=planeEuclideanHomeomorph '' B
  have hPV:P⊆V:=by
    intro y hy
    exact hBO ((chart_ball_image p B).subset ⟨y,hy,rfl⟩)
  have hV:IsOpen V:=hO.open_domain.preimage (chart_open p).continuous
  have hi:=EmbeddedInclusionFaithful.image_inclusion_injective (chart p)
    (chart_open p).isEmbedding (inter_subset_left:V∩(interior P)ᶜ⊆V)
    (PLBallExterior.set_ball_exterior_injective (by simp [E]) hV P hB hPV)
  have he:chart p '' (V∩(interior P)ᶜ)=O∩(interior (chartMap p '' B))ᶜ:=by
    exact (Set.image_sdiff (chart_open p).injective V (interior P)).trans
      (congrArg₂ (fun A D:Set SphereThree=>A∩Dᶜ) (chart_domain_image O p hp)
        ((EmbeddedPLCoreCollar.image_interior (chart p) (chart_open p) P).trans
          (congrArg interior (chart_ball_image p B))))
  exact transport_inclusion_injective he (chart_domain_image O p hp)
    (image_mono inter_subset_left) inter_subset_left hi x

theorem original_exterior_group_trivial (O:Set SphereThree)(hO:ControlledDomain O)
    (p:SphereThree)(hp:p∉O)[SimplyConnectedSpace O](B:Set stablePlane)
    (hB:IsPLBall 3 (planeEuclideanHomeomorph '' B))(hBO:chartMap p '' B⊆O)
    (x:↥(O∩(interior (chartMap p '' B))ᶜ)):
    Subsingleton (FundamentalGroup ↥(O∩(interior (chartMap p '' B))ᶜ) x):=
  ⟨fun a b=>original_exterior_injective O hO p hp B hB hBO x (Subsingleton.elim _ _)⟩

end RauzyN4.OriginalBallExterior
