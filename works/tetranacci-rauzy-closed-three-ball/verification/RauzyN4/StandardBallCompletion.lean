import RauzyN4.StandardBallCharts
import RauzyN4.FrozenOriginalBallUnionGoal
import Mathlib.Analysis.Normed.Module.Ball.Homeomorph

/-! Genuine compact closed-three-ball completion of Euclidean space.
The original inclusion is a homeomorphism onto the whole strict interior;
every added boundary point has the explicit correct half-space chart. -/
noncomputable section
open Set Metric Topology Classical
namespace RauzyN4.StandardBallCompletion
open StandardBallCharts CompletionGluing CompletionBoundaryCharts
set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
abbrev E:=EuclideanSpace ℝ (Fin 3)
abbrev Ball:=StandardBallCharts.ClosedCell 3

def openInclusion:ball (0:E) 1→Ball:=fun x=>
  ⟨x.val,(mem_ball_zero_iff.mp x.property).le⟩

theorem openInclusion_openEmbedding:IsOpenEmbedding openInclusion:=
  Topology.IsOpenEmbedding.inclusion
    (fun _ hx=>(mem_ball_zero_iff.mp hx).le)
    (isOpen_ball.preimage continuous_subtype_val)

def root:E→Ball:=openInclusion ∘ (Homeomorph.unitBall (E:=E))

theorem root_openEmbedding:IsOpenEmbedding root:=
  openInclusion_openEmbedding.comp (Homeomorph.unitBall (E:=E)).isOpenEmbedding

theorem range_root:range root={x:Ball|‖x.val‖<1}:=by
  rw [root,range_comp,(Homeomorph.unitBall (E:=E)).surjective.range_eq,image_univ]
  ext x
  constructor
  · rintro ⟨y,rfl⟩
    exact mem_ball_zero_iff.mp y.property
  · intro hx
    exact ⟨⟨x.val,mem_ball_zero_iff.mpr hx⟩,Subtype.ext rfl⟩

def ballHomeomorph:Ball≃ₜclosedBall (0:E) 1 where
  toFun x:=⟨x.val,mem_closedBall_zero_iff.mpr x.property⟩
  invFun x:=⟨x.val,mem_closedBall_zero_iff.mp x.property⟩
  left_inv _:=rfl
  right_inv _:=rfl
  continuous_toFun:=continuous_subtype_val.subtype_mk _
  continuous_invFun:=continuous_subtype_val.subtype_mk _

theorem ball_compact:CompactSpace Ball:=by
  letI:CompactSpace (closedBall (0:E) 1):=isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  exact ballHomeomorph.symm.compactSpace

theorem root_dense:Dense (range root):=by
  rw [range_root]
  intro x
  apply closure_subtype.mpr
  have he:(Subtype.val:Ball→E) '' {x:Ball|‖x.val‖<1}=ball (0:E) 1:=by
    ext y
    constructor
    · rintro ⟨x,hx,rfl⟩;exact mem_ball_zero_iff.mpr hx
    · intro hy;exact ⟨⟨y,(mem_ball_zero_iff.mp hy).le⟩,mem_ball_zero_iff.mp hy,rfl⟩
  change x.val∈closure ((Subtype.val:Ball→E) '' {x:Ball|‖x.val‖<1})
  rw [he,closure_ball (0:E) (by norm_num : (1:ℝ)≠0)]
  exact mem_closedBall_zero_iff.mpr x.property

def completion:Completion E where
  Carrier:=Ball
  topology:=inferInstance
  compact:=ball_compact
  hausdorff:=inferInstance
  inclusion:=⟨root,root_openEmbedding.continuous⟩
  open_embedding:=root_openEmbedding
  dense:=root_dense

theorem completion_core:completion.core={x:Ball|‖x.val‖<1}:=range_root

theorem boundary_charts:BoundaryCharts halfInterior completion:=by
  intro x hx
  have hn:‖x.val‖=1:=by
    have hnot:¬‖x.val‖<1:=by
      intro hlt
      apply hx
      exact completion_core.symm.subset hlt
    exact le_antisymm x.property (not_lt.mp hnot)
  obtain ⟨c,hc,he⟩:=boundary_point_has_actual_halfspace_chart x hn
  refine ⟨c,hc,?_⟩
  intro y hy
  rw [completion_core]
  exact he y hy

theorem euclidean_hasBoundaryCompletion:HasBoundaryCompletion E:=⟨completion,boundary_charts⟩

theorem transport_completion {X:Type}[TopologicalSpace X](h:X≃ₜE):HasBoundaryCompletion X:=
  ⟨completion.along h,boundaryCharts_along halfInterior completion h boundary_charts⟩

end RauzyN4.StandardBallCompletion
