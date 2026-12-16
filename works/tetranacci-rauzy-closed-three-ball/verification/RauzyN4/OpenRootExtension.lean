import RauzyN4.RootOnlyCollarRetraction
import RauzyN4.FrozenClosedEndCarrierGoal

/-! An explicit open enlargement that fixes the entire original closed
side. Points moved by its retraction land only on the protected root. -/
noncomputable section
open Set Topology Classical
open scoped ContinuousMap
open DifferentialGeometry.Topology
namespace RauzyN4.OpenRootExtension
set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
variable {E:Type*}[TopologicalSpace E]

structure Data (U S:Set E) where
  neighborhood:Set E
  isOpen:IsOpen neighborhood
  contains:U⊆neighborhood
  retract:C(neighborhood,U)
  fixes:∀x:U,retract ⟨x.val,contains x.property⟩=x
  fixed_or_root:∀x:neighborhood,(retract x).val=x.val ∨ (retract x).val∈S

theorem produce (V U S:Set E)(hV:IsOpen V)(hUV:U⊆V)(hSU:S⊆U)
    (c:ThreeManifold.TwoSidedCollar (ContinuousMap.inclusion (hSU.trans hUV)))
    (hreg:closure (interior ((Subtype.val:V→E) ⁻¹' U))=(Subtype.val:V→E) ⁻¹' U)
    (hfr:frontier ((Subtype.val:V→E) ⁻¹' U)=
      range (ContinuousMap.inclusion (hSU.trans hUV))) : Nonempty (Data U S) := by
  let K:Set V:=(Subtype.val:V→E) ⁻¹' U
  have hK:IsClosed K:=by
    change IsClosed ((Subtype.val:V→E) ⁻¹' U)
    rw [←hreg]
    exact isClosed_closure
  obtain ⟨d,_,hd⟩:=TerminalCollarOrientation.exists_outward_collar c hreg
    (c.frontier_zero_of_disjoint_rest (hfr.trans (union_empty _).symm) (disjoint_empty _))
  let N:=RootOnlyCollarRetraction.domainNeighborhood d K
  have hKN:K⊆N:=RootOnlyCollarRetraction.subset_domainNeighborhood d hK hfr.subset
  let W:Set E:=(Subtype.val:V→E) '' N
  let e:N≃ₜW:=Topology.IsEmbedding.subtypeVal.homeomorphImage N
  let r:=RootOnlyCollarRetraction.domainRetraction d hd
  let f:C(W,U):=⟨fun x=>⟨(r (e.symm x)).val.val,(r (e.symm x)).property⟩,
    (continuous_subtype_val.comp (continuous_subtype_val.comp (r.continuous.comp e.symm.continuous))).subtype_mk _⟩
  have hUW:U⊆W:=fun x hx=>⟨⟨x,hUV hx⟩,hKN hx,rfl⟩
  refine ⟨{
    neighborhood := W
    isOpen := hV.isOpenEmbedding_subtypeVal.isOpenMap _
      (RootOnlyCollarRetraction.isOpen_domainNeighborhood d K)
    contains := hUW
    retract := f
    fixes := ?_
    fixed_or_root := ?_ }⟩
  · intro x
    let y:K:=⟨⟨x.val,hUV x.property⟩,x.property⟩
    let z:N:=⟨y.val,hKN y.property⟩
    have hz:e z=⟨x.val,hUW x.property⟩:=rfl
    change (⟨(r (e.symm ⟨x.val,hUW x.property⟩)).val.val,_⟩:U)=x
    rw [←hz,e.symm_apply_apply]
    apply Subtype.ext
    exact congrArg (fun a:K=>a.val.val)
      (RootOnlyCollarRetraction.domainRetraction_leftInverse d hK hfr.subset hd y)
  · intro x
    have hx:(e.symm x).val.val=x.val:=congrArg Subtype.val (e.apply_symm_apply x)
    rcases RootOnlyCollarRetraction.fixed_or_root d hd (e.symm x) with hf|hr
    · exact Or.inl ((congrArg Subtype.val hf).trans hx)
    · obtain ⟨s,hs⟩:=hr
      exact Or.inr (show (r (e.symm x)).val.val∈S from (congrArg Subtype.val hs) ▸ s.property)

end RauzyN4.OpenRootExtension
