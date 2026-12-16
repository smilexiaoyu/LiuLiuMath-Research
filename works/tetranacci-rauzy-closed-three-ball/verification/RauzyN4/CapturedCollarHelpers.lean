import RauzyN4.CapturedOpenCover

/-! Small reusable based-map facts and path connectivity of a genuine
collar thickening. They are not substitutes for an end-product theorem. -/
noncomputable section
open Set Topology Classical
open scoped ContinuousMap
open DifferentialGeometry.Topology DifferentialGeometry.Topology.VanKampen
namespace RauzyN4.CapturedCollarHelpers
open TerminalCollarPrimitives
set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
universe u

theorem surjective_mapOfEq_iff {A B:Type u}[TopologicalSpace A][TopologicalSpace B]
    (f:C(A,B))(a:A)(b:B)(h:f a=b):
    Function.Surjective (FundamentalGroup.mapOfEq f h) ↔ Function.Surjective (FundamentalGroup.map f a):=by
  subst b
  have he:FundamentalGroup.mapOfEq f (rfl:f a=f a)=FundamentalGroup.map f a:=by
    ext g
    exact eq_of_heq (fundamentalGroup_mapOfEq_heq_map f a (f a) rfl g)
  rw [he]

theorem retraction_map_surjective {A B:Type u}[TopologicalSpace A][TopologicalSpace B]
    (j:C(A,B))(r:C(B,A))(h:Function.LeftInverse r j)(a:A):
    Function.Surjective (FundamentalGroup.map r (j a)):=by
  apply (surjective_mapOfEq_iff r (j a) a (h a)).mp
  intro g
  exact ⟨FundamentalGroup.map j a g,fundamentalGroup_mapOfEq_leftInverse j r h a g⟩

theorem composite_map_surjective {A B D:Type u}
    [TopologicalSpace A][TopologicalSpace B][TopologicalSpace D]
    (f:C(A,B))(g:C(B,D))(a:A)
    (hf:Function.Surjective (FundamentalGroup.map f a))
    (hg:Function.Surjective (FundamentalGroup.map g (f a))):
    Function.Surjective (FundamentalGroup.map (g.comp f) a):=by
  intro q
  obtain ⟨v,hv⟩:=hg q
  obtain ⟨w,hw⟩:=hf v
  refine ⟨w,?_⟩
  change Path.Homotopic.Quotient.map w (g.comp f)=q
  rw [Path.Homotopic.Quotient.map_comp]
  exact (congrArg (FundamentalGroup.map g (f a)) hw).trans hv

theorem neighborhood_pathConnected {S X:Type u}[TopologicalSpace S][TopologicalSpace X]
    [PathConnectedSpace S]{e:S→X}(c:ThreeManifold.TwoSidedCollar e){P:Set X}
    (hP:IsClosed P)(hfr:frontier P⊆range e)(he:range e⊆P)(hp:IsPathConnected P):
    IsPathConnected (domainNeighborhood c P):=by
  have hr:IsPathConnected c.range:=isPathConnected_range c.isOpenEmbedding_toFun.continuous
  obtain ⟨s⟩:=(inferInstance : Nonempty S)
  have hm:(P∩c.range).Nonempty:=⟨e s,he ⟨s,rfl⟩,⟨(s,0),c.zero_eq s⟩⟩
  have hEq:P∪c.range=domainNeighborhood c P:=by
    apply Subset.antisymm
    · exact union_subset (subset_domainNeighborhood c hP hfr) subset_union_right
    · exact union_subset (interior_subset.trans subset_union_left) subset_union_right
  exact hEq ▸ hp.union hr hm

end RauzyN4.CapturedCollarHelpers
