import RauzyN4.FrozenRelativeNeighborhoodGoal

/-! Strong deformation of literal nested subsets gives the literal
inclusion equivalence. These maps preserve original points and basepoints;
no arbitrary abstract group isomorphism replaces the inclusion. -/
noncomputable section
open Set Topology Classical
open scoped ContinuousMap
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Homotopy
namespace RauzyN4.LiteralDeformationMaps
set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
variable {X:Type}[TopologicalSpace X]{P N:Set X}

def coreHomeomorph (h:P⊆N):P≃ₜ{x:N|x.val∈P} where
  toFun x:=⟨⟨x.val,h x.property⟩,x.property⟩
  invFun y:=⟨y.val.val,y.property⟩
  left_inv _:=rfl
  right_inv _:=rfl
  continuous_toFun:=(continuous_subtype_val.subtype_mk _).subtype_mk _
  continuous_invFun:=(continuous_subtype_val.comp continuous_subtype_val).subtype_mk _

def retract (h:P⊆N)(r:StrongDeformationRetract {x:N|x.val∈P}):C(N,P):=
  (⟨(coreHomeomorph h).symm,(coreHomeomorph h).symm.continuous⟩:C({x:N|x.val∈P},P)).comp r.retraction

def equiv (h:P⊆N)(r:StrongDeformationRetract {x:N|x.val∈P}):N≃ₕP:=
  r.toHomotopyEquiv.trans (coreHomeomorph h).symm.toHomotopyEquiv

theorem fixes_core (h:P⊆N)(r:StrongDeformationRetract {x:N|x.val∈P}):
    Function.LeftInverse (retract h r) (Set.inclusion h):=by
  intro x
  apply Subtype.ext
  change ((r.retraction (Set.inclusion h x)).val).val=x.val
  have hx:(Set.inclusion h x:N)∈{z:N|z.val∈P}:=x.property
  exact congrArg (fun z:N=>z.val) (r.retraction_eq hx)

theorem original_inclusion_bijective (h:P⊆N)(r:StrongDeformationRetract {x:N|x.val∈P})(x:P):
    Function.Bijective (FundamentalGroup.map (ContinuousMap.inclusion h) x):=
  bijective_fundamentalGroup_map_of_homotopyEquiv_leftInverse (equiv h r)
    (ContinuousMap.inclusion h) (fixes_core h r) x

theorem pathConnected (h:P⊆N)(r:StrongDeformationRetract {x:N|x.val∈P})(hP:IsPathConnected P):
    IsPathConnected N:=by
  letI:PathConnectedSpace P:=isPathConnected_iff_pathConnectedSpace.mp hP
  exact isPathConnected_iff_pathConnectedSpace.mpr
    (DifferentialGeometry.Topology.pathConnectedSpace_of_homotopyEquiv (equiv h r).symm)

theorem exact_root_germ {W V:Set X}(h:P⊆N)(hNW:N⊆W)(hg:P∩V=W∩V):N∩V=W∩V:=by
  apply Subset.antisymm (inter_subset_inter_left _ hNW)
  intro x hx
  exact ⟨h (hg.symm.subset hx).1,hx.2⟩

/-- All relations, not only generators, pull back along the ORIGINAL map. -/
theorem original_kernel_triangle {A B C:Type}[TopologicalSpace A][TopologicalSpace B][TopologicalSpace C]
    (j:C(A,B))(f:C(B,C))(x:A):
    (FundamentalGroup.map f (j x)).comp (FundamentalGroup.map j x)=FundamentalGroup.map (f.comp j) x:=by
  ext g
  induction g using Path.Homotopic.Quotient.ind with
  | mk a=>rfl

theorem injectivity_equivalent {A B C:Type}[TopologicalSpace A][TopologicalSpace B][TopologicalSpace C]
    (j:C(A,B))(f:C(B,C))(x:A)(hj:Function.Bijective (FundamentalGroup.map j x)):
    Function.Injective (FundamentalGroup.map f (j x)) ↔
      Function.Injective (FundamentalGroup.map (f.comp j) x):=by
  constructor
  · intro hi
    have ht:=original_kernel_triangle j f x
    rw [←ht]
    exact hi.comp hj.1
  · intro hi u v huv
    obtain ⟨a,rfl⟩:=hj.2 u
    obtain ⟨b,rfl⟩:=hj.2 v
    have ht:=original_kernel_triangle j f x
    have hh:FundamentalGroup.map (f.comp j) x a=FundamentalGroup.map (f.comp j) x b:=by
      rw [←ht]
      exact huv
    exact congrArg (FundamentalGroup.map j x) (hi hh)

end RauzyN4.LiteralDeformationMaps
