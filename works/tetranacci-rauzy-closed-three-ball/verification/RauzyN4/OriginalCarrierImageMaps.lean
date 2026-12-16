import RauzyN4.OriginalRetractiveLayer

/-! Transfer actual inclusion surjectivity through an embedding, with
source and target image basepoints unchanged. -/
noncomputable section
open Set Topology Classical
open scoped ContinuousMap
open DifferentialGeometry.Topology
namespace RauzyN4.OriginalCarrierImageMaps
set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
variable {X Y:Type}[TopologicalSpace X][TopologicalSpace Y]

theorem image_inclusion_surjective (f:X→Y)(hf:Topology.IsEmbedding f){S T:Set X}(hST:S⊆T)
    (h:∀x:S,Function.Surjective (FundamentalGroup.map (ContinuousMap.inclusion hST) x)):
    ∀y:f '' S,Function.Surjective (FundamentalGroup.map (ContinuousMap.inclusion (image_mono hST)) y):=by
  rintro ⟨y,⟨x,hx,rfl⟩⟩ g
  let x0:S:=⟨x,hx⟩
  let t0:T:=Set.inclusion hST x0
  let e:T≃ₜf '' T:=hf.homeomorphImage T
  let ft:C(T,f '' T):=⟨e,e.continuous⟩
  let fs:C(S,f '' S):=⟨fun z=>⟨f z.val,⟨z.val,z.property,rfl⟩⟩,
    (hf.continuous.comp continuous_subtype_val).subtype_mk _⟩
  have ht:Function.Surjective (FundamentalGroup.map ft t0):=
    (bijective_fundamentalGroup_map_of_homotopyEquiv_leftInverse e.symm.toHomotopyEquiv
      ft (fun z=>e.symm_apply_apply z) t0).2
  obtain ⟨v,hv⟩:=ht g
  obtain ⟨u,hu⟩:=h x0 v
  refine ⟨FundamentalGroup.map fs x0 u,?_⟩
  have he:FundamentalGroup.map (ContinuousMap.inclusion (image_mono hST)) (fs x0)
      (FundamentalGroup.map fs x0 u)=
      FundamentalGroup.map ft t0 (FundamentalGroup.map (ContinuousMap.inclusion hST) x0 u):=by
    induction u using Path.Homotopic.Quotient.ind with
    | mk q=>rfl
  exact he.trans ((congrArg (FundamentalGroup.map ft t0) hu).trans hv)

theorem transport_surjectivity {A B A' B':Set X}(hA:A=A')(hB:B=B')(hAB:A⊆B)(hAB':A'⊆B')
    (h:∀x:A,Function.Surjective (FundamentalGroup.map (ContinuousMap.inclusion hAB) x)):
    ∀x:A',Function.Surjective (FundamentalGroup.map (ContinuousMap.inclusion hAB') x):=by
  subst A'
  subst B'
  exact h

end RauzyN4.OriginalCarrierImageMaps
