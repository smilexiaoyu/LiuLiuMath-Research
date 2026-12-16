import DifferentialGeometry.Topology.FundamentalGroup.Retraction
import Mathlib.Topology.Homeomorph.Lemmas

/-! Forward transport through an actual embedding, on the literal source
and target subset images and at every original basepoint. -/
noncomputable section
open Set Topology
open scoped ContinuousMap
namespace RauzyN4.EmbeddedInclusionFaithful
set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

variable {X Y:Type*} [TopologicalSpace X] [TopologicalSpace Y]

theorem image_inclusion_injective (f:X→Y) (hf:IsEmbedding f) {A B:Set X} (hAB:A⊆B)
    (hi:∀x:A,Function.Injective (FundamentalGroup.map (ContinuousMap.inclusion hAB) x)) :
    ∀y:↥(f '' A),Function.Injective
      (FundamentalGroup.map (ContinuousMap.inclusion (image_mono hAB)) y) := by
  let eA:=hf.homeomorphImage A
  let eB:=hf.homeomorphImage B
  let a:C(A,↥(f '' A)):=⟨eA,eA.continuous⟩
  let b:C(B,↥(f '' B)):=⟨eB,eB.continuous⟩
  let j:C(A,B):=ContinuousMap.inclusion hAB
  let k:C(↥(f '' A),↥(f '' B)):=ContinuousMap.inclusion (image_mono hAB)
  intro y
  obtain ⟨x,rfl⟩:=eA.surjective y
  have ha:=DifferentialGeometry.Topology.bijective_fundamentalGroup_map_of_homotopyEquiv_leftInverse
    eA.symm.toHomotopyEquiv a eA.symm_apply_apply x
  have hb:=DifferentialGeometry.Topology.injective_fundamentalGroup_map_of_leftInverse
    b (⟨eB.symm,eB.symm.continuous⟩:C(↥(f '' B),B)) eB.symm_apply_apply (j x)
  have hn (g:FundamentalGroup A x):
      FundamentalGroup.map k (a x) (FundamentalGroup.map a x g)=
        FundamentalGroup.map b (j x) (FundamentalGroup.map j x g):=by
    induction g using Path.Homotopic.Quotient.ind with
    | mk q=>rfl
  intro g h he
  obtain ⟨g0,rfl⟩:=ha.2 g
  obtain ⟨h0,rfl⟩:=ha.2 h
  change FundamentalGroup.map k (a x) (FundamentalGroup.map a x g0)=
    FundamentalGroup.map k (a x) (FundamentalGroup.map a x h0) at he
  rw [hn,hn] at he
  exact congrArg (FundamentalGroup.map a x) (hi x (hb he))

end RauzyN4.EmbeddedInclusionFaithful
