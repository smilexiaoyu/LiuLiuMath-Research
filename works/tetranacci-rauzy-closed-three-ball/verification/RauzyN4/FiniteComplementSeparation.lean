import Mathlib.Topology.Separation.Regular
import Mathlib.Topology.Connected.LocallyPathConnected

/-! A finite disjoint family of actual compact complement components is
separated in the ORIGINAL ambient space. No end labels or compactification
are assumed. -/
noncomputable section
open Set Topology Classical
namespace RauzyN4.FiniteComplementSeparation
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1500000

variable {X I : Type*} [TopologicalSpace X] [NormalSpace X] [Finite I]

theorem finite_disjoint_open_neighborhoods
    (A : I→Set X) (hA : ∀i,IsClosed (A i)) (hd : Pairwise fun i j => Disjoint (A i) (A j)) :
    ∃ V : I→Set X, (∀i,IsOpen (V i) ∧ A i⊆V i) ∧
      Pairwise fun i j => Disjoint (V i) (V j) := by
  let rest (i : I) : Set X := ⋃ j : {j:I // j≠i},A j.val
  have hr (i:I) : IsClosed (rest i) := isClosed_iUnion_of_finite (fun j => hA j.val)
  have hdrest (i:I) : Disjoint (A i) (rest i) := by
    apply disjoint_left.mpr
    intro x hxi hxr
    obtain ⟨j,hj⟩ := Set.mem_iUnion.mp hxr
    exact disjoint_left.mp (hd j.property.symm) hxi hj
  choose U W hoU hoW hAU hrW hUW using fun i => normal_separation (hA i) (hr i) (hdrest i)
  let V (i:I) := U i∩⋂ j : {j:I // j≠i},W j.val
  refine ⟨V,?_,?_⟩
  · intro i
    refine ⟨(hoU i).inter (isOpen_iInter_of_finite (fun j => hoW j.val)),?_⟩
    intro x hx
    refine ⟨hAU i hx,?_⟩
    apply Set.mem_iInter.mpr
    intro j
    exact hrW j.val (Set.mem_iUnion.mpr ⟨⟨i,j.property.symm⟩,hx⟩)
  · intro i j hij
    apply disjoint_left.mpr
    intro x hxi hxj
    exact disjoint_left.mp (hUW i) hxi.1 (Set.mem_iInter.mp hxj.2 ⟨i,hij⟩)

end RauzyN4.FiniteComplementSeparation
