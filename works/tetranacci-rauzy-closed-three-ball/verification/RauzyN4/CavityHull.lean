import DifferentialGeometry.Topology.Connected.RegularClosedComponents
import Mathlib.Topology.Connected.LocallyPathConnected
import Mathlib.Tactic

/-! Fill unselected complementary components of a closed set. The result
keeps every retained ambient component literally unchanged. No compactification
or three-manifold recognition is used in this topological construction. -/
noncomputable section
open Set Topology
open DifferentialGeometry.Topology
namespace RauzyN4.CavityHull
set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
variable {X I:Type*} [TopologicalSpace X] [LocallyConnectedSpace X]
variable (K:Set X) (a:I→X)
def region (i:I) : Set X:=connectedComponentIn Kᶜ (a i)
def hull : Set X:=(⋃i,region K a i)ᶜ

theorem subset_hull : K⊆hull K a := by
  intro x hx hn
  obtain ⟨i,hi⟩:=mem_iUnion.mp hn
  exact connectedComponentIn_subset _ _ hi hx

theorem region_open (hK:IsClosed K) (i:I) : IsOpen (region K a i) :=
  hK.isOpen_compl.connectedComponentIn

theorem hull_closed (hK:IsClosed K) : IsClosed (hull K a) :=
  (isOpen_iUnion (region_open K a hK)).isClosed_compl

theorem unselected_component_subset {x:X} (hx:x∈hull K a) :
    connectedComponentIn Kᶜ x⊆hull K a := by
  intro y hy hn
  obtain ⟨i,hi⟩:=mem_iUnion.mp hn
  have e1:=connectedComponentIn_eq hy
  have e2:=connectedComponentIn_eq hi
  have he:connectedComponentIn Kᶜ x=region K a i:=e1.trans e2.symm
  apply hx
  apply mem_iUnion.mpr
  refine ⟨i,?_⟩
  rw [←he]
  have hxout:x∈Kᶜ:=by
    by_contra hn
    have he:connectedComponentIn Kᶜ x=∅:=connectedComponentIn_eq_empty hn
    rw [he] at hy
    exact hy
  exact mem_connectedComponentIn hxout

theorem added_points_interior (hK:IsClosed K) {x:X}
    (hx:x∈hull K a) (hn:x∉K) : x∈interior (hull K a) := by
  apply mem_interior_iff_mem_nhds.mpr
  exact Filter.mem_of_superset
    (hK.isOpen_compl.connectedComponentIn.mem_nhds (mem_connectedComponentIn hn))
    (unselected_component_subset K a hx)

theorem hull_regular (hK:IsClosed K) (hreg:closure (interior K)=K) :
    closure (interior (hull K a))=hull K a := by
  apply Subset.antisymm
  · exact closure_minimal interior_subset (hull_closed K a hK)
  · intro x hx
    by_cases hk:x∈K
    · rw [←hreg] at hk
      exact closure_mono (interior_mono (subset_hull K a)) hk
    · exact subset_closure (added_points_interior K a hK hx hk)

theorem retained_component_unchanged (ha:∀i,a i∉K) (i:I) :
    connectedComponentIn (hull K a)ᶜ (a i)=region K a i := by
  apply Subset.antisymm
  · exact connectedComponentIn_mono _ (compl_subset_compl.mpr (subset_hull K a))
  · apply isPreconnected_connectedComponentIn.subset_connectedComponentIn
      (mem_connectedComponentIn (ha i))
    simpa only [hull,compl_compl,region] using subset_iUnion (region K a) i

theorem hull_idempotent (ha:∀i,a i∉K) : hull (hull K a) a=hull K a := by
  unfold hull
  congr 1
  apply iUnion_congr
  intro i
  exact retained_component_unchanged K a ha i

theorem frontier_hull [Finite I] (hK:IsClosed K) :
    frontier (hull K a)=⋃i,frontier (region K a i) := by
  apply Subset.antisymm
  · intro x hx
    have hf:frontier (hull K a)=frontier (⋃i,region K a i):=frontier_compl _
    rw [hf] at hx
    have hcl:=hx.1
    rw [closure_iUnion_of_finite] at hcl
    obtain ⟨i,hi⟩:=mem_iUnion.mp hcl
    refine mem_iUnion.mpr ⟨i,hi,?_⟩
    intro hn
    exact hx.2 (interior_mono (subset_iUnion (region K a) i) hn)
  · intro x hx
    obtain ⟨i,hi⟩:=mem_iUnion.mp hx
    have hk:x∈K:=hK.frontier_subset
      ((frontier_compl K).subset (frontier_connectedComponentIn_subset Kᶜ (a i) hi))
    rw [frontier_eq_closure_inter_closure]
    refine ⟨subset_closure (subset_hull K a hk),?_⟩
    apply closure_mono (show region K a i⊆(hull K a)ᶜ from ?_) hi.1
    simpa only [hull,compl_compl,region] using subset_iUnion (region K a) i

theorem hull_connected [PreconnectedSpace X] (hK:IsClosed K) (hc:IsConnected K) :
    IsConnected (hull K a) := by
  obtain ⟨b,hb⟩:=hc.nonempty
  refine ⟨⟨b,subset_hull K a hb⟩,isPreconnected_of_forall b ?_⟩
  intro x hx
  by_cases hk:x∈K
  · exact ⟨K,subset_hull K a,hb,hk,hc.isPreconnected⟩
  · let D:=connectedComponentIn Kᶜ x
    have hxD:x∈D:=mem_connectedComponentIn hk
    have hDne:D.Nonempty:=⟨x,hxD⟩
    have hDnot:D≠univ:=by
      intro he
      have hbD:b∈D:=he.symm ▸ mem_univ b
      exact connectedComponentIn_subset _ _ hbD hb
    obtain ⟨z,hz⟩:=nonempty_frontier_iff.mpr ⟨hDne,hDnot⟩
    have hzK:z∈K:=hK.frontier_subset
      ((frontier_compl K).subset (frontier_connectedComponentIn_subset Kᶜ x hz))
    have hclD:closure D⊆hull K a:=
      closure_minimal (unselected_component_subset K a hx) (hull_closed K a hK)
    exact ⟨K∪closure D,union_subset (subset_hull K a) hclD,Or.inl hb,
      Or.inr (subset_closure hxD),
      hc.isPreconnected.union' ⟨z,hzK,hz.1⟩ isPreconnected_connectedComponentIn.closure⟩

end RauzyN4.CavityHull
