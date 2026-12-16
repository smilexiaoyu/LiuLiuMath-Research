import RauzyN4.WholeCollarBoundaryComponents

/-! Canonical whole exterior regions indexed by actual boundary components.
The region attached to a boundary component is unique, not merely its frontier. -/
noncomputable section
open Set Topology Classical
open DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold
namespace RauzyN4.BoundaryExteriorRegion
open CollaredExteriorComponent WholeCollarBoundaryComponents
set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

variable {X S : Type*} [TopologicalSpace X] [TopologicalSpace S]
  [T2Space X] [LocallyPathConnectedSpace X] [SimplyConnectedSpace X]
  [CompactSpace S] [LocallyConnectedSpace S] {e:S→X} (c:TwoSidedCollar e)

theorem positive_component_eq (K:Set X)
    (hreg:closure (interior K)=K) (hc:IsConnected (interior K))
    (hf:range e=frontier K) (hs:∀p:S×ℝ,c.toFun p∈K ↔ p.2≤0)
    (s t:S) (ht:t∈connectedComponent s) :
    connectedComponentIn Kᶜ (c.toFun (s,1))=connectedComponentIn Kᶜ (c.toFun (t,1)) := by
  letI : CompactSpace (connectedComponent s) := isCompact_iff_compactSpace.mp isClosed_connectedComponent.isCompact
  letI : ConnectedSpace (connectedComponent s) := isConnected_iff_connectedSpace.mp isConnected_connectedComponent
  let d := componentCollar c s
  have hsub : range (fun x : connectedComponent s => e x.val)⊆frontier K := by
    rintro x ⟨y,rfl⟩;exact hf.subset ⟨y.val,rfl⟩
  have hside : ∀p:(connectedComponent s)×ℝ,d.toFun p∈K ↔ p.2≤0 := fun p => hs (p.1.val,p.2)
  exact (actual_exterior_component d K hreg hc hsub hside
    (d.toFun_mem_positiveSide_of_pos (⟨s,mem_connectedComponent⟩:connectedComponent s) (by norm_num : (0:ℝ)<1))).trans
    (actual_exterior_component d K hreg hc hsub hside
      (d.toFun_mem_positiveSide_of_pos (⟨t,ht⟩:connectedComponent s) (by norm_num : (0:ℝ)<1))).symm

def region (K:Set X) (i:ConnectedComponents S) : Set X :=
  connectedComponentIn Kᶜ (c.toFun (representative i,1))

theorem region_frontier (K:Set X)
    (hreg:closure (interior K)=K) (hc:IsConnected (interior K))
    (hf:range e=frontier K) (hs:∀p:S×ℝ,c.toFun p∈K ↔ p.2≤0) (i:ConnectedComponents S) :
    frontier (region c K i)=boundaryPiece (e:=e) i :=
  component_frontier_at_positive_point c K hreg hc hf hs (representative i) 1 (by norm_num)

theorem region_injective (K:Set X)
    (hreg:closure (interior K)=K) (hc:IsConnected (interior K))
    (hf:range e=frontier K) (hs:∀p:S×ℝ,c.toFun p∈K ↔ p.2≤0) :
    Function.Injective (region c K) := by
  intro i j hij
  apply boundaryPiece_injective c
  rw [←region_frontier c K hreg hc hf hs i,←region_frontier c K hreg hc hf hs j,hij]

theorem every_component_unique_region (K:Set X)
    (hreg:closure (interior K)=K) (hc:IsConnected (interior K))
    (hf:range e=frontier K) (hs:∀p:S×ℝ,c.toFun p∈K ↔ p.2≤0)
    {x:X} (hx:x∈Kᶜ) :
    ∃!i:ConnectedComponents S,connectedComponentIn Kᶜ x=region c K i := by
  obtain ⟨s,hcs,_⟩ := every_exterior_component c K hreg hc hf hs hx
  let i:=ConnectedComponents.mk s
  have hsr : representative i∈connectedComponent s :=
    ConnectedComponents.coe_eq_coe'.mp (representative_class i)
  have hi : connectedComponentIn Kᶜ x=region c K i :=
    hcs.trans (positive_component_eq c K hreg hc hf hs s (representative i) hsr)
  exact ⟨i,hi,fun j hj => region_injective c K hreg hc hf hs (hj.symm.trans hi)⟩

/-- For these actual regions equality of frontiers forces equality of the
whole exterior components; opposite sides cannot both lie outside the core. -/
theorem component_eq_of_frontier_eq (K:Set X)
    (hreg:closure (interior K)=K) (hc:IsConnected (interior K))
    (hf:range e=frontier K) (hs:∀p:S×ℝ,c.toFun p∈K ↔ p.2≤0)
    {x y:X} (hx:x∈Kᶜ) (hy:y∈Kᶜ)
    (he:frontier (connectedComponentIn Kᶜ x)=frontier (connectedComponentIn Kᶜ y)) :
    connectedComponentIn Kᶜ x=connectedComponentIn Kᶜ y := by
  obtain ⟨i,hi,_⟩ := every_component_unique_region c K hreg hc hf hs hx
  obtain ⟨j,hj,_⟩ := every_component_unique_region c K hreg hc hf hs hy
  rw [hi,hj,region_frontier c K hreg hc hf hs i,region_frontier c K hreg hc hf hs j] at he
  have hij := boundaryPiece_injective c he
  exact hi.trans ((congrArg (region c K) hij).trans hj.symm)

end RauzyN4.BoundaryExteriorRegion
