import RauzyN4.CollaredExteriorComponent

/-! The WHOLE boundary collar is restricted to actual connected components.
Every ambient exterior component has exactly one of these actual frontiers. -/
noncomputable section
open Set Topology Classical
open DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold
namespace RauzyN4.WholeCollarBoundaryComponents
open CollaredExteriorComponent
set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000

variable {X S : Type*} [TopologicalSpace X] [TopologicalSpace S]
  [T2Space X] [LocallyPathConnectedSpace X] [SimplyConnectedSpace X]
  [CompactSpace S] [LocallyConnectedSpace S] {e:S→X} (c:TwoSidedCollar e)

def componentCollar (s:S) : TwoSidedCollar (fun x : connectedComponent s => e x.val) where
  toFun p := c.toFun (p.1.val,p.2)
  isOpenEmbedding_toFun := c.isOpenEmbedding_toFun.comp
    (isOpen_connectedComponent.isOpenEmbedding_subtypeVal.prodMap IsOpenEmbedding.id)
  zero_eq x := c.zero_eq x.val

theorem componentCollar_zero_range (s:S) :
    range (fun x : connectedComponent s => e x.val)=e '' connectedComponent s := by
  ext x
  constructor
  · rintro ⟨y,rfl⟩;exact ⟨y.val,y.property,rfl⟩
  · rintro ⟨y,hy,rfl⟩;exact ⟨⟨y,hy⟩,rfl⟩

theorem component_frontier_at_positive_point (K:Set X)
    (hreg:closure (interior K)=K) (hc:IsConnected (interior K))
    (hf:range e=frontier K) (hs:∀p:S×ℝ,c.toFun p∈K ↔ p.2≤0)
    (s:S) (t:ℝ) (ht:0<t) :
    frontier (connectedComponentIn Kᶜ (c.toFun (s,t)))=e '' connectedComponent s := by
  letI : CompactSpace (connectedComponent s) := isCompact_iff_compactSpace.mp isClosed_connectedComponent.isCompact
  letI : ConnectedSpace (connectedComponent s) := isConnected_iff_connectedSpace.mp isConnected_connectedComponent
  have hsub : range (fun x : connectedComponent s => e x.val)⊆frontier K := by
    rintro x ⟨y,rfl⟩
    exact hf.subset ⟨y.val,rfl⟩
  have hside : ∀p : (connectedComponent s)×ℝ,(componentCollar c s).toFun p∈K ↔ p.2≤0 :=
    fun p => hs (p.1.val,p.2)
  exact (actual_frontier_at_positive_collar_point (componentCollar c s) K hreg hc hsub hside
    ⟨s,mem_connectedComponent⟩ t ht).trans (componentCollar_zero_range (e:=e) s)

theorem positive_points_same_component (K:Set X)
    (hreg:closure (interior K)=K) (hc:IsConnected (interior K))
    (hf:range e=frontier K) (hs:∀p:S×ℝ,c.toFun p∈K ↔ p.2≤0)
    (s:S) (t:ℝ) (ht:0<t) :
    connectedComponentIn Kᶜ (c.toFun (s,t))=connectedComponentIn Kᶜ (c.toFun (s,1)) := by
  letI : CompactSpace (connectedComponent s) := isCompact_iff_compactSpace.mp isClosed_connectedComponent.isCompact
  letI : ConnectedSpace (connectedComponent s) := isConnected_iff_connectedSpace.mp isConnected_connectedComponent
  let d := componentCollar c s
  have hsub : range (fun x : connectedComponent s => e x.val)⊆frontier K := by
    rintro x ⟨y,rfl⟩;exact hf.subset ⟨y.val,rfl⟩
  have hside : ∀p:(connectedComponent s)×ℝ,d.toFun p∈K ↔ p.2≤0 := fun p => hs (p.1.val,p.2)
  have h1 := actual_exterior_component d K hreg hc hsub hside
    (d.toFun_mem_positiveSide_of_pos (⟨s,mem_connectedComponent⟩:connectedComponent s) ht)
  have h2 := actual_exterior_component d K hreg hc hsub hside
    (d.toFun_mem_positiveSide_of_pos (⟨s,mem_connectedComponent⟩:connectedComponent s) (by norm_num : (0:ℝ)<1))
  exact h1.trans h2.symm

/-- A collar representative is FOUND for every original exterior component.
Its frontier is a whole boundary component, not an arbitrary subset. -/
theorem every_exterior_component (K:Set X)
    (hreg:closure (interior K)=K) (hc:IsConnected (interior K))
    (hf:range e=frontier K) (hs:∀p:S×ℝ,c.toFun p∈K ↔ p.2≤0)
    {x:X} (hx:x∈Kᶜ) :
    ∃s:S,connectedComponentIn Kᶜ x=connectedComponentIn Kᶜ (c.toFun (s,1)) ∧
      frontier (connectedComponentIn Kᶜ x)=e '' connectedComponent s := by
  have hproper : Kᶜ≠univ := by
    intro he
    obtain ⟨b,hb⟩ := hc.nonempty
    exact (he.symm.subset (mem_univ b)) (interior_subset hb)
  obtain ⟨z,hzfront,hzcl⟩ := frontier_inter_closure_connectedComponentIn_nonempty hproper hx
  rw [frontier_compl,←hf] at hzfront
  obtain ⟨s,hes⟩ := hzfront
  have hzrange : z∈c.range := ⟨(s,0),(c.zero_eq s).trans hes⟩
  obtain ⟨y,hyrange,hyw⟩ := mem_closure_iff.mp hzcl c.range c.isOpen_range hzrange
  obtain ⟨⟨r,t⟩,rfl⟩ := hyrange
  have ht : 0<t := lt_of_not_ge (fun h => connectedComponentIn_subset _ _ hyw ((hs (r,t)).mpr h))
  have he : connectedComponentIn Kᶜ x=connectedComponentIn Kᶜ (c.toFun (r,1)) :=
    (connectedComponentIn_eq hyw).trans (positive_points_same_component c K hreg hc hf hs r t ht)
  refine ⟨r,he,?_⟩
  rw [he]
  exact component_frontier_at_positive_point c K hreg hc hf hs r 1 (by norm_num)

def representative (i:ConnectedComponents S) : S := Classical.choose (ConnectedComponents.surjective_coe i)
theorem representative_class (i:ConnectedComponents S) : ConnectedComponents.mk (representative i)=i :=
  Classical.choose_spec (ConnectedComponents.surjective_coe i)
def boundaryPiece (i:ConnectedComponents S) : Set X := e '' connectedComponent (representative i)

theorem boundaryPiece_injective (c:TwoSidedCollar e) : Function.Injective (boundaryPiece (e:=e)) := by
  intro i j hij
  have he : connectedComponent (representative i)=connectedComponent (representative j) :=
    Set.image_injective.mpr c.injective_e hij
  have h := ConnectedComponents.coe_eq_coe.mpr he
  simpa only [representative_class] using h

theorem every_exterior_frontier_unique (K:Set X)
    (hreg:closure (interior K)=K) (hc:IsConnected (interior K))
    (hf:range e=frontier K) (hs:∀p:S×ℝ,c.toFun p∈K ↔ p.2≤0)
    {x:X} (hx:x∈Kᶜ) :
    ∃!i:ConnectedComponents S,frontier (connectedComponentIn Kᶜ x)=boundaryPiece (e:=e) i := by
  obtain ⟨s,_,hfront⟩ := every_exterior_component c K hreg hc hf hs hx
  let i := ConnectedComponents.mk s
  have hr : connectedComponent (representative i)=connectedComponent s :=
    ConnectedComponents.coe_eq_coe.mp (representative_class i)
  have hi : frontier (connectedComponentIn Kᶜ x)=boundaryPiece (e:=e) i := by
    rw [boundaryPiece,hr,hfront]
  refine ⟨i,hi,?_⟩
  intro j hj
  exact boundaryPiece_injective c (hj.symm.trans hi)

end RauzyN4.WholeCollarBoundaryComponents
