import DifferentialGeometry.Topology.VanKampen.TwoSidedCollarSeparation
import DifferentialGeometry.Topology.Connected.RegularClosedComponents

/-! A single actual outward boundary collar determines an entire ambient
exterior component when the original compact core has connected interior.
This is a finite-core collar, never a product collar of an end at infinity. -/
noncomputable section
open Set Topology Classical
open DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold
namespace RauzyN4.CollaredExteriorComponent
set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

variable {X S : Type*} [TopologicalSpace X] [TopologicalSpace S]
  [T2Space X] [LocallyPathConnectedSpace X] [SimplyConnectedSpace X]
  [CompactSpace S] [ConnectedSpace S] {e : S→X} (c : TwoSidedCollar e)

theorem negative_slice_inside_interior (K : Set X)
    (hs : ∀p : S×ℝ,c.toFun p∈K ↔ p.2≤0) (s:S) {t:ℝ} (ht:t<0) :
    c.toFun (s,t)∈interior K := by
  have hi : c.toFun '' ((univ:Set S)×ˢ Iio (0:ℝ))⊆K := by
    rintro x ⟨p,hp,rfl⟩
    exact (hs p).mpr hp.2.le
  have hopen : IsOpen (c.toFun '' ((univ:Set S)×ˢ Iio (0:ℝ))) :=
    c.isOpenEmbedding_toFun.isOpenMap _ (isOpen_univ.prod isOpen_Iio)
  exact interior_maximal hi hopen ⟨(s,t),⟨mem_univ _,ht⟩,rfl⟩

theorem core_inside_negative_closure (K : Set X)
    (hreg : closure (interior K)=K) (hc : IsConnected (interior K))
    (hfront : range e⊆frontier K)
    (hs : ∀p : S×ℝ,c.toFun p∈K ↔ p.2≤0) : K⊆closure c.negativeSide := by
  have hinside : interior K⊆c.complement := by
    intro x hx he
    exact (hfront he).2 hx
  have hneg : interior K⊆c.negativeSide := by
    apply hc.isPreconnected.subset_left_of_subset_union c.isOpen_negativeSide
      c.isOpen_positiveSide c.disjoint_negativeSide_positiveSide
      (hinside.trans c.complement_eq_negativeSide_union_positiveSide.subset)
    let s : S := Classical.choice (inferInstance : Nonempty S)
    exact ⟨c.toFun (s,-1),negative_slice_inside_interior c K hs s (by norm_num),
      c.toFun_mem_negativeSide_of_neg s (by norm_num)⟩
  exact hreg.symm.subset.trans (closure_mono hneg)

theorem positive_side_outside_core (K : Set X)
    (hreg : closure (interior K)=K) (hc : IsConnected (interior K))
    (hfront : range e⊆frontier K)
    (hs : ∀p : S×ℝ,c.toFun p∈K ↔ p.2≤0) : c.positiveSide⊆Kᶜ := by
  intro x hx hk
  have hn := core_inside_negative_closure c K hreg hc hfront hs hk
  rw [c.closure_negativeSide] at hn
  rcases hn with hn|he
  · exact disjoint_left.mp c.disjoint_negativeSide_positiveSide hn hx
  · exact c.positiveSide_subset_complement hx he

/-- The entire actual positive side, not merely a collar band, is the
original complement component at EVERY one of its points. -/
theorem actual_exterior_component (K : Set X)
    (hreg : closure (interior K)=K) (hc : IsConnected (interior K))
    (hfront : range e⊆frontier K)
    (hs : ∀p : S×ℝ,c.toFun p∈K ↔ p.2≤0) {x:X} (hx:x∈c.positiveSide) :
    connectedComponentIn Kᶜ x=c.positiveSide := by
  have hK : IsClosed K := hreg ▸ isClosed_closure
  have hpos := positive_side_outside_core c K hreg hc hfront hs
  have hcomp : Kᶜ⊆c.complement := by
    intro y hy he
    exact hy (hK.frontier_subset (hfront he))
  apply Subset.antisymm
  · apply isPreconnected_connectedComponentIn.subset_right_of_subset_union
      c.isOpen_negativeSide c.isOpen_positiveSide c.disjoint_negativeSide_positiveSide
      ((connectedComponentIn_subset _ _).trans (hcomp.trans c.complement_eq_negativeSide_union_positiveSide.subset))
    exact ⟨x,mem_connectedComponentIn (hpos hx),hx⟩
  · have hconn : IsConnected c.positiveSide :=
      isConnected_connectedComponent.image _ continuous_subtype_val.continuousOn
    exact hconn.isPreconnected.subset_connectedComponentIn hx hpos

theorem actual_exterior_frontier (K : Set X)
    (hreg : closure (interior K)=K) (hc : IsConnected (interior K))
    (hfront : range e⊆frontier K)
    (hs : ∀p : S×ℝ,c.toFun p∈K ↔ p.2≤0) {x:X} (hx:x∈c.positiveSide) :
    frontier (connectedComponentIn Kᶜ x)=range e := by
  rw [actual_exterior_component c K hreg hc hfront hs hx]
  exact c.frontier_positiveSide

/-- The exact same zero-section is retained by the frontier formula. -/
theorem actual_frontier_at_positive_collar_point (K : Set X)
    (hreg : closure (interior K)=K) (hc : IsConnected (interior K))
    (hfront : range e⊆frontier K)
    (hs : ∀p : S×ℝ,c.toFun p∈K ↔ p.2≤0) (s:S) (t:ℝ) (ht:0<t) :
    frontier (connectedComponentIn Kᶜ (c.toFun (s,t)))=range e :=
  actual_exterior_frontier c K hreg hc hfront hs (c.toFun_mem_positiveSide_of_pos s ht)

end RauzyN4.CollaredExteriorComponent
