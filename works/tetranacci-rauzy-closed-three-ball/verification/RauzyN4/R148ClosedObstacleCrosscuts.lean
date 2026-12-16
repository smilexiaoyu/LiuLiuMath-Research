import RauzyN4.R148FiniteClosedObstacleRouting
import RauzyN4.R148BoundarySideCrosscuts

/-! Crosscuts which avoid entire closed regions, as well as finite vertices.
This is a routing interface for compatible geometric subdivision. It does
not identify any original region with a disk or assert a shrinking mesh. -/
noncomputable section
open Set Topology
open DifferentialGeometry.Topology
namespace RauzyN4.R148ClosedObstacleCrosscuts
open R148FiniteClosedObstacleRouting R148BoundarySideCrosscuts
open R148ComponentAccessArcs R148BoundaryOpenPunctureH0
set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000

/-- The access arcs and the connecting path all avoid the WHOLE obstacle. -/
theorem closed_obstacle_crosscut
    (C H : Set BoundarySpace) (hC : IsClosed C) (hH : IsClosed H)
    (p : BoundarySpace) (hp : p ∉ C)
    (hfront : frontier (connectedComponentIn Cᶜ p) = C)
    (hHV : H ⊆ connectedComponentIn Cᶜ p)
    (hroute : ∀ a b, a ∈ connectedComponentIn Cᶜ p \ H →
      b ∈ connectedComponentIn Cᶜ p \ H →
      JoinedIn (connectedComponentIn Cᶜ p \ H) a b)
    (G : Finset BoundarySpace) (N M : Set BoundarySpace)
    (hN : IsOpen N) (hM : IsOpen M) (hNM : Disjoint N M)
    (hCN : ((C ∩ N) \ (G : Set BoundarySpace)).Nonempty)
    (hCM : ((C ∩ M) \ (G : Set BoundarySpace)).Nonempty) :
    ∃ (a b : BoundarySpace) (η : Path a b),
      a ∈ (C ∩ N) \ (G : Set BoundarySpace) ∧
      b ∈ (C ∩ M) \ (G : Set BoundarySpace) ∧ a ≠ b ∧
      IsClosedEmbedding η ∧
      range η ⊆ closure (connectedComponentIn Cᶜ p) \ (H ∪ (G : Set BoundarySpace)) ∧
      (∀ t : unitInterval, t ≠ 0 → t ≠ 1 →
        η t ∈ connectedComponentIn Cᶜ p \ (H ∪ (G : Set BoundarySpace))) ∧
      range η ∩ C = {a,b} := by
  letI := boundarySpace_locallyPathConnectedSpace
  let V := connectedComponentIn Cᶜ p
  let P := H ∪ (G : Set BoundarySpace)
  have hP : IsClosed P := hH.union G.finite_toSet.isClosed
  have hV : IsOpen V := hC.isOpen_compl.connectedComponentIn
  have hCV : C ⊆ closure V := hfront.symm ▸ frontier_subset_closure
  have hCH (x : BoundarySpace) (hx : x ∈ C) : x ∉ H :=
    fun h => connectedComponentIn_subset _ _ (hHV h) hx
  obtain ⟨x,⟨hxC,hxN⟩,hxG⟩ := hCN
  obtain ⟨z,⟨hzC,hzM⟩,hzG⟩ := hCM
  have hxP : x ∉ P := fun h => h.elim (hCH x hxC) hxG
  have hzP : z ∉ P := fun h => h.elim (hCH z hzC) hzG
  obtain ⟨a,⟨haC,haN⟩,y,hyV,α,hα,hαN,hαV,_⟩ :=
    exists_access_in_patch C hC p (N \ P) (hN.sdiff hP) x hxC (hCV hxC) ⟨hxN,hxP⟩
  obtain ⟨b,⟨hbC,hbM⟩,w,hwV,β,hβ,hβM,hβV,_⟩ :=
    exists_access_in_patch C hC p (M \ P) (hM.sdiff hP) z hzC (hCV hzC) ⟨hzM,hzP⟩
  have hyP : y ∉ P := (hαN ⟨1,α.target⟩).2
  have hwP : w ∉ P := (hβM ⟨1,β.target⟩).2
  have hyH : y ∈ V \ H := ⟨hyV, fun h => hyP (Or.inl h)⟩
  have hwH : w ∈ V \ H := ⟨hwV, fun h => hwP (Or.inl h)⟩
  have hAc : IsPathConnected (V \ H) := ⟨y,hyH, fun _ h => hroute y _ hyH h⟩
  obtain ⟨μ,hμ⟩ := openDomain_avoiding_finite_paths (V \ H) (hV.sdiff hH)
    hAc.isConnected G y w ⟨hyH,fun h => hyP (Or.inr h)⟩
      ⟨hwH,fun h => hwP (Or.inr h)⟩
  have hab : a ≠ b := fun he => disjoint_left.mp hNM (he ▸ haN.1) hbM.1
  let A := V \ P
  let γ : Path a b := α.trans (μ.trans β.symm)
  have hγ : range γ ⊆ A ∪ {a,b} := by
    rw [Path.trans_range,Path.trans_range,Path.symm_range]
    rintro v (hv | hv | hv)
    · obtain ⟨t,rfl⟩ := hv
      by_cases ht : t = 0
      · exact Or.inr (Or.inl (ht ▸ α.source))
      · exact Or.inl ⟨hαV t ht,(hαN (mem_range_self t)).2⟩
    · obtain ⟨t,rfl⟩ := hv
      exact Or.inl ⟨(hμ t).1.1, fun h => h.elim (hμ t).1.2 (hμ t).2⟩
    · obtain ⟨t,rfl⟩ := hv
      by_cases ht : t = 0
      · exact Or.inr (Or.inr (ht ▸ β.source))
      · exact Or.inl ⟨hβV t ht,(hβM (mem_range_self t)).2⟩
  obtain ⟨η,hη,hsub,hint⟩ := extract_crosscut A γ hab hγ
  have hwhole : range η ⊆ closure V \ P := by
    intro v hv
    rcases hγ (hsub hv) with hv | ha | hb
    · exact ⟨subset_closure hv.1,hv.2⟩
    · exact ha ▸ ⟨hCV haC,haN.2⟩
    · exact hb ▸ ⟨hCV hbC,hbM.2⟩
  refine ⟨a,b,η,⟨⟨haC,haN.1⟩,fun h => haN.2 (Or.inr h)⟩,
    ⟨⟨hbC,hbM.1⟩,fun h => hbM.2 (Or.inr h)⟩,hab,hη,hwhole,hint,?_⟩
  ext v
  constructor
  · rintro ⟨⟨t,rfl⟩,hv⟩
    by_cases ht0 : t = 0
    · exact Or.inl (ht0 ▸ η.source)
    by_cases ht1 : t = 1
    · exact Or.inr (ht1 ▸ η.target)
    exact False.elim (connectedComponentIn_subset _ _ (hint t ht0 ht1).1 hv)
  · rintro (rfl | rfl)
    · exact ⟨⟨0,η.source⟩,haC⟩
    · exact ⟨⟨1,η.target⟩,hbC⟩

/-- The only obstacle hypotheses are checkable whole closed sets and their
actual connected complements. No unknown routing or crosscut is an input. -/
theorem original_finite_cell_crosscut {ι : Type*}
    (C : Set BoundarySpace) (hC : IsClosed C) (p : BoundarySpace) (hp : p ∉ C)
    (hfront : frontier (connectedComponentIn Cᶜ p) = C)
    (K : ι → Set BoundarySpace) (s : Finset ι)
    (hK : ∀ i ∈ s, IsClosed (K i))
    (hKV : ∀ i ∈ s, K i ⊆ connectedComponentIn Cᶜ p)
    (hdis : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → Disjoint (K i) (K j))
    (hcomp : ∀ i ∈ s, IsPathConnected (K i)ᶜ)
    (G : Finset BoundarySpace) (N M : Set BoundarySpace)
    (hN : IsOpen N) (hM : IsOpen M) (hNM : Disjoint N M)
    (hCN : ((C ∩ N) \ (G : Set BoundarySpace)).Nonempty)
    (hCM : ((C ∩ M) \ (G : Set BoundarySpace)).Nonempty) :
    ∃ (a b : BoundarySpace) (η : Path a b),
      a ∈ (C ∩ N) \ (G : Set BoundarySpace) ∧
      b ∈ (C ∩ M) \ (G : Set BoundarySpace) ∧ a ≠ b ∧
      IsClosedEmbedding η ∧
      range η ⊆ closure (connectedComponentIn Cᶜ p) \ (obstacles K s ∪ (G : Set BoundarySpace)) ∧
      (∀ t : unitInterval, t ≠ 0 → t ≠ 1 →
        η t ∈ connectedComponentIn Cᶜ p \ (obstacles K s ∪ (G : Set BoundarySpace))) ∧
      range η ∩ C = {a,b} := by
  letI := boundarySpace_locallyPathConnectedSpace
  have hV := hC.isOpen_compl.connectedComponentIn (x := p)
  have hVc : IsPathConnected (connectedComponentIn Cᶜ p) :=
    hV.isConnected_iff_isPathConnected.mp (isConnected_connectedComponentIn_iff.mpr hp)
  exact closed_obstacle_crosscut C (obstacles K s) hC (obstacles_closed K s hK) p hp hfront
    (by intro x hx; obtain ⟨i,hi,hxi⟩ := mem_iUnion₂.mp hx; exact hKV i hi hxi)
    (original_avoiding_finite_closed_cells _ hV hVc K s hK hKV hdis hcomp)
    G N M hN hM hNM hCN hCM

end RauzyN4.R148ClosedObstacleCrosscuts
