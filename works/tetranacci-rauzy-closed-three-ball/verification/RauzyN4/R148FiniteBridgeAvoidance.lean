import RauzyN4.R148SlitAnnulusBridges
import RauzyN4.R148MarkedCircleArcs
import Mathlib.Order.Interval.Set.Infinite

/-! Bridges avoid any finite original marked set, including marks ON either
circle. The old theorem only marked a point strictly between the circles.
No access arc to an arbitrarily prescribed boundary point is assumed. -/
noncomputable section
open Set Topology
open DifferentialGeometry.Topology
namespace RauzyN4.R148FiniteBridgeAvoidance
open R148FiniteJordanProtection R148CellBridges R148SlitAnnulusBridges
open R148MarkedCircleArcs
set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2600000

theorem circle_avoiding_finite (P : Cell) (G : Finset BoundarySpace) :
    ∃ x ∈ range P.circle, x ∉ (G : Set BoundarySpace) :=
  by
  letI : Infinite (Ioo (0:ℝ) 1) := Set.Ioo.infinite (by norm_num)
  have hinj : Function.Injective (fun t : Ioo (0:ℝ) 1 => (t.val : loopCircle)) := by
    intro s t h
    apply Subtype.ext
    exact (AddCircle.coe_eq_coe_iff_of_mem_Ico (p := (1:ℝ)) (a := 0)
      (by simpa using Ioo_subset_Ico_self s.property)
      (by simpa using Ioo_subset_Ico_self t.property)).mp h
  letI : Infinite loopCircle := Infinite.of_injective _ hinj
  exact (infinite_range_of_injective P.embedded.injective).exists_notMem_finite G.finite_toSet

/-- Both bridges and all four endpoints avoid the SAME finite marked set. -/
theorem two_bridges_avoiding_finite (P D : Cell) (hDP : D.closed ⊆ P.inside)
    (G : Finset BoundarySpace) :
    ∃ T S : Bridge P D, Disjoint (range T.path) (range S.path) ∧
      Disjoint (range T.path) (G : Set BoundarySpace) ∧
      Disjoint (range S.path) (G : Set BoundarySpace) ∧ T.a ≠ S.a ∧ T.b ≠ S.b := by
  classical
  obtain ⟨x,hx,hxG⟩ := circle_avoiding_finite P G
  obtain ⟨y,hy,hyG⟩ := circle_avoiding_finite D G
  obtain ⟨T,hT⟩ := bridge_avoiding P D hDP ∅ isClosed_empty
    (by intro a b ha hb; simpa only [sdiff_empty] using annulus_routing P D hDP a b ha.1 hb.1)
    G x y hx hy (by simpa only [empty_union] using hxG)
      (by simpa only [empty_union] using hyG)
  obtain ⟨x',hx',hx'G⟩ := circle_avoiding_finite P (insert T.a G)
  obtain ⟨y',hy',hy'G⟩ := circle_avoiding_finite D (insert T.b G)
  have hx'a : x' ≠ T.a := fun h => hx'G (by simp [h])
  have hy'b : y' ≠ T.b := fun h => hy'G (by simp [h])
  have hx'T : x' ∉ range T.path := fun h => hx'a (T.outer_meet.subset
    ⟨h,fun hi => disjoint_left.mp (circle_not_inside P) hx' hi⟩)
  have hy'T : y' ∉ range T.path := fun h => hy'b (T.inner_meet.subset
    ⟨h,circle_subset_closed D hy'⟩)
  obtain ⟨S,hS⟩ := bridge_avoiding P D hDP (range T.path)
    (isCompact_range T.path.continuous).isClosed (slit_routing P D hDP T)
    G x' y' hx' hy'
    (fun h => h.elim hx'T (fun hg => hx'G (Finset.mem_insert_of_mem hg)))
    (fun h => h.elim hy'T (fun hg => hy'G (Finset.mem_insert_of_mem hg)))
  have hd : Disjoint (range T.path) (range S.path) := disjoint_left.mpr
    (fun z ht hs => disjoint_left.mp hS hs (Or.inl ht))
  refine ⟨T,S,hd,?_,hS.mono_right subset_union_right,?_,?_⟩
  · simpa only [empty_union] using hT
  · intro he
    exact disjoint_left.mp hd ⟨0,T.path.source⟩ ⟨0,S.path.source.trans he.symm⟩
  · intro he
    exact disjoint_left.mp hd ⟨1,T.path.target⟩ ⟨1,S.path.target.trans he.symm⟩

/-- One of the actual two marked circle arcs avoids any nonendpoint point.
The point may lie on the parent circle; no planar circle theorem is used. -/
theorem circle_arc_avoiding (P : Cell) (a b z : BoundarySpace)
    (ha : a ∈ range P.circle) (hb : b ∈ range P.circle) (hab : a ≠ b)
    (hza : z ≠ a) (hzb : z ≠ b) :
    ∃ τ : Path a b, IsClosedEmbedding τ ∧ range τ ⊆ range P.circle ∧ z ∉ range τ := by
  obtain ⟨α,β,hα,hβ,hcov,hmeet⟩ := exists_marked_arcs P.circle P.embedded a b ha hb hab
  by_cases hz : z ∈ range α
  · have hzβ : z ∉ range β := fun h =>
      (hmeet.subset ⟨hz,h⟩).elim hza hzb
    have hi : Function.Injective β.symm := by
      intro s t he
      apply Subtype.ext
      have h := congrArg Subtype.val (hβ.injective he)
      change 1-(s:ℝ) = 1-(t:ℝ) at h
      linarith
    refine ⟨β.symm,IsClosedEmbedding.of_continuous_injective_isClosedMap
      β.symm.continuous hi β.symm.continuous.isClosedMap,?_,?_⟩
    · rw [Path.symm_range]; exact subset_union_right.trans hcov.subset
    · rwa [Path.symm_range]
  · exact ⟨α,hα,subset_union_left.trans hcov.subset,hz⟩

end RauzyN4.R148FiniteBridgeAvoidance
