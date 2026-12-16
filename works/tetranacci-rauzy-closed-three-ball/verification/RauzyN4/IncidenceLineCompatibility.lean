import RauzyN4.GraphPathWordReduction

/-! Exact intersections of the elementary incidence segments. Parallel edges
and original self-loops remain distinguishable: two interiors meet only for
the identical elementary edge and the identical real parameter. -/
noncomputable section
open Set Filter Topology
namespace RauzyN4.AbstractGraph
set_option maxHeartbeats 3000000
variable {V : Type*} [DecidableEq V]

theorem line_injective {a b : V} (hab : a ≠ b) : Function.Injective (line a b) := by
  intro t u h
  apply Subtype.ext
  have he := congrFun h b
  simpa [line,vertex,Ne.symm hab] using he

theorem line_eq_vertex {a b v : V} (hab : a ≠ b) (t : I) :
    line a b t=vertex v ↔ (t=0 ∧ a=v) ∨ (t=1 ∧ b=v) := by
  constructor
  · intro h
    by_cases h0 : t=0
    · left
      refine ⟨h0,?_⟩
      rw [h0,line_zero] at h
      exact vertex_injective h
    · by_cases h1 : t=1
      · right
        refine ⟨h1,?_⟩
        rw [h1,line_one] at h
        exact vertex_injective h
      · have ht0 : 0 < (t:ℝ) := lt_of_le_of_ne t.property.1 (by intro he; exact h0 (Subtype.ext he.symm))
        have ht1 : (t:ℝ) < 1 := lt_of_le_of_ne t.property.2 (by intro he; exact h1 (Subtype.ext he))
        have ha : 0 < vertex v a := by rw [← h]; simpa only [line,vertex,Pi.single_eq_same,Pi.single_eq_of_ne hab,mul_one,mul_zero,add_zero] using sub_pos.mpr ht1
        have hb : 0 < vertex v b := by rw [← h]; simpa [line,vertex,hab,Ne.symm hab] using ht0
        have hav : a=v := by by_contra hn; simp [vertex,hn,Ne.symm hn] at ha
        have hbv : b=v := by by_contra hn; simp [vertex,hn,Ne.symm hn] at hb
        exact (hab (hav.trans hbv.symm)).elim
  · rintro (⟨rfl,rfl⟩|⟨rfl,rfl⟩)
    · exact line_zero _ _
    · exact line_one _ _

theorem interior_line_endpoints {a b c d : V} (hab : a ≠ b) {t u : I}
    (h0 : t ≠ 0) (h1 : t ≠ 1) (h : line a b t=line c d u) :
    (a=c ∧ b=d) ∨ (a=d ∧ b=c) := by
  have ht0 : 0 < (t:ℝ) := lt_of_le_of_ne t.property.1 (by intro he; exact h0 (Subtype.ext he.symm))
  have ht1 : (t:ℝ) < 1 := lt_of_le_of_ne t.property.2 (by intro he; exact h1 (Subtype.ext he))
  have ha : 0 < line c d u a := by rw [← h]; simpa only [line,vertex,Pi.single_eq_same,Pi.single_eq_of_ne hab,mul_one,mul_zero,add_zero] using sub_pos.mpr ht1
  have hb : 0 < line c d u b := by rw [← h]; simpa [line,vertex,hab,Ne.symm hab] using ht0
  rcases positive_at_endpoint ha with ha|ha <;> rcases positive_at_endpoint hb with hb|hb
  · exact (hab (ha.trans hb.symm)).elim
  · exact Or.inl ⟨ha,hb⟩
  · exact Or.inr ⟨ha,hb⟩
  · exact (hab (ha.trans hb.symm)).elim

namespace Incidence
variable {E X : Type*} [DecidableEq E] [TopologicalSpace X]
variable (D : PathWords.Graph V E X)

theorem leg_ordered_unique (e f : E) (j k : Fin 3)
    (ha : edgeNodes D e j.castSucc=edgeNodes D f k.castSucc)
    (hb : edgeNodes D e j.succ=edgeNodes D f k.succ) : e=f ∧ j=k := by
  fin_cases j <;> fin_cases k <;> simp [edgeNodes] at ha hb ⊢ <;> aesop

theorem leg_ne_reverse (e f : E) (j k : Fin 3)
    (ha : edgeNodes D e j.castSucc=edgeNodes D f k.succ)
    (hb : edgeNodes D e j.succ=edgeNodes D f k.castSucc) : False := by
  fin_cases j <;> fin_cases k <;> simp [edgeNodes] at ha hb <;> aesop

theorem leg_interior_unique (e f : E) (j k : Fin 3) {t u : I}
    (h0 : t ≠ 0) (h1 : t ≠ 1) (he : leg D e j t=leg D f k u) :
    e=f ∧ j=k ∧ t=u := by
  have h := congrArg Subtype.val he
  rcases interior_line_endpoints (successive_nodes_distinct D e j) h0 h1 h with h|h
  · obtain ⟨rfl,rfl⟩ := leg_ordered_unique D e f j k h.1 h.2
    exact ⟨rfl,rfl,line_injective (successive_nodes_distinct D e j) (congrArg Subtype.val he)⟩
  · exact (leg_ne_reverse D e f j k h.1 h.2).elim

end Incidence
end RauzyN4.AbstractGraph
