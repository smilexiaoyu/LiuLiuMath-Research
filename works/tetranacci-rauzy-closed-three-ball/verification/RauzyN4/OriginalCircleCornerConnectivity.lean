import RauzyN4.OriginalCoreCircles

/-! Exhaustive integer corner checks, interpreted in the actual projected
circles. Deleting ANY real point destroys at most one distinct corner. -/
noncomputable section
open Set Topology Relation
namespace RauzyN4.Noncut
set_option maxHeartbeats 12000000
set_option maxRecDepth 30000

def slotCorner (i : Fin 10) (a k : Fin 4) : Z4 := (slotCircle i a).corner k

def CornerEdge (i : Fin 10) (deleted : Option (Fin 4 × Fin 4)) (a b : Fin 4) : Prop :=
  a = b ∨ ∃ k l : Fin 4, slotCorner i a k = slotCorner i b l ∧
    match deleted with
    | none => True
    | some d => slotCorner i a k ≠ slotCorner i d.1 d.2

instance (i : Fin 10) (deleted : Option (Fin 4 × Fin 4)) (a b : Fin 4) :
    Decidable (CornerEdge i deleted a b) := by
  unfold CornerEdge; cases deleted <;> infer_instance

/-- At most three edges connect slot 0 to any slot after every possible
corner deletion; none also covers a deleted point outside all corner lists. -/
theorem corner_three_steps (i : Fin 10) :
    ∀ deleted : Option (Fin 4 × Fin 4), ∀ j : Fin 4, ∃ a b : Fin 4,
      CornerEdge i deleted 0 a ∧ CornerEdge i deleted a b ∧ CornerEdge i deleted b j := by
  fin_cases i <;> decide

private theorem reachable_reverse {α : Type*} {R : α → α → Prop}
    (hs : Symmetric R) {a b : α} (h : ReflTransGen R a b) : ReflTransGen R b a := by
  induction h with
  | refl => exact .refl
  | @tail b c hab hbc ih => exact (ReflTransGen.single (hs hbc)).trans ih

theorem slot_puncture_reachable (i : Fin 10) (p : R4) (a b : Fin 4) :
    ReflTransGen (fun c d => ((slotCircleSet i c \ {p}) ∩
      (slotCircleSet i d \ {p})).Nonempty) a b := by
  classical
  let R := fun c d => ((slotCircleSet i c \ {p}) ∩ (slotCircleSet i d \ {p})).Nonempty
  suffices h : ∃ deleted : Option (Fin 4 × Fin 4),
      ∀ c d, CornerEdge i deleted c d → R c d by
    obtain ⟨deleted, he⟩ := h
    have h0 (j : Fin 4) : ReflTransGen R 0 j := by
      obtain ⟨c,d,hc,hd,hj⟩ := corner_three_steps i deleted j
      exact ((ReflTransGen.single (he _ _ hc)).trans (.single (he _ _ hd))).trans
        (.single (he _ _ hj))
    have hs : Symmetric R := fun c d h => by simpa only [R, inter_comm] using h
    exact (reachable_reverse hs (h0 a)).trans (h0 b)
  by_cases hp : ∃ d : Fin 4 × Fin 4, thirdPoint (slotCorner i d.1 d.2) = p
  · obtain ⟨z,hz⟩ := hp
    refine ⟨some z, ?_⟩
    intro c d he
    rcases he with rfl | ⟨k,l,hkl,hn⟩
    · obtain ⟨x,hx⟩ := (slotCircle_puncture i c p).nonempty
      exact ⟨x,hx,hx⟩
    · have hnp : thirdPoint (slotCorner i c k) ≠ p := fun h =>
        hn (thirdPoint_injective (h.trans hz.symm))
      exact ⟨thirdPoint (slotCorner i c k),
        ⟨(slotCircle i c).corner_mem k,hnp⟩,
        ⟨by rw [hkl]; exact (slotCircle i d).corner_mem l,hnp⟩⟩
  · refine ⟨none, ?_⟩
    intro c d he
    rcases he with rfl | ⟨k,l,hkl,_⟩
    · obtain ⟨x,hx⟩ := (slotCircle_puncture i c p).nonempty
      exact ⟨x,hx,hx⟩
    · have hnp : thirdPoint (slotCorner i c k) ≠ p := fun h => hp ⟨(c,k),h⟩
      exact ⟨thirdPoint (slotCorner i c k),
        ⟨(slotCircle i c).corner_mem k,hnp⟩,
        ⟨by rw [hkl]; exact (slotCircle i d).corner_mem l,hnp⟩⟩

/-- The union of the four actual punctured circles is connected. -/
theorem four_punctured_circles_connected (i : Fin 10) (p : R4) :
    IsConnected (⋃ a : Fin 4, slotCircleSet i a \ {p}) :=
  IsConnected.iUnion_of_reflTransGen (fun a => (slotCircle_puncture i a p).isConnected)
    (slot_puncture_reachable i p)

end RauzyN4.Noncut
