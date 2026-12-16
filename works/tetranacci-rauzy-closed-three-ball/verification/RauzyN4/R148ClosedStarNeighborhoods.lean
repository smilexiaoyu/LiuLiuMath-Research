import RauzyN4.R148OriginalInteriorLeafStars

/-! Whole closed-leaf stars have stable open control at every actual point,
including points of the old circle and seams. This transfers an established
star bound to a whole neighborhood; it does not construct a small boundary
star or a uniform mesh. -/
noncomputable section
open Set Topology Filter
open DifferentialGeometry.Topology
namespace RauzyN4.R148ClosedStarNeighborhoods
open R148FiniteJordanProtection R148ProtectedJordanSubdivision
open R148JordanRefinementTree R148OriginalInteriorLeafStars
set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2600000

theorem closedStar_node {P : Cell} (S : BinarySplit P)
    (L : Refinement S.left) (R : Refinement S.right) (x : BoundarySpace) :
    closedStar (.node S L R) x = closedStar L x ∪ closedStar R x := by
  ext z
  change (∃ D, D ∈ L.leaves ++ R.leaves ∧ x ∈ D.closed ∧ z ∈ D.closed) ↔
    (∃ D, D ∈ L.leaves ∧ x ∈ D.closed ∧ z ∈ D.closed) ∨
    (∃ D, D ∈ R.leaves ∧ x ∈ D.closed ∧ z ∈ D.closed)
  simp only [List.mem_append, or_and_right, exists_or]

theorem closedStar_isCompact {P : Cell} (T : Refinement P) (x : BoundarySpace) :
    IsCompact (closedStar T x) := by
  induction T with
  | leaf P =>
    by_cases hx : x ∈ P.closed
    · have h : closedStar (.leaf P) x = P.closed := by
        ext z
        simp [closedStar, Refinement.leaves, hx]
      rw [h]
      exact P.closed_isCompact
    · have h : closedStar (.leaf P) x = ∅ := by
        ext z
        simp [closedStar, Refinement.leaves, hx]
      rw [h]
      exact isCompact_empty
  | node S L R ihL ihR =>
    rw [closedStar_node]
    exact ihL.union ihR

theorem closedStar_isClosed {P : Cell} (T : Refinement P) (x : BoundarySpace) :
    IsClosed (closedStar T x) :=
  (closedStar_isCompact T x).isClosed

theorem closedStar_subset_parent {P : Cell} (T : Refinement P) (x : BoundarySpace) :
    closedStar T x ⊆ P.closed := by
  rintro z ⟨D, hd, _, hz⟩
  exact T.leaf_closed_subset hd hz

theorem self_mem_closedStar {P : Cell} (T : Refinement P)
    {x : BoundarySpace} (hx : x ∈ P.closed) : x ∈ closedStar T x := by
  obtain ⟨D, hd, hxD⟩ := (T.closed_cover x).mp hx
  exact ⟨D, hd, hxD, hxD⟩

/-- A whole-star containment at ANY actual point controls all stars on a
genuine open neighborhood. No nonseam or single-incident-leaf premise. -/
theorem closedStar_open_control {P : Cell} (T : Refinement P)
    (x : BoundarySpace) (O : Set BoundarySpace) (hx : closedStar T x ⊆ O) :
    ∃ N : Set BoundarySpace, IsOpen N ∧ x ∈ N ∧
      ∀ z ∈ N, closedStar T z ⊆ O := by
  classical
  let N : Set BoundarySpace :=
    ⋂ D ∈ T.leaves.toFinset, if x ∈ D.closed then univ else D.closedᶜ
  have hN : IsOpen N := by
    apply isOpen_biInter_finset
    intro D hd
    split_ifs
    · exact isOpen_univ
    · exact D.closed_isClosed.isOpen_compl
  have hxN : x ∈ N := by
    apply mem_iInter₂.mpr
    intro D hd
    split_ifs with hxD
    · exact mem_univ _
    · exact hxD
  refine ⟨N, hN, hxN, ?_⟩
  intro z hz w hw
  obtain ⟨D, hd, hzD, hwD⟩ := hw
  by_cases hxD : x ∈ D.closed
  · exact hx ⟨D, hd, hxD, hwD⟩
  · have hn := mem_iInter₂.mp hz D (List.mem_toFinset.mpr hd)
    rw [if_neg hxD] at hn
    exact False.elim (hn hzD)

/-- The SAME open neighborhood keeps its whole closed-star bound under
every compatible continuation, even when later cuts cross its points. -/
theorem closedStar_stable_open_control {P : Cell} (T : Refinement P)
    (x : BoundarySpace) (O : Set BoundarySpace) (hx : closedStar T x ⊆ O) :
    ∃ N : Set BoundarySpace, IsOpen N ∧ x ∈ N ∧
      ∀ (U : Refinement P), Refinement.Extends T U →
        ∀ z ∈ N, closedStar U z ⊆ O := by
  obtain ⟨N, hN, hxN, hNO⟩ := closedStar_open_control T x O hx
  exact ⟨N, hN, hxN, fun U hTU z hz =>
    (closedStar_mono hTU z).trans (hNO z hz)⟩

/-- Certified whole-star control is an open set of original points. -/
theorem isOpen_closedStar_control {P : Cell} (T : Refinement P)
    (O : Set BoundarySpace) : IsOpen {x | closedStar T x ⊆ O} := by
  apply isOpen_iff_mem_nhds.mpr
  intro x hx
  obtain ⟨N, hN, hxN, hNO⟩ := closedStar_open_control T x O hx
  exact mem_of_superset (hN.mem_nhds hxN) (fun z hz => hNO z hz)

/-- Once the entire incident star has a metric bound, the SAME bound holds
on a whole open neighborhood and after all compatible future refinements. -/
theorem small_closedStar_stable_neighborhood {P : Cell} (T : Refinement P)
    (x : BoundarySpace) (ε : ℝ)
    (hx : ∀ a ∈ closedStar T x, ∀ b ∈ closedStar T x, dist a b < ε) :
    ∃ N : Set BoundarySpace, IsOpen N ∧ x ∈ N ∧
      ∀ (U : Refinement P), Refinement.Extends T U →
        ∀ z ∈ N, ∀ a ∈ closedStar U z, ∀ b ∈ closedStar U z, dist a b < ε := by
  obtain ⟨N, hN, hxN, hNO⟩ := closedStar_stable_open_control T x (closedStar T x) Subset.rfl
  exact ⟨N, hN, hxN, fun U hTU z hz a ha b hb =>
    hx a (hNO U hTU z hz ha) b (hNO U hTU z hz hb)⟩

end RauzyN4.R148ClosedStarNeighborhoods
