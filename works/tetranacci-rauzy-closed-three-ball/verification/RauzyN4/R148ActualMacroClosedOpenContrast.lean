import RauzyN4.R148ActualTwoPredecessorComponents

/-! A literal counterexample to transferring closed attachment connectivity
through an ambient open cut. The closed two-old attachment is pathconnected;
the SAME attachment cut by the SAME ten-cell U0 has exactly two components,
although every circle in it has a full singular disk filling. -/
noncomputable section
open Set Topology
namespace RauzyN4.R148ActualMacroClosedOpenContrast
open OriginalStopping AffineCylinderInteriors
open R148ActualRecursivePortAffine R148ActualRecursivePortRootIdentifications
open R148ActualMacroPredecessorNormalization R148ActualFirstMacroTripleWitness
open R148ActualFirstMacroOpenRetention R148ActualFirstMacroFourContacts
open R148ActualTwoPredecessorComponents
set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option maxRecDepth 100000

def twoOldClosed : Set stablePlane :=
  (planeCell firstMacroNew0 ∪ planeCell firstMacroNew1) ∩
    (planeCell firstMacroOld2 ∪ planeCell firstMacroOld3)

theorem two_old_closed_eq_diagonals :
    twoOldClosed = diagonalClosed 0 ∪ diagonalClosed 1 := by
  apply Subset.antisymm
  · rintro x ⟨h0|h1,h2|h3⟩
    · exact Or.inl ⟨h0,h2⟩
    · have he := first_new0_old3_whole_singleton.subset ⟨h0,h3⟩
      obtain rfl := mem_singleton_iff.mp he
      exact Or.inl ⟨first_tie_point_whole_memberships.1,
        first_tie_point_whole_memberships.2.2⟩
    · have he := first_tie_second_cross_piece_whole_singleton.subset ⟨h1,h2⟩
      obtain rfl := mem_singleton_iff.mp he
      exact Or.inl ⟨first_tie_point_whole_memberships.1,
        first_tie_point_whole_memberships.2.2⟩
    · exact Or.inr ⟨h1,h3⟩
  · rintro x (⟨h0,h2⟩|⟨h1,h3⟩)
    · exact ⟨Or.inl h0,Or.inl h2⟩
    · exact ⟨Or.inr h1,Or.inr h3⟩

theorem diagonalClosed_isPathConnected (i : Fin 2) : IsPathConnected (diagonalClosed i) := by
  have h (r : Fin 12) (b : OriginalStopping.Blocks) :
      IsPathConnected (wordHomeomorph (word b) '' planeRoot r) := by
    have hr : IsPathConnected (planeRoot r) :=
      (rootContact_isPathConnected r).preimage_coe
        (R148AffineRootMemberBoundary.rootContact_subset_plane r)
    exact hr.image (wordHomeomorph (word b)).continuous
  fin_cases i
  · change IsPathConnected (planeCell firstMacroNew0 ∩ planeCell firstMacroOld2)
    rw [first_macro_cross_piece_whole_root4]
    exact h 4 firstMacroOld2
  · change IsPathConnected (planeCell firstMacroNew1 ∩ planeCell firstMacroOld3)
    rw [first_new1_old3_whole_root2]
    exact h 2 firstMacroOld3

theorem two_old_closed_pathConnected : IsPathConnected twoOldClosed := by
  rw [two_old_closed_eq_diagonals]
  apply (diagonalClosed_isPathConnected 0).union (diagonalClosed_isPathConnected 1)
  exact ⟨firstTiePoint,
    ⟨first_tie_point_whole_memberships.1,first_tie_point_whole_memberships.2.2⟩,
    first_tie_point_whole_memberships.2.1,first_tie_mem_old3⟩

theorem two_old_closed_cut_eq_attachment :
    twoOldClosed ∩ firstMacroU0 = twoOldAttachment := rfl

/-- Exact closed/open contrast on the original cells, not an abstract example. -/
theorem actual_closed_connected_open_disconnected :
    IsPathConnected twoOldClosed ∧ ¬ IsPreconnected (twoOldClosed ∩ firstMacroU0) :=
  ⟨two_old_closed_pathConnected,two_old_attachment_not_preconnected⟩

/-- Loop filling alone does not license pathconnectedness of this attachment. -/
theorem actual_disconnected_attachment_all_circles_fill :
    ¬ IsPreconnected twoOldAttachment ∧
      ∀ f : C(PathDisk.Sphere,stablePlane), range f ⊆ twoOldAttachment →
        ∃ F : C(PathDisk.Disk,stablePlane),
          F.comp (ContinuousMap.inclusion Metric.sphere_subset_closedBall) = f ∧
          range F ⊆ twoOldAttachment := by
  refine ⟨two_old_attachment_not_preconnected,?_⟩
  intro f hf
  obtain ⟨i,F,_,htrace,hF⟩ := two_old_componentwise_circle_filling f hf
  exact ⟨F,htrace,hF.trans (openPiece_subset_attachment i)⟩

end RauzyN4.R148ActualMacroClosedOpenContrast
