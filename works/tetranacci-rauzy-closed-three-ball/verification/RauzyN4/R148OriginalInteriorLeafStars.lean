import RauzyN4.R148NestedCellRefinement

/-! Genuine uniformly small CLOSED stars in neighborhoods of points away
from a current finite seam. A prescribed inner Cell becomes a literal leaf
and retains its entire size under every later compatible refinement.
This is local star control, not a global mesh or a disk recognition theorem. -/
noncomputable section
open Set Topology Filter
open DifferentialGeometry.Topology
namespace RauzyN4.R148OriginalInteriorLeafStars
open R148FiniteJordanProtection R148JordanRefinementTree R148NestedCellRefinement
set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2600000
set_option maxRecDepth 4000

/-- Union of the entire closed leaves actually containing the given point. -/
def closedStar {P : Cell} (T : Refinement P) (x : BoundarySpace) : Set BoundarySpace :=
  {z | ∃ D ∈ T.leaves, x ∈ D.closed ∧ z ∈ D.closed}

/-- Even after new cuts pass through the point, its closed star cannot grow. -/
theorem closedStar_mono {P : Cell} {T U : Refinement P}
    (hTU : Refinement.Extends T U) (x : BoundarySpace) :
    closedStar U x ⊆ closedStar T x := by
  rintro z ⟨D,hD,hx,hz⟩
  obtain ⟨E,hE,hDE⟩ := hTU.2 D hD
  exact ⟨E,hE,hDE hx,hDE hz⟩

theorem closedStar_eq_leaf {P : Cell} (T : Refinement P)
    {D : Cell} (hD : D ∈ T.leaves) {x : BoundarySpace} (hx : x ∈ D.inside) :
    closedStar T x = D.closed := by
  apply Subset.antisymm
  · rintro z ⟨E,hE,hxE,hzE⟩
    have he := leaf_unique_at_inside T hD hE hx hxE
    exact he ▸ hzE
  · intro z hz
    exact ⟨D,hD,subset_closure hx,hz⟩

/-- Every nonseam point of ANY actual current tree has a whole open
neighborhood on which the newly refined closed star is ONE prescribed
small cell. Every old seam is retained. No sampling argument is used. -/
theorem refine_small_star_off_seams {P : Cell} (T : Refinement P)
    (x : BoundarySpace) (hx : x ∈ P.closed \ T.seams)
    (O : Set BoundarySpace) (hO : O ∈ 𝓝 x) (ε : ℝ) (hε : 0 < ε) :
    ∃ (U : Refinement P) (D : Cell), Refinement.Extends T U ∧
      D ∈ U.leaves ∧ x ∈ D.inside ∧ D.closed ⊆ O ∧
      (∀ a ∈ D.closed, ∀ b ∈ D.closed, dist a b < ε) ∧
      (∀ z ∈ D.inside, closedStar U z = D.closed) ∧
      (∀ (W : Refinement P), Refinement.Extends U W →
        ∀ z ∈ D.inside, closedStar W z ⊆ D.closed) ∧
      U.leaves.length ≤ 3 * T.leaves.length := by
  obtain ⟨E,hE,hxE⟩ := (T.residual_cover x).mp hx
  have hN : E.inside ∩ (O ∩ Metric.ball x (ε/2)) ∈ 𝓝 x :=
    inter_mem (E.inside_open.mem_nhds hxE)
      (inter_mem hO (Metric.ball_mem_nhds x (half_pos hε)))
  obtain ⟨D,hxD,hDN⟩ := exists_small_cell x _ hN
  have hDE : D.closed ⊆ E.inside := hDN.trans inter_subset_left
  obtain ⟨U,hTU,hDU,hlen⟩ := isolate_inside_current_leaf T E D hE hDE
  refine ⟨U,D,hTU,hDU,hxD,fun a ha => (hDN ha).2.1,?_,?_,?_,hlen⟩
  · intro a ha b hb
    have ha' : dist a x < ε/2 := (hDN ha).2.2
    have hb' : dist b x < ε/2 := (hDN hb).2.2
    have htri := dist_triangle a x b
    rw [dist_comm x b] at htri
    linarith
  · intro z hz
    exact closedStar_eq_leaf U hDU hz
  · intro W hUW z hz
    have hm := closedStar_mono hUW z
    rw [closedStar_eq_leaf U hDU hz] at hm
    exact hm

/-- Original point-neighborhood output: exactly three complete closed
leaves cover the original chosen parent; the given point has a uniformly
small closed star on an actual open neighborhood, permanently preserved
under every compatible continuation. The other two leaves need not be small. -/
theorem exists_original_three_leaf_small_star (p : BoundarySpace)
    (O : Set BoundarySpace) (hO : O ∈ 𝓝 p) (ε : ℝ) (hε : 0 < ε) :
    ∃ (P D : Cell) (T : Refinement P), p ∈ D.inside ∧
      D.closed ⊆ P.inside ∧ P.closed ⊆ O ∧ T.leaves.length = 3 ∧ D ∈ T.leaves ∧
      (∀ a ∈ D.closed, ∀ b ∈ D.closed, dist a b < ε) ∧
      (∀ z ∈ D.inside, closedStar T z = D.closed) ∧
      (∀ (U : Refinement P), Refinement.Extends T U →
        ∀ z ∈ D.inside, closedStar U z ⊆ D.closed) ∧
      (∀ z ∈ P.closed, ∃ E ∈ T.leaves, z ∈ E.closed) := by
  obtain ⟨P,hpP,hPO⟩ := exists_small_cell p O hO
  obtain ⟨D,hpD,hD⟩ := exists_small_cell p (P.inside ∩ Metric.ball p (ε/2))
    (inter_mem (P.inside_open.mem_nhds hpP) (Metric.ball_mem_nhds p (half_pos hε)))
  have hDP : D.closed ⊆ P.inside := hD.trans inter_subset_left
  obtain ⟨T,E,F,hT,_⟩ := exists_three_leaf_isolation P D hDP
  have hDT : D ∈ T.leaves := by rw [hT]; exact List.mem_cons_self
  refine ⟨P,D,T,hpD,hDP,hPO,?_,hDT,?_,?_,?_,fun z hz => (T.closed_cover z).mp hz⟩
  · simp only [hT,List.length_cons,List.length_nil]
  · intro a ha b hb
    have ha' : dist a p < ε/2 := (hD ha).2
    have hb' : dist b p < ε/2 := (hD hb).2
    have htri := dist_triangle a p b
    rw [dist_comm p b] at htri
    linarith
  · intro z hz
    exact closedStar_eq_leaf T hDT hz
  · intro U hTU z hz
    have hm := closedStar_mono hTU z
    rw [closedStar_eq_leaf T hDT hz] at hm
    exact hm

end RauzyN4.R148OriginalInteriorLeafStars
