import RauzyN4.BingTwoLocalUpdates

noncomputable section
open Set Topology
open DifferentialGeometry.Topology.PiecewiseLinear

namespace RauzyN4.BingMatchedSurfaceSections

open BingRadialSuccessor (E)
open BingPhysicalTransversePair (Sections boxCell)
open BingTransversePrismPair (Space disk)
open BingClosedCellSuccessor (CellTrace)
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1600000

/-- A global PL homeomorphism carrying each whole cap on its own preserved
cell restricts to all the required maps, including the two entire rims and
the common-face seam. Its one global inverse works on every restriction. -/
theorem sections_of_carried_caps {S T : Set E} {x y : E} {B : Bool → Set E}
    {f₀ inv₀ : E → E} (geom : Sections S T x y B f₀ inv₀) (g : E ≃ₜ E)
    (pl : IsPLHomeomorphOn g univ univ) (cells : ∀ i, g '' B i = B i)
    (caps : ∀ i, g '' (S ∩ B i) = T ∩ B i) (marked : g x = y) :
    Sections S T x y B g g.symm := by
  have both {X Y : Set E} (poly : IsPolyhedron X) (eq : g '' X = Y) :
      IsPLHomeomorphOn g X Y ∧ IsPLHomeomorphOn g.symm Y X := by
    have fw : IsPLHomeomorphOn g X Y := eq ▸ pl.restrict poly (subset_univ X)
    exact ⟨fw,fw.homeomorph_symm⟩
  have boundary (i : Bool) : g '' frontier (B i) = frontier (B i) := by
    rw [g.image_frontier,cells]
  have common : g '' (B false ∩ B true) = B false ∩ B true := by
    rw [image_inter g.injective,cells,cells]
  have seam : g '' (S ∩ (B false ∩ B true)) = T ∩ (B false ∩ B true) := by
    calc
      g '' (S ∩ (B false ∩ B true)) = g '' ((S ∩ B false) ∩ B true) := by rw [inter_assoc]
      _ = g '' (S ∩ B false) ∩ g '' (B true) := image_inter g.injective
      _ = (T ∩ B false) ∩ B true := by rw [caps,cells]
      _ = T ∩ (B false ∩ B true) := inter_assoc _ _ _
  have trace (i : Bool) : CellTrace (B i) S T g := by
    rcases geom.traces i with empty | ⟨a,b,pa,pb,oldRim,newRim,_⟩
    · exact Or.inl empty
    · refine Or.inr ⟨a,b,pa,pb,oldRim,newRim,?_⟩
      rw [← oldRim,← newRim,image_inter g.injective,caps,boundary]
  refine {
    balls := geom.balls
    separate := geom.separate
    face_disk := geom.face_disk
    old_caps := geom.old_caps
    new_caps := geom.new_caps
    traces := trace
    old_seam := geom.old_seam
    new_seam := geom.new_seam
    on_cells := ?_
    on_boundaries := fun i => (both (geom.balls i).isPLSphere_frontier.isPolyhedron (boundary i)).1
    on_caps := ?_
    on_face := both geom.face_disk.isPolyhedron common
    on_seams := both geom.old_seam.isPolyhedron seam
    marks := ⟨geom.marks.1,geom.marks.2.1,marked,by rw [← marked,g.symm_apply_apply]⟩ }
  · intro i
    obtain ⟨fw,bw⟩ := both (geom.balls i).isPolyhedron (cells i)
    exact ⟨fw,bw,fun z _ => g.symm_apply_apply z,fun z _ => g.apply_symm_apply z⟩
  · intro i
    obtain ⟨a,pa,_⟩ := (geom.old_caps i).chart
    exact both (show IsPLBall 2 (S ∩ B i) from ⟨a,pa⟩).isPolyhedron (caps i)

/-- The two already constructed ambient updates, composed in their original
order, supply the very maps in the physical sections certificate. -/
theorem sections_of_two_updates {S T U : Set E} {G : Space ≃ₜ E} {H h k : E ≃ₜ E}
    {x y : E} {r ε : ℝ} {f₀ inv₀ : E → E}
    (steps : BingTwoLocalUpdates.Updates G H h k U r ε)
    (geom : Sections S T x y (fun i => boxCell G i r) f₀ inv₀)
    (old : ∀ i, S ∩ boxCell G i r = G '' disk i r 1)
    (newSec : ∀ i, T ∩ boxCell G i r = G '' disk i r 2)
    (oldMark : G (BingTransversePrismPair.mark 1) = x)
    (newMark : G (BingTransversePrismPair.mark 2) = y) :
    Sections S T x y (fun i => boxCell G i r) (h.trans k) (h.trans k).symm := by
  apply sections_of_carried_caps geom (h.trans k) (steps.first.pl.trans steps.second.pl)
  · intro i
    change (k ∘ h) '' (boxCell G i r) = _
    rw [image_comp,steps.first.preserve_cells,steps.second.preserve_cells]
  · intro i
    rw [old,newSec]
    exact (steps.complete_disks i).1.forward
  · rw [← oldMark,← newMark]
    exact steps.composite_mark

end RauzyN4.BingMatchedSurfaceSections
