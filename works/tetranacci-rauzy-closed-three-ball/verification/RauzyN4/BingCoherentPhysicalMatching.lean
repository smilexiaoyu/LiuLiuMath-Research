import RauzyN4.BingSharedFaceCandidates
import RauzyN4.BingPhysicalCellTransport

noncomputable section
open Set Metric Topology
open DifferentialGeometry.Topology.PiecewiseLinear

namespace RauzyN4.BingCoherentPhysicalMatching

open BingRadialSuccessor (E)
open BingClosedCellSuccessor (BoundaryMatching CellTrace)
open BingInheritedChart (CellMotion)
open BingSharedFaceCandidates (rimMotion)
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1800000

private theorem transport_image {D U V : Set E} (g h : E ≃ₜ E)
    (hg : g '' D = U) (hh : h '' D = V) :
    (g.symm.trans h) '' U = V := by
  change (h ∘ g.symm) '' U = V
  rw [image_comp,← hg,BingPhysicalCellTransport.cancel_image,hh]

private theorem transport_cap {B S₀ S T : Set E} {b : E → E}
    (old : CellTrace B S₀ S b) (g : E ≃ₜ E)
    (pl : IsPLHomeomorphOn g B B) (surface : g '' (S ∩ B) = T ∩ B)
    (front : g '' frontier B = frontier B) : CellTrace B S T g := by
  rcases old with ⟨_,empty⟩ | ⟨_,r,_,hr,_,rim,_⟩
  · exact Or.inl ⟨empty,by rw [← surface,empty,image_empty]⟩
  · have disk : IsPLBall 2 (S ∩ B) := ⟨r,hr⟩
    have cap := pl.restrict disk.isPolyhedron (show S ∩ B ⊆ B from inter_subset_right)
    rw [surface] at cap
    have newRim : (T ∩ B) ∩ frontier B = g '' (r '' stdSimplexBoundary 2) := by
      calc
        (T ∩ B) ∩ frontier B = (g '' (S ∩ B)) ∩ (g '' frontier B) :=
          congrArg₂ (· ∩ ·) surface.symm front.symm
        _ = g '' ((S ∩ B) ∩ frontier B) := (image_inter g.injective).symm
        _ = g '' (r '' stdSimplexBoundary 2) := congrArg (Set.image g) rim
    exact Or.inr ⟨r,g ∘ r,hr,hr.trans cap,rim,by rwa [image_comp],(image_comp _ _ _).symm⟩

variable {C : Bool → Set E} {S₀ S T : Set E}

private theorem cell_pl (mk : BoundaryMatching C S₀ S) (ml : BoundaryMatching C S₀ T)
    (i : Bool) : IsPLHomeomorphOn ((rimMotion mk).ambient.symm.trans (rimMotion ml).ambient)
      (C i) (C i) :=
  ((rimMotion mk).cell_pl i).homeomorph_symm.trans ((rimMotion ml).cell_pl i)

/-- Two motions from a single initial surface determine a matching
between their outputs on the same closed three-cells. Each new cap is
the image of the whole source cap under the relative ambient motion. -/
def between (mk : BoundaryMatching C S₀ S) (ml : BoundaryMatching C S₀ T) :
    BoundaryMatching C S T := by
  let g := rimMotion mk
  let h := rimMotion ml
  let f := g.ambient.symm.trans h.ambient
  have cell (i : Bool) : f '' C i = C i :=
    transport_image _ _ (g.cells i) (h.cells i)
  have front (i : Bool) : f '' frontier (C i) = frontier (C i) := by
    rw [f.image_frontier,cell]
  have frontPL (i : Bool) : IsPLHomeomorphOn f (frontier (C i)) (frontier (C i)) := by
    have b := (cell_pl mk ml i).restrict (mk.ball i).isPLSphere_frontier.isPolyhedron
      (mk.ball i).isPolyhedron.isClosed.frontier_subset
    change IsPLHomeomorphOn f (frontier (C i)) (f '' frontier (C i)) at b
    rwa [front] at b
  exact {
    ball := mk.ball
    separated := mk.separated
    boundary := fun _ => f
    boundary_pl := frontPL
    trace := fun i => transport_cap (mk.trace i) f (cell_pl mk ml i)
      (transport_image _ _ (g.traces i) (h.traces i)) (front i)
    agree := fun _ _ _ => Set.eqOn_refl _ _
    face_image := fun i j _ => by rw [image_inter f.injective,cell,cell]
    exterior_fixed := fun _ _ hx =>
      (congrArg h.ambient (g.exterior_inv hx.2.2)).trans (h.exterior hx.2.2)
    outside := mk.outside.symm.trans ml.outside }

/-- The ambient motion realizing this matching is the literal change
between the two initial motions. Its inverse fixes the exterior too. -/
def between_motion (mk : BoundaryMatching C S₀ S) (ml : BoundaryMatching C S₀ T) :
    CellMotion (between mk ml) where
  ambient := (rimMotion mk).ambient.symm.trans (rimMotion ml).ambient
  target := transport_image _ _ (rimMotion mk).target (rimMotion ml).target
  cells i := transport_image _ _ ((rimMotion mk).cells i) ((rimMotion ml).cells i)
  cell_pl := cell_pl mk ml
  skeleton _ _ _ := rfl
  traces i := transport_image _ _ ((rimMotion mk).traces i) ((rimMotion ml).traces i)
  exterior _ hx := (congrArg (rimMotion ml).ambient ((rimMotion mk).exterior_inv hx)).trans
    ((rimMotion ml).exterior hx)
  exterior_inv _ hx := (congrArg (rimMotion mk).ambient ((rimMotion ml).exterior_inv hx)).trans
    ((rimMotion mk).exterior hx)

theorem between_mark (mk : BoundaryMatching C S₀ S) (ml : BoundaryMatching C S₀ T)
    (i : Bool) (p : E) :
    (between mk ml).boundary i ((rimMotion mk).ambient p) = (rimMotion ml).ambient p :=
  congrArg (rimMotion ml).ambient ((rimMotion mk).ambient.symm_apply_apply p)

end RauzyN4.BingCoherentPhysicalMatching
