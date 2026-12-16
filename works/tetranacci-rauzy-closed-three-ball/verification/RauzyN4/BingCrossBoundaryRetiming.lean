import RauzyN4.BingCrossBoundaryFirstStep

noncomputable section
open Set Metric Topology
open DifferentialGeometry.Topology.PiecewiseLinear

namespace RauzyN4.BingCrossBoundaryRetiming

open BingRadialSuccessor (E)
open BingCrossBoundaryFirstStep (First)
open BingActualFixedWordThreeColor R148ActualEuclideanBoundarySphere
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1700000

theorem fixed_inverse (g : E ≃ₜ E) {U : Set E} (hg : EqOn g id U) : EqOn g.symm id U :=
  fun _ hx => g.symm_apply_eq.mpr (hg hx).symm

theorem preserves_of_exterior (g : E ≃ₜ E) {W : Set E} (hg : EqOn g id Wᶜ) : g '' W = W := by
  have eq := hg.image_eq_self
  rw [g.image_compl] at eq
  exact compl_inj_iff.mp eq

theorem physical_solid_preserved {D : Set E} (hD : IsPLBall 3 D) (h : E ≃ₜ E)
    (fixed : EqOn h id (frontier D)) : h '' D = D := by
  obtain ⟨g,_,gD⟩ := BingMovingTransverseFrame.solid_cube hD (by norm_num : (0 : ℝ) < 1)
  have frontierH := (h.image_frontier D).symm.trans fixed.image_eq_self
  have pos : (interior (g '' (h '' D))).Nonempty := by
    rw [← g.image_interior,← h.image_interior]
    exact (hD.interior_nonempty.image h).image g
  have fr : frontier (g '' (h '' D)) = frontier (BingTransverseCube.cube 1) := by
    rw [← g.image_frontier,frontierH,g.image_frontier,gD]
  have close := DifferentialGeometry.Analysis.IsCompact.eq_of_frontier_eq_convex_closed
    ((hD.isPolyhedron.isCompact.image h.continuous).image g.continuous) pos
    (BingTransverseCube.poly 1).convex (BingTransverseCube.poly 1).isClosed fr
  exact g.injective.image_injective (close.trans gD.symm)

theorem retimed_first_of_solid {D₀ D W : Set E} {H g h : E ≃ₜ E} {first tail : ℝ}
    (old : First D₀ D W H g first tail) (hW : IsPLBall 3 W)
    (hcost : diam W < first) (hInv : diam (H.symm '' W) < first)
    (pl : IsPLHomeomorphOn h univ univ) (stableD : h '' D = D)
    (fixedIn : EqOn h id euclideanInsideᶜ) (enclose : euclideanTile ⊆ interior W) :
    First D₀ D W H (g.trans h) first tail := by
  have inW := BingCrossBoundaryFirstStep.inside_in_tile.trans enclose
  have onW : EqOn h id (interior W)ᶜ := fixedIn.mono (compl_subset_compl.mpr inW)
  have guard : EqOn (g.trans h) id (interior W)ᶜ := fun _ hx =>
    (congrArg h (old.fixed hx)).trans (onW hx)
  have stableW := preserves_of_exterior h (onW.mono (compl_subset_compl.mpr interior_subset))
  have window : (g.trans h) '' W = W := by change (h ∘ g) '' W = W; rw [image_comp,old.window,stableW]
  have solid : (g.trans h) '' D₀ = D := by change (h ∘ g) '' D₀ = D; rw [image_comp,old.solid,stableD]
  obtain ⟨fwd,inv⟩ := BingCrossBoundaryFirstStep.window_cost H _ hW.isPolyhedron.isCompact hcost hInv guard window
  have keepTile := preserves_of_exterior h
    (fixedIn.mono (compl_subset_compl.mpr BingCrossBoundaryFirstStep.inside_in_tile))
  have backTile : h.symm '' euclideanTile = euclideanTile := by
    calc
      h.symm '' euclideanTile = h.symm '' (h '' euclideanTile) := congrArg (Set.image h.symm) keepTile.symm
      _ = euclideanTile := by rw [h.image_symm,h.preimage_image]
  refine ⟨old.pl.trans pl,guard,window,solid,fwd,inv,?_,?_⟩
  · intro z hz
    apply old.shell (h.symm z)
    refine ⟨backTile.subset (mem_image_of_mem h.symm hz.1),?_⟩
    intro bad
    have eq := mem_image_of_mem h bad
    rw [h.image_interior,stableD,h.apply_symm_apply] at eq
    exact hz.2 eq
  · intro p hp
    change g.symm (h.symm p) ∈ euclideanInside
    rw [fixed_inverse h fixedIn (BingCrossBoundaryFirstStep.boundary_outside_inside hp), id_eq]
    exact old.across p hp

theorem retimed_first {D₀ D W : Set E} {H g h : E ≃ₜ E} {first tail : ℝ}
    (old : First D₀ D W H g first tail) (hD : IsPLBall 3 D) (hW : IsPLBall 3 W)
    (hcost : diam W < first) (hInv : diam (H.symm '' W) < first)
    (pl : IsPLHomeomorphOn h univ univ) (fixedS : EqOn h id (frontier D))
    (fixedIn : EqOn h id euclideanInsideᶜ) (enclose : euclideanTile ⊆ interior W) :
    First D₀ D W H (g.trans h) first tail :=
  retimed_first_of_solid old hW hcost hInv pl (physical_solid_preserved hD h fixedS) fixedIn enclose

end RauzyN4.BingCrossBoundaryRetiming
