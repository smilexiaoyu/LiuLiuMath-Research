import RauzyN4.BingSharedFacePhysical
import RauzyN4.BingNestedTerminalFlags
import DifferentialGeometry.Topology.PiecewiseLinear.AmbientExtension

noncomputable section
open Set Topology
open DifferentialGeometry.Topology.PiecewiseLinear

namespace RauzyN4.BingRelativeConvexCarrier

open BingRadialSuccessor (E)
set_option autoImplicit false
set_option Elab.async false

/-- Carry the whole first solid into the second by a single ambient PL map.
The outer boundary and the entire exterior of the window are fixed. -/
theorem move_inside {W P Q : Set E} (hW : IsHPolytope W) (hP : IsHPolytope P)
    (hQ : IsHPolytope Q) (inP : P ⊆ interior W) (inQ : Q ⊆ interior W)
    {o : E} (po : o ∈ interior P) (qo : o ∈ interior Q) :
    ∃ g : E ≃ₜ E, IsPLHomeomorphOn g univ univ ∧ EqOn g id (interior W)ᶜ ∧ g '' P = Q := by
  obtain ⟨C,cover,_,_,matchPair⟩ :=
    BingBisectedTerminalCells.exists_common_cells_with_window hW (inP (interior_subset po))
  obtain ⟨m⟩ := matchPair P Q hP hQ inP inQ po qo
  let g := BingInheritedChart.cellMotion m
  have meet : g.ambient '' (C false ∩ C true) = C false ∩ C true := by
    rw [image_inter g.ambient.injective,g.cells,g.cells]
  have onWindow := (g.cell_pl false).union (g.cell_pl true)
    (m.ball false).isPolyhedron (m.ball true).isPolyhedron meet
  rw [← BingSharedFacePhysical.two_cell_union,cover] at onWindow
  have fixed : EqOn g.ambient id (interior W)ᶜ := cover ▸ g.exterior
  refine ⟨g.ambient,onWindow.univ_of_eqOn_compl hW.isPolyhedron
    (fixed.mono (compl_subset_compl.mpr interior_subset)),fixed,?_⟩
  have inside : (interior (g.ambient '' P)).Nonempty := by
    rw [← g.ambient.image_interior]
    exact ⟨g.ambient o,mem_image_of_mem _ po⟩
  exact DifferentialGeometry.Analysis.IsCompact.eq_of_frontier_eq_convex_closed
    (hP.isCompact.image g.ambient.continuous) inside hQ.convex hQ.isCompact.isClosed
    ((g.ambient.image_frontier P).symm.trans g.target)

end RauzyN4.BingRelativeConvexCarrier
