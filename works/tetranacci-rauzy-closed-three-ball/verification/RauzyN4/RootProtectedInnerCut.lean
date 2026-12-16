import RauzyN4.RootComponentGeometry
import RauzyN4.RetainedRelativeInnerStep

/-!
Produce the RAW actual cut of the connected current core.  The disk and
its thickening are outputs.  Protection excludes compression on the
original root boundary, and the actual wall formula proves that the
entire thickening avoids that root.  The ambient set may be closed.
-/

noncomputable section
open Set Topology Classical
open scoped ContinuousMap
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear

namespace RauzyN4.RootProtectedInnerCut

open MixedCoreGoal RelativeInnerCoreGoal RootComponentGeometry
open HandleReconstructionGoal

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {U : Set E}

/-- The entire geometric operation, retaining the actual prism and
actual cut used by both the group decomposition and the geometry. -/
structure Cut (S : Set E) (C : MultiCoreIn U) where
  component : ConnectedComponents (boundaryComplex 3 C.complex).space
  disk : Set E
  parameter : (Fin 3 → ℝ) → E
  diskPL : IsPLHomeomorphOn parameter (stdSimplex ℝ (Fin 3)) disk
  diskInside : disk ⊆ C.carrier
  diskBoundary : disk ∩ frontier C.carrier = parameter '' stdSimplexBoundary 2
  boundaryInside : parameter '' stdSimplexBoundary 2 ⊆
    (connectedComponentComplex (boundaryComplex 3 C.complex) component).space
  essential : ¬ (ContinuousMap.inclusion boundaryInside).Nullhomotopic
  data : InteriorCompressionGoal.ActualInteriorCompressionData C.complex disk U parameter
  away_root : Disjoint S data.ball
  separating : SeparatingConclusion data
  nonseparating : NonseparatingConclusion data

/-- The Loop Theorem supplies the disk.  The actual prism is first
constructed in the open ambient universe and then retargeted into the
same original ambient set using its already proved containment. -/
theorem exists_cut (hdim : Module.finrank ℝ E = 3)
    (S : Set E) (C : MultiCoreIn U) (hC : IsConnected C.carrier)
    (hP : Protected S C) (hnot : ¬ InnerIncompressible C) :
    Nonempty (Cut S C) := by
  obtain ⟨j, hj, hinj⟩ := hP
  unfold InnerIncompressible at hnot
  push_neg at hnot
  obtain ⟨c, x, hbad⟩ := hnot
  have hjc : j ≠ c := by
    intro he
    subst c
    exact hbad (hinj x)
  obtain ⟨D, r, hr, hDC, hDf, hboundary, hnon⟩ :=
    EssentialDiskBridge.exists_essential_proper_disk_of_noninjective
      C.complex C.manifold hdim c x hbad
  obtain ⟨d0, _, _⟩ :=
    HandleReconstructionCertified.actual_interior_compression_with_reconstruction
      C.complex C.manifold hC hdim c D univ r hr hDC hDf hboundary
        isOpen_univ (subset_univ _)
  let d := RelativeInteriorRetarget.retarget d0 C.inside
  obtain ⟨hsep, hnsep⟩ := RelativeInteriorRetarget.reconstruction d0 C.inside hC
  have hSB : Disjoint S d.ball := by
    apply disjoint_left.mpr
    intro y hyS hyB
    have hyj : y ∈ (connectedComponentComplex (boundaryComplex 3 C.complex) j).space :=
      hj.symm.subset hyS
    have hyF : y ∈ frontier C.carrier := by
      rw [frontier_space_eq_boundaryComplex_space_of_finrank hdim C.complex C.manifold]
      exact ActualCoreComponents.component_subset (boundaryComplex 3 C.complex) j hyj
    have hyWall := d.boundary_trace.subset ⟨hyB, hyF⟩
    have hyc := ActualBoundarySurgery.wall_subset_selected_boundary_component
      C.manifold hdim d c hboundary hyWall
    exact disjoint_left.mp
      (pairwise_disjoint_connectedComponentComplex_space (boundaryComplex 3 C.complex) hjc)
      hyj hyc
  exact ⟨{
    component := c
    disk := D
    parameter := r
    diskPL := hr
    diskInside := hDC
    diskBoundary := hDf
    boundaryInside := hboundary
    essential := hnon
    data := d
    away_root := hSB
    separating := hsep
    nonseparating := hnsep
  }⟩

/-- A caller may use the exact root component chosen by its free-product
support theorem.  All geometric conclusions concern that same index. -/
theorem Cut.selected_geometry {S : Set E} {C : MultiCoreIn U}
    (d : Cut S C) (hdim : Module.finrank ℝ E = 3) (hP : Protected S C)
    (a : ConnectedComponents d.data.cut.space)
    (hSa : S ⊆ (connectedComponentComplex d.data.cut a).space) :
    IsConnected (selectedCore (cutCore C d.data) a).carrier ∧
      (selectedCore (cutCore C d.data) a).carrier ⊆ C.carrier ∧
      Protected S (selectedCore (cutCore C d.data) a) ∧
      cost (selectedCore (cutCore C d.data) a) < cost C ∧
      ∃ V : Set E, IsOpen V ∧ S ⊆ V ∧
        (selectedCore (cutCore C d.data) a).carrier ∩ V = C.carrier ∩ V := by
  obtain ⟨hP', V, hV, hSV, hg⟩ := selected_cut_protected_germ
    C d.data hdim S hP d.away_root a hSa
  exact ⟨selectedCore_connected _ _,
    (selectedCore_subset _ _).trans d.data.cut_in_core, hP',
    selected_cut_cost_strict C d.data hdim d.component d.boundaryInside d.essential a,
    V, hV, hSV, hg⟩

end RauzyN4.RootProtectedInnerCut
