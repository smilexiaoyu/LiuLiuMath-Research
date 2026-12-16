import RauzyN4.R148InstantiatedMacroCells
import RauzyN4.BingFrameGeometryFromIntrinsicCells
import RauzyN4.R148AmbientMacroStages

/-! The initial ambient PL realization is now an actual constant.  Its
individual cells and both complete-label facts are the literal original
finite-model producers.  No geometric record is supplied to this file. -/
noncomputable section
open Set Topology
open DifferentialGeometry.Topology.PiecewiseLinear

namespace RauzyN4.BingActualInitialPLRealization

open R148ActualSphereCompactification R148LiteralFrameRealization
open R148AmbientMacroCover R148AmbientMacroStages BingLiteralPLFrameRealization

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000

theorem source_cells : IndividualCells 3 :=
  R148InstantiatedMacroCells.individual_cells false

theorem target_cells : IndividualCells 4 :=
  R148InstantiatedMacroCells.individual_cells true

def sourceGeometry : FrameGeometry 3 :=
  BingFrameGeometryFromIntrinsicCells.frameGeometry 3
    (R148ActualLabelBinding.occurs false) (R148ActualLabelBinding.sameRank false) source_cells

def targetGeometry : FrameGeometry 4 :=
  BingFrameGeometryFromIntrinsicCells.frameGeometry 4
    (R148ActualLabelBinding.occurs true) (R148ActualLabelBinding.sameRank true) target_cells

theorem exists_physical_initial :
    ∃ g : PhysicalSpace ≃ₜ PhysicalSpace, IsPLHomeomorphOn g univ univ ∧
      (∀ x, physicalName 4 (g x) = physicalName 3 x) ∧
      (∀ L : Set R148LiteralMacroVertexOracle.Address,
        g '' physicalCommon 3 L = physicalCommon 4 L) ∧
      ∀ s : R148LiteralMacroVertexOracle.Address,
        g '' physicalBody 3 s = physicalBody 4 s :=
  exists_initial_pl_realization sourceGeometry targetGeometry source_cells target_cells

def physicalInitial : PhysicalSpace ≃ₜ PhysicalSpace := exists_physical_initial.choose

theorem physicalInitial_isPL : IsPLHomeomorphOn physicalInitial univ univ :=
  exists_physical_initial.choose_spec.1

theorem physicalInitial_name (x : PhysicalSpace) :
    physicalName 4 (physicalInitial x) = physicalName 3 x :=
  exists_physical_initial.choose_spec.2.1 x

theorem physicalInitial_common (L : Set R148LiteralMacroVertexOracle.Address) :
    physicalInitial '' physicalCommon 3 L = physicalCommon 4 L :=
  exists_physical_initial.choose_spec.2.2.1 L

theorem physicalInitial_bodies (s : R148LiteralMacroVertexOracle.Address) :
    physicalInitial '' physicalBody 3 s = physicalBody 4 s :=
  exists_physical_initial.choose_spec.2.2.2 s

theorem physicalInitial_inverse_isPL : IsPLHomeomorphOn physicalInitial.symm univ univ :=
  BingLocallyFinitePLCellExtension.pl_inverse physicalInitial_isPL

theorem physicalInitial_iterate_isPL (n : ℕ) :
    IsPLHomeomorphOn (physicalInitial^[n]) univ univ :=
  BingLocallyFinitePLCellExtension.pl_iterate physicalInitial_isPL n

theorem physicalInitial_inverse_iterate_isPL (n : ℕ) :
    IsPLHomeomorphOn (physicalInitial.symm^[n]) univ univ :=
  BingLocallyFinitePLCellExtension.pl_iterate physicalInitial_inverse_isPL n

/-- The same actual map in the literal stable-plane ambient space. -/
def ambientInitial : Ambient :=
  planeEuclideanHomeomorph.trans (physicalInitial.trans planeEuclideanHomeomorph.symm)

theorem ambientInitial_chart (x : stablePlane) :
    planeEuclideanHomeomorph (ambientInitial x) =
      physicalInitial (planeEuclideanHomeomorph x) :=
  planeEuclideanHomeomorph.apply_symm_apply _

theorem ambientInitial_physical (x : PhysicalSpace) :
    planeEuclideanHomeomorph (ambientInitial (planeEuclideanHomeomorph.symm x)) =
      physicalInitial x := by
  rw [ambientInitial_chart,planeEuclideanHomeomorph.apply_symm_apply]

/-- Every original address is advanced from its whole stage-three body to
its whole stage-four body; invalid addresses are included literally. -/
theorem ambientInitial_advances : Advances ambientInitial := by
  intro s
  ext y
  constructor
  · rintro ⟨x,hx,rfl⟩
    have hxE : planeEuclideanHomeomorph x ∈ physicalBody 3 s := by
      change planeEuclideanHomeomorph.symm (planeEuclideanHomeomorph x) ∈ body 3 s
      rwa [planeEuclideanHomeomorph.symm_apply_apply]
    exact (physicalInitial_bodies s).subset ⟨planeEuclideanHomeomorph x,hxE,rfl⟩
  · intro hy
    have hyE : planeEuclideanHomeomorph y ∈ physicalBody 4 s := by
      change planeEuclideanHomeomorph.symm (planeEuclideanHomeomorph y) ∈ body 4 s
      rwa [planeEuclideanHomeomorph.symm_apply_apply]
    obtain ⟨x,hx,he⟩ := (physicalInitial_bodies s).symm.subset hyE
    refine ⟨planeEuclideanHomeomorph.symm x,hx,?_⟩
    change planeEuclideanHomeomorph.symm (physicalInitial
      (planeEuclideanHomeomorph (planeEuclideanHomeomorph.symm x))) = y
    rw [planeEuclideanHomeomorph.apply_symm_apply,he,planeEuclideanHomeomorph.symm_apply_apply]

end RauzyN4.BingActualInitialPLRealization
