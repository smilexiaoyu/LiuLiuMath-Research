import RauzyN4.ActualCutRootEpi
import RauzyN4.ActualCutNonsphericalBoundary
import RauzyN4.FinitePLTrivialGroupBoundary
import RauzyN4.RootProtectedInnerCut

/-! An incompressible boundary component whose actual inclusion is
surjective generates an inward-incompressible compact carrier.  The
proof uses the SAME raw essential disk, its actual cut components and
the actual restoring-handle groups.  No sphere filling or product
recognition is used. -/

noncomputable section
open Set Topology Classical
open scoped ContinuousMap
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear

namespace RauzyN4.RootEpiInnerIncompressible

open MixedCoreGoal RelativeInnerCoreGoal
set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {U : Set E}

theorem innerIncompressible_of_protected_root_surjective
    (hdim : Module.finrank ℝ E = 3)
    (S : Set E) (C : MultiCoreIn U) (hC : IsConnected C.carrier)
    (hP : Protected S C) (hSC : S ⊆ C.carrier) (b : S)
    (hs : Function.Surjective
      (FundamentalGroup.map (ContinuousMap.inclusion hSC) b)) :
    InnerIncompressible C := by
  classical
  by_contra hnot
  obtain ⟨d⟩ := RootProtectedInnerCut.exists_cut hdim S C hC hP hnot
  have hS : IsConnected S := by
    obtain ⟨j, hj, _⟩ := hP
    exact hj ▸ isConnected_connectedComponentComplex_space (boundaryComplex 3 C.complex) j
  obtain ⟨hsep, c₀, c₁, hne, hSc₀, b₁, htriv⟩ :=
    ActualCutRootEpi.exists_trivial_other_component_of_root_surjective
      hC d.data S hS hSC d.away_root b hs
  letI : Finite d.data.cut.faces := d.data.finite_faces.to_subtype
  letI : Finite (connectedComponentComplex d.data.cut c₁).faces :=
    (connectedComponentComplex_faces_finite d.data.cut c₁).to_subtype
  letI : Subsingleton
      (FundamentalGroup (connectedComponentComplex d.data.cut c₁).space b₁) := htriv
  obtain ⟨a, ha⟩ :=
    ActualCutNonsphericalBoundary.exists_nonspherical_boundary_of_disconnected_cut
      C.manifold hdim hC d.data d.component d.boundaryInside d.essential hsep c₁
  exact ha (FinitePLTrivialGroupBoundary.boundary_isPLSphere_of_one_trivial_group
    (connectedComponentComplex d.data.cut c₁) (d.data.manifold.connectedComponentComplex c₁)
    hdim (isConnected_connectedComponentComplex_space d.data.cut c₁) b₁ a)

/-- A convenient actual-boundary form.  Its sole group hypothesis is
the already proved isomorphism for one boundary component. -/
theorem innerIncompressible_of_boundary_bijective
    (hdim : Module.finrank ℝ E = 3) (C : MultiCoreIn U)
    (hC : IsConnected C.carrier)
    (j : ConnectedComponents (boundaryComplex 3 C.complex).space)
    (hj : ∀ b : (connectedComponentComplex (boundaryComplex 3 C.complex) j).space,
      Function.Bijective (FundamentalGroup.map
        (EssentialDiskGoal.boundaryComponentInclusion C.complex j) b)) :
    InnerIncompressible C := by
  let S := (connectedComponentComplex (boundaryComplex 3 C.complex) j).space
  have hSC : S ⊆ C.carrier :=
    (ActualCoreComponents.component_subset _ j).trans (boundaryComplex_space_subset 3 C.complex)
  obtain ⟨b, hb⟩ := (isConnected_connectedComponentComplex_space
    (boundaryComplex 3 C.complex) j).nonempty
  exact innerIncompressible_of_protected_root_surjective hdim S C hC
    ⟨j, rfl, fun x => (hj x).1⟩ hSC ⟨b, hb⟩ (hj ⟨b, hb⟩).2

end RauzyN4.RootEpiInnerIncompressible
