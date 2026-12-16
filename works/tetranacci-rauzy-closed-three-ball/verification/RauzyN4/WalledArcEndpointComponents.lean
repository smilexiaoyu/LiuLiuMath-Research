import RauzyN4.WalledArcDiskMarking

/-!
The whole actual wall transports boundary components.  In particular,
late endpoints on distinct components force the two specified early
endpoints to lie on distinct actual component complexes.  This pays
the component hypothesis for the early proper-arc cut.
-/

noncomputable section
open Set Topology Classical
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear

namespace RauzyN4.WalledArcEndpointComponents

open WalledSurfaceCobordism

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000

local instance : DecidableEq E3 := Classical.decEq _

/-- The original late component labels remain inputs; the corresponding
early component labels and their inequality are constructed internally.
Only the actual full-wall homeomorphism and its specified endpoints
are used. -/
theorem exists_actual_early_components
    (D : WalledSurfaceCobordism.Data) {A : Set E3} {γ : ℝ → E3}
    (B : WalledArcBoundary.Data D A γ)
    (c₀ c₁ : ConnectedComponents (boundaryComplex 2 D.late).space)
    (hc : c₁ ≠ c₀)
    (hγ₀ : γ 0 ∈ (connectedComponentComplex (boundaryComplex 2 D.late) c₀).space)
    (hγ₁ : γ 1 ∈ (connectedComponentComplex (boundaryComplex 2 D.late) c₁).space) :
    ∃ d₀ d₁ : ConnectedComponents (boundaryComplex 2 D.early).space,
      d₁ ≠ d₀ ∧
      B.a ∈ (connectedComponentComplex (boundaryComplex 2 D.early) d₀).space ∧
      B.b ∈ (connectedComponentComplex (boundaryComplex 2 D.early) d₁).space := by
  letI : Finite D.early.faces := D.finite_early.to_subtype
  letI : Finite D.late.faces := D.finite_late.to_subtype
  let BE := boundaryComplex 2 D.early
  let BL := boundaryComplex 2 D.late
  letI : Finite BE.faces := (boundaryComplex_faces_finite 2 D.early).to_subtype
  letI : Finite BL.faces := (boundaryComplex_faces_finite 2 D.late).to_subtype
  let a : BE.space := ⟨B.a, B.a_boundary⟩
  let b : BE.space := ⟨B.b, B.b_boundary⟩
  let d₀ : ConnectedComponents BE.space := ConnectedComponents.mk a
  let d₁ : ConnectedComponents BE.space := ConnectedComponents.mk b
  have ha : B.a ∈ (connectedComponentComplex BE d₀).space := by
    rw [connectedComponentComplex_space]
    exact ⟨a, rfl, rfl⟩
  have hb : B.b ∈ (connectedComponentComplex BE d₁).space := by
    rw [connectedComponentComplex_space]
    exact ⟨b, rfl, rfl⟩
  refine ⟨d₀, d₁, ?_, ha, hb⟩
  intro he
  have hb₀ : B.b ∈ (connectedComponentComplex BE d₀).space := he ▸ hb
  have hsub : (connectedComponentComplex BE d₀).space ⊆ BE.space :=
    space_mono_of_faces_subset (fun _ hs => hs.1)
  let w : E3 → E3 := fun x => D.wall (x, 1)
  let F : Set E3 := w '' (connectedComponentComplex BE d₀).space
  have hF : IsConnected F :=
    (isConnected_connectedComponentComplex_space BE d₀).image w
      (D.top_wall_parameter.isPiecewiseAffineOn.continuousOn.mono hsub)
  have hFB : F ⊆ BL.space := by
    rintro x ⟨y, hy, rfl⟩
    exact D.top_wall_parameter.bijOn.mapsTo (hsub hy)
  have h₀F : γ 0 ∈ F := ⟨B.a, ha, B.a_top⟩
  have h₁F : γ 1 ∈ F := ⟨B.b, hb₀, B.b_top⟩
  have hFc₀ : F ⊆ (connectedComponentComplex BL c₀).space := by
    rw [connectedComponentComplex_space_eq_connectedComponentIn BL c₀ hγ₀]
    exact hF.isPreconnected.subset_connectedComponentIn h₀F hFB
  exact disjoint_left.mp (pairwise_disjoint_connectedComponentComplex_space BL hc)
    hγ₁ (hFc₀ h₁F)

end RauzyN4.WalledArcEndpointComponents
