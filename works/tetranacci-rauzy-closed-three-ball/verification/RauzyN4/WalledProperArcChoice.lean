import RauzyN4.WalledArcBoundary
import RauzyN4.SurfaceBoundaryArcChoice

/-!
Choose the actual late proper arc, both actual late boundary components,
and the fully parameterized three-piece boundary arc internally from
disconnected late boundary.  No path class, embedded arc, or boundary
component is an extra input to the hierarchy step.
-/

noncomputable section
open Set Topology Classical
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear

namespace RauzyN4.WalledProperArcChoice

open WalledSurfaceCobordism

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

local instance : DecidableEq E3 := Classical.decEq _

theorem exists_distinct_components
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces]
    (h : ¬ IsPreconnected K.space) :
    ∃ c₀ : ConnectedComponents K.space, ∃ c₁ : ConnectedComponents K.space, c₁ ≠ c₀ := by
  have hne : K.space.Nonempty := by
    by_contra hn
    apply h
    rw [not_nonempty_iff_eq_empty.mp hn]
    exact isPreconnected_empty
  obtain ⟨x, hx⟩ := hne
  let c₀ : ConnectedComponents K.space := ConnectedComponents.mk ⟨x, hx⟩
  refine ⟨c₀, ?_⟩
  by_contra hn
  have hall : ∀ c : ConnectedComponents K.space, c = c₀ := by
    intro c
    by_contra hc
    exact hn ⟨c, hc⟩
  have heq : K.space = (connectedComponentComplex K c₀).space := by
    apply Subset.antisymm
    · intro y hy
      rw [connectedComponentComplex_space]
      exact ⟨⟨y, hy⟩, hall (ConnectedComponents.mk ⟨y, hy⟩), rfl⟩
    · exact space_mono_of_faces_subset (fun _ hs => hs.1)
  apply h
  rw [heq]
  exact (isConnected_connectedComponentComplex_space K c₀).isPreconnected

structure Data (D : WalledSurfaceCobordism.Data) where
  firstComponent : ConnectedComponents (boundaryComplex 2 D.late).space
  lastComponent : ConnectedComponents (boundaryComplex 2 D.late).space
  distinct : lastComponent ≠ firstComponent
  arc : Set E3
  parameter : ℝ → E3
  embedding : IsPLHomeomorphOn parameter (Icc (0 : ℝ) 1) arc
  subset_late : arc ⊆ D.late.space
  zero_component : parameter 0 ∈
    (connectedComponentComplex (boundaryComplex 2 D.late) firstComponent).space
  one_component : parameter 1 ∈
    (connectedComponentComplex (boundaryComplex 2 D.late) lastComponent).space
  proper : arc ∩ (boundaryComplex 2 D.late).space = {parameter 0, parameter 1}
  proper_parameter : ∀ t ∈ Icc (0 : ℝ) 1,
    parameter t ∈ (boundaryComplex 2 D.late).space ↔ t = 0 ∨ t = 1
  boundaryArc : WalledArcBoundary.Data D arc parameter

theorem exists_actual_choice (D : WalledSurfaceCobordism.Data)
    (h : ¬ IsPreconnected (boundaryComplex 2 D.late).space) : Nonempty (Data D) := by
  letI : Finite D.late.faces := D.finite_late.to_subtype
  letI : Finite (boundaryComplex 2 D.late).faces :=
    (boundaryComplex_faces_finite 2 D.late).to_subtype
  obtain ⟨c₀, c₁, hc₁⟩ := exists_distinct_components (boundaryComplex 2 D.late) h
  obtain ⟨c₂, A, γ, hc₂, hγ, hAL, hγ0, hγ1, hproper, hparam⟩ :=
    SurfaceBoundaryArcChoice.exists_actual_proper_arc D.late D.late_manifold
      D.late_connected c₀ ⟨c₁, hc₁⟩
  obtain ⟨B⟩ := WalledArcBoundary.exists_actual_boundary_arc D hγ hAL hproper
  exact ⟨{
    firstComponent := c₀
    lastComponent := c₂
    distinct := hc₂
    arc := A
    parameter := γ
    embedding := hγ
    subset_late := hAL
    zero_component := hγ0
    one_component := hγ1
    proper := hproper
    proper_parameter := hparam
    boundaryArc := B }⟩

end RauzyN4.WalledProperArcChoice
