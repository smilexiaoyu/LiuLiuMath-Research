import RauzyN4.BingActualSharedFace
import RauzyN4.BingActualFaceVertexCost

/-! Uniform control in the initial chart on the fixed tile. The two finite
vertex tests use the actual second advance and its conjugate by the first. -/

noncomputable section
open Set Metric Filter Topology
open DifferentialGeometry.Topology.PiecewiseLinear

namespace RauzyN4.BingInitialFaceModulus

open BingRadialSuccessor (E)
open BingInheritedChart (Chart Candidate)
open BingClosedCellSuccessor (BoundaryMatching)
open BingSharedFacePhysical (face)
open BingSharedFaceCandidates (rimRoot firstBudget)
open BingActualSharedFace (LinkedFace)
open BingActualFaceVertexCost (face_vertex_cost_of_piecewiseAffine)
open BingActualFixedWordThreeColor R148ActualEuclideanBoundarySphere

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1500000

private def ControlsOn (h : E ≃ₜ E) (D : Set E) (δ ε : ℝ) : Prop :=
  0 < δ ∧ ∀ x ∈ D, ∀ y ∈ D, dist x y < δ → dist (h x) (h y) < ε

private theorem exists_radius (h : E ≃ₜ E) {D : Set E} (hc : IsCompact D) {ε : ℝ} (he : 0 < ε) :
    ∃ δ : ℝ, ControlsOn h D δ ε :=
  Metric.uniformContinuousOn_iff.mp (hc.uniformContinuousOn_of_continuous h.continuous.continuousOn) ε he

private def radius (h : E ≃ₜ E) {D : Set E} (hc : IsCompact D) (ε : ℝ) : ℝ :=
  if he : 0 < ε then (exists_radius h hc he).choose else 1

private theorem radius_spec (h : E ≃ₜ E) {D : Set E} (hc : IsCompact D) {ε : ℝ} (he : 0 < ε) :
    ControlsOn h D (radius h hc ε) ε := by
  rw [radius,dif_pos he]
  exact (exists_radius h hc he).choose_spec

def inverseRadius (H₀ : E ≃ₜ E) (ε : ℝ) : ℝ :=
  radius H₀.symm euclideanTile_isCompact ε

theorem inverseRadius_spec (H₀ : E ≃ₜ E) {ε : ℝ} (he : 0 < ε) :
    0 < inverseRadius H₀ ε ∧ ∀ x ∈ euclideanTile, ∀ y ∈ euclideanTile,
      dist x y < inverseRadius H₀ ε → dist (H₀.symm x) (H₀.symm y) < ε :=
  radius_spec H₀.symm euclideanTile_isCompact he

def forwardRadius (H₀ : E ≃ₜ E) (ε : ℝ) : ℝ :=
  radius H₀ (euclideanTile_isCompact.image H₀.symm.continuous) ε

theorem forwardRadius_spec (H₀ : E ≃ₜ E) {ε : ℝ} (he : 0 < ε) :
    0 < forwardRadius H₀ ε ∧ ∀ x ∈ H₀.symm '' euclideanTile, ∀ y ∈ H₀.symm '' euclideanTile,
      dist x y < forwardRadius H₀ ε → dist (H₀ x) (H₀ y) < ε :=
  radius_spec H₀ (euclideanTile_isCompact.image H₀.symm.continuous) he

def transition (H K : E ≃ₜ E) : E ≃ₜ E := H.symm.trans K

def conjugated (H₀ H₁ H₂ : E ≃ₜ E) : E ≃ₜ E :=
  ((transition H₀ H₁).trans (transition H₁ H₂)).trans (transition H₀ H₁).symm

theorem inverse_at_first_image (H₀ H₁ H₂ : E ≃ₜ E) (x : E) :
    dist (H₁.symm (transition H₀ H₁ x)) (H₁.symm (transition H₁ H₂ (transition H₀ H₁ x))) =
    dist (H₀.symm x) (H₀.symm (conjugated H₀ H₁ H₂ x)) := by
  have e₁ : H₁.symm (transition H₀ H₁ x) = H₀.symm x := H₁.symm_apply_apply _
  have e₂ : H₀.symm (conjugated H₀ H₁ H₂ x) =
      H₁.symm (transition H₁ H₂ (transition H₀ H₁ x)) := H₀.symm_apply_apply _
  rw [e₁,e₂]

theorem inverse_at_second_image (H₀ H₁ H₂ : E ≃ₜ E) (x : E) :
    dist (H₂.symm (transition H₁ H₂ (transition H₀ H₁ x)))
      (H₁.symm (transition H₁ H₂ (transition H₀ H₁ x))) =
    dist (H₀.symm x) (H₀.symm (conjugated H₀ H₁ H₂ x)) := by
  have e : H₂.symm (transition H₁ H₂ (transition H₀ H₁ x)) =
      H₁.symm (transition H₀ H₁ x) := H₂.symm_apply_apply _
  rw [e]
  exact inverse_at_first_image H₀ H₁ H₂ x

/-- Both triangulations have the whole physical face as their space. -/
structure InitialVertexTest (H₀ H₁ H₂ : E ≃ₜ E) (W : Set E) : Prop where
  first_pl : IsPLHomeomorphOn (transition H₀ H₁) W W
  second_pl : IsPLHomeomorphOn (transition H₁ H₂) W W
  conjugate_pl : IsPLHomeomorphOn (conjugated H₀ H₁ H₂) W W
  inverse_from_conjugate : ∀ ε > (0 : ℝ),
    (∀ x ∈ W, dist (conjugated H₀ H₁ H₂ x) x < inverseRadius H₀ ε) →
    ∀ y ∈ W, dist (H₂.symm y) (H₁.symm y) < ε
  conjugate_from_inverse : ∀ ε > (0 : ℝ),
    (∀ y ∈ W, dist (H₂.symm y) (H₁.symm y) < forwardRadius H₀ ε) →
    ∀ x ∈ W, dist (conjugated H₀ H₁ H₂ x) x < ε
  finite_tests : ∃ K L : Geometry.SimplicialComplex ℝ E,
    K.faces.Finite ∧ L.faces.Finite ∧ K.vertices.Finite ∧ L.vertices.Finite ∧
    K.space = W ∧ L.space = W ∧
    (∀ ε : ℝ, (∀ x ∈ W, dist (transition H₁ H₂ x) x < ε) ↔
      (∀ v ∈ K.vertices, dist (transition H₁ H₂ v) v < ε)) ∧
    (∀ δ : ℝ, (∀ x ∈ W, dist (conjugated H₀ H₁ H₂ x) x < δ) ↔
      (∀ v ∈ L.vertices, dist (conjugated H₀ H₁ H₂ v) v < δ)) ∧
    ∀ ε > (0 : ℝ), (∀ v ∈ K.vertices, dist (transition H₁ H₂ v) v < ε) →
      (∀ v ∈ L.vertices, dist (conjugated H₀ H₁ H₂ v) v < inverseRadius H₀ ε) →
      (∀ y ∈ W, dist (H₂ (H₁.symm y)) (H₁ (H₁.symm y)) < ε) ∧
      (∀ y ∈ W, dist (H₂.symm y) (H₁.symm y) < ε)

theorem initial_vertex_test {H₀ H₁ H₂ : E ≃ₜ E} {W : Set E}
    (hW : IsPolyhedron W) (hne : W.Nonempty) (inside : W ⊆ euclideanTile)
    (hu : IsPLHomeomorphOn (transition H₀ H₁) W W)
    (hg : IsPLHomeomorphOn (transition H₁ H₂) W W) : InitialVertexTest H₀ H₁ H₂ W := by
  have hp : IsPLHomeomorphOn (conjugated H₀ H₁ H₂) W W :=
    (hu.trans hg).trans hu.homeomorph_symm
  have inverseBound (ε : ℝ) (he : 0 < ε)
      (bound : ∀ x ∈ W, dist (conjugated H₀ H₁ H₂ x) x < inverseRadius H₀ ε) :
      ∀ y ∈ W, dist (H₂.symm y) (H₁.symm y) < ε := by
    intro y hy
    obtain ⟨z,hz,rfl⟩ := hg.image_eq.symm.subset hy
    obtain ⟨x,hx,rfl⟩ := hu.image_eq.symm.subset hz
    rw [inverse_at_second_image]
    exact (inverseRadius_spec H₀ he).2 x (inside hx) _ (inside (hp.1.mapsTo hx))
      ((dist_comm _ _).trans_lt (bound x hx))
  have forwardBound (ε : ℝ) (he : 0 < ε)
      (bound : ∀ y ∈ W, dist (H₂.symm y) (H₁.symm y) < forwardRadius H₀ ε)
      (x : E) (hx : x ∈ W) : dist (conjugated H₀ H₁ H₂ x) x < ε := by
    have b := bound _ (hg.1.mapsTo (hu.1.mapsTo hx))
    rw [inverse_at_second_image] at b
    have d := (forwardRadius_spec H₀ he).2 _ (mem_image_of_mem H₀.symm (inside hx)) _
      (mem_image_of_mem H₀.symm (inside (hp.1.mapsTo hx))) b
    simp only [Homeomorph.apply_symm_apply] at d
    exact (dist_comm _ _).trans_lt d
  refine ⟨hu,hg,hp,inverseBound,forwardBound,?_⟩
  obtain ⟨K,kf,kv,ks,_,_,tk⟩ :=
    (face_vertex_cost_of_piecewiseAffine hW hne hg.isPiecewiseAffineOn).subdivision
  obtain ⟨L,lf,lv,ls,_,_,tl⟩ :=
    (face_vertex_cost_of_piecewiseAffine hW hne hp.isPiecewiseAffineOn).subdivision
  refine ⟨K,L,kf,lf,kv,lv,ks,ls,tk,tl,?_⟩
  intro ε he physical conjugate
  refine ⟨?_,inverseBound ε he ((tl _).2 conjugate)⟩
  intro y hy
  rw [H₁.apply_symm_apply]
  exact (tk ε).2 physical y hy

theorem linked_initial_vertex_test {T : ℕ → Set E} {H₀ : Chart (T 0)} {C : Bool → Set E}
    {c₀ : Candidate (rimRoot T H₀ C) (firstBudget H₀.map) euclideanInsideᶜ}
    {m₀ : BoundaryMatching C (T 0) (T c₀.next.index)} {l outer : ℕ}
    {m₁ : BoundaryMatching C (T c₀.next.index) (T l)}
    {c₁ : Candidate c₀.next (firstBudget H₀.map) euclideanInsideᶜ}
    (link : LinkedFace H₀ C c₀ m₀ m₁ c₁ outer) :
    InitialVertexTest H₀.map c₀.next.chart.map c₁.next.chart.map (face C) := by
  have sub : face C ⊆ frontier (C false) :=
    BingClosedCellSuccessor.shared_subset_frontier m₀ (by decide : false ≠ true)
  have hsub : euclideanInside ⊆ euclideanTile := by
    rw [euclideanInside_eq_interior]
    exact interior_subset
  have r := (m₀.boundary_pl false).restrict link.physical.face_disk.isPolyhedron sub
  have eqF : m₀.boundary false '' face C = face C := m₀.face_image false true (by decide)
  rw [eqF] at r
  apply initial_vertex_test link.physical.face_disk.isPolyhedron link.physical.face_disk.nonempty
    (fun x hx => hsub (link.physical.cell_inside false hx.1))
  · exact r.congr (fun x hx => link.first_face x hx)
  · exact link.physical.face_pl.congr (fun x hx => link.second_face x hx)

/-- The same initial chart controls a family of physical faces and later advances. -/
theorem uniform_inverse_iff_conjugate {ι : Type*} {f : Filter ι} (H₀ : E ≃ₜ E)
    {H₁ H₂ : ι → E ≃ₜ E} {W : ι → Set E}
    (cert : ∀ n, InitialVertexTest H₀ (H₁ n) (H₂ n) (W n)) :
    (∀ ε > (0 : ℝ), ∀ᶠ n in f, ∀ x ∈ W n, dist (conjugated H₀ (H₁ n) (H₂ n) x) x < ε) ↔
    (∀ ε > (0 : ℝ), ∀ᶠ n in f, ∀ y ∈ W n, dist ((H₂ n).symm y) ((H₁ n).symm y) < ε) := by
  constructor
  · intro h ε he
    exact (h _ (inverseRadius_spec H₀ he).1).mono fun n hn =>
      (cert n).inverse_from_conjugate ε he hn
  · intro h ε he
    exact (h _ (forwardRadius_spec H₀ he).1).mono fun n hn =>
      (cert n).conjugate_from_inverse ε he hn

end RauzyN4.BingInitialFaceModulus
