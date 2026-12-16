import RauzyN4.BingActualRimLocalMaps

noncomputable section
open Set Metric Topology
namespace RauzyN4.BingActualRimPatchFamily
open BingRadialSuccessor (E)
open BingClosedCellSuccessor (BoundaryMatching)
open BingSharedFacePhysical (face PhysicalWitness)
open BingMovingFaceMesh (simplex MovingFaces)
open BingMovingFaceEdges (rimEdges)
open BingActualRimLocalMaps (EdgeRealization)
set_option autoImplicit false
set_option Elab.async false

/-- A finite family of genuine relative self-maps on the same physical
face. All common labelled points agree. Diameter payment is attached
to the actual chosen disk for each edge that passes its sample test. -/
structure LocalFamily (H : E ≃ₜ E) (W Perimeter J L : Set E) (φ : E → E)
    (ε δ τ : ℝ) (R : BingMovingFaceMesh.Complex) : Prop where
  finite_edges : (rimEdges R J).Finite
  realization :
    let I := ↥(rimEdges R J)
    ∃ (B : I → Set E) (f : I → E → E),
      (∀ i : I, EdgeRealization W Perimeter (simplex i.val) (B i) φ (f i)) ∧
      (∀ i j : I, EqOn (f i) (f j) (simplex i.val ∩ simplex j.val)) ∧
      (∀ i j : I, EqOn (f i) (f j) (W \ (B i ∪ B j))) ∧
      J = ⋃ i : I, simplex i.val ∧ L = ⋃ i : I, f i '' simplex i.val ∧
      ∀ i : I, (∃ x ∈ simplex i.val, dist (φ x) x + τ/2 < δ) →
        diam (B i) < ε ∧ diam (H.symm '' B i) < ε

theorem actual_rim_patch_family {C : Bool → Set E} {S₀ S T Outer : Set E}
    {m₀ : BoundaryMatching C S₀ S} {m : BoundaryMatching C S T} (p : PhysicalWitness C m₀ m Outer)
    (H : E ≃ₜ E) {ε : ℝ} (he : 0 < ε) :
    ∃ δ > (0 : ℝ), ∀ {τ : ℝ} {R Q : BingMovingFaceMesh.Complex},
      MovingFaces H (face C) (S ∩ face C) (T ∩ face C) (m.boundary false) τ R Q →
      LocalFamily H (face C) (Outer ∩ face C) (S ∩ face C) (T ∩ face C) (m.boundary false) ε δ τ R := by
  classical
  obtain ⟨δ,hd,localMaps⟩ := BingActualRimLocalMaps.actual_rim_local_maps p H he
  refine ⟨δ,hd,?_⟩
  intro τ R Q rows
  let I := ↥(rimEdges R (S ∩ face C))
  let φ := m.boundary false
  let passes (i : I) := ∃ x ∈ simplex i.val, dist (φ x) x + τ/2 < δ
  have entry (i : I) : ∃ (B : Set E) (f : E → E),
      EdgeRealization (face C) (Outer ∩ face C) (simplex i.val) B φ f ∧
      (passes i → diam B < ε ∧ diam (H.symm '' B) < ε) := by
    obtain ⟨ordinary,small⟩ := localMaps rows i.val i.property
    by_cases good : passes i
    · obtain ⟨x,hx,hpay⟩ := good
      obtain ⟨B,f,realized,hb⟩ := small x hx hpay
      exact ⟨B,f,realized,fun _ => hb⟩
    · obtain ⟨B,f,realized⟩ := ordinary
      exact ⟨B,f,realized,fun h => (good h).elim⟩
  choose B f real paid using entry
  let edges := BingMovingFaceEdges.actual_moving_rim_edges p rows
  refine ⟨edges.finite_source,B,f,real,fun i j x hx =>
    ((real i).agrees hx.1).trans ((real j).agrees hx.2).symm,?_,?_,?_,paid⟩
  · intro i j x hx
    exact ((real i).outside_fixed ⟨hx.1,fun h => hx.2 (Or.inl h)⟩).trans
      ((real j).outside_fixed ⟨hx.1,fun h => hx.2 (Or.inr h)⟩).symm
  · simpa only [iUnion_subtype] using edges.source_cover
  · calc
      T ∩ face C = ⋃ i : I, φ '' simplex i.val := by
        simpa only [I,φ,iUnion_subtype] using edges.matched_cover
      _ = ⋃ i : I, f i '' simplex i.val := iUnion_congr (fun i => (real i).agrees.image_eq.symm)

end RauzyN4.BingActualRimPatchFamily
