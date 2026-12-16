import RauzyN4.BingCompactRimPatch
import RauzyN4.BingLocalDiskRealization

noncomputable section
open Set Metric Topology
open DifferentialGeometry.Topology.PiecewiseLinear

namespace RauzyN4.BingActualRimLocalMaps

open BingRadialSuccessor (E)
open BingClosedCellSuccessor (BoundaryMatching)
open BingSharedFacePhysical (face PhysicalWitness)
open BingMovingFaceMesh (simplex MovingFaces)
open BingMovingFaceEdges (rimEdges)
open BingCompactRimPatch (CompactPatch Model D Plane actual_model actual_compact_rim_patches)

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2400000

/-- A single map on the whole face, with its restriction to the common disk.
The fixed perimeter is expressed for every standard chart of that disk. -/
structure EdgeRealization (W P X B : Set E) (φ f : E → E) : Prop where
  patch : CompactPatch W P (X ∪ φ '' X) B
  face_pl : IsPLHomeomorphOn f W W
  disk_pl : IsPLHomeomorphOn f B B
  agrees : EqOn f φ X
  outside_fixed : EqOn f id (W \ B)
  boundary_fixed : ∀ q : (Fin 3 → ℝ) → E, IsPLHomeomorphOn q (stdSimplex ℝ (Fin 3)) B →
    EqOn f id (q '' stdSimplexBoundary 2)

/-- The two diameter bounds control the actual supported map on every point
of the face, including points away from the labelled edge. -/
theorem EdgeRealization.displacement_le {W P X B : Set E} {φ f : E → E}
    (e : EdgeRealization W P X B φ f) (H : E ≃ₜ E) {x : E} (hx : x ∈ W) :
    dist (f x) x ≤ diam B ∧ dist (H.symm x) (H.symm (f x)) ≤ diam (H.symm '' B) := by
  by_cases hB : x ∈ B
  · have hf := e.disk_pl.bijOn.mapsTo hB
    exact ⟨dist_le_diam_of_mem e.patch.compact.isBounded hf hB,
      dist_le_diam_of_mem (e.patch.compact.image H.symm.continuous).isBounded
        (mem_image_of_mem H.symm hB) (mem_image_of_mem H.symm hf)⟩
  · have fix : f x = x := e.outside_fixed ⟨hx,hB⟩
    simp only [fix,dist_self]
    exact ⟨Metric.diam_nonneg,Metric.diam_nonneg⟩

theorem realize_patch {W P X B : Set E} {φ : E → E} (m : Model W P)
    (patch : CompactPatch W P (X ∪ φ '' X) B) (hc : IsCompact (X ∪ φ '' X))
    (hφ : IsPLHomeomorphOn φ W W) (fixed : EqOn φ id P) :
    ∃ f : E → E, EdgeRealization W P X B φ f := by
  obtain ⟨q,hq,inner⟩ := patch.interior_chart
  have xW : X ⊆ W := subset_union_left.trans (inner.trans (sdiff_subset.trans patch.within))
  have bothW : X ∪ φ '' X ⊆ W := inner.trans (sdiff_subset.trans patch.within)
  let A := m.g '' B
  let Y := m.g '' X
  let ψ := m.g ∘ (φ ∘ m.F)
  have hψ : IsPLHomeomorphOn ψ D D := (m.hF.trans hφ).trans m.hg
  have pg (x : E) (hx : x ∈ W) : ψ (m.g x) = m.g (φ x) := by
    change m.g (φ (m.F (m.g x))) = _
    rw [m.left_inv hx]
  have Yim : ψ '' Y = m.g '' (φ '' X) := by
    apply Subset.antisymm
    · rintro _ ⟨_,⟨x,hx,rfl⟩,rfl⟩
      exact ⟨φ x,mem_image_of_mem φ hx,(pg x (xW hx)).symm⟩
    · rintro _ ⟨_,⟨x,hx,rfl⟩,rfl⟩
      exact ⟨m.g x,mem_image_of_mem m.g hx,pg x (xW hx)⟩
  have pairEq : Y ∪ ψ '' Y = m.g '' (X ∪ φ '' X) := by rw [Yim,image_union]
  obtain ⟨disk,interiorPair,insideD⟩ := patch.in_model m
  have hD : IsPLBall 2 D := ⟨_,isPLHomeomorphOn_triangle_coordinate_projection⟩
  have fixedD : EqOn ψ id (frontier D) := by
    intro z hz
    change m.g (φ (m.F z)) = z
    have fz := fixed (m.perimeter.subset (mem_image_of_mem m.F hz))
    change φ (m.F z) = m.F z at fz
    rw [fz]
    exact m.right_inv (hD.isPolyhedron.isClosed.frontier_subset hz)
  have compactPair : IsCompact (Y ∪ ψ '' Y) := pairEq.symm ▸
    hc.image_of_continuousOn (m.hg.isPiecewiseAffineOn.continuousOn.mono bothW)
  have AD : A ⊆ D := insideD.trans interior_subset
  obtain ⟨g,hg,agree,off,stay⟩ := BingLocalDiskRealization.realize_on_common_disk hD disk AD
    compactPair (pairEq.subset.trans interiorPair) hψ fixedD
  have ofD : EqOn g id Dᶜ := off.mono (compl_subset_compl.mpr (interior_subset.trans AD))
  have gD : g '' D = D := by
    simpa only [ofD.image_eq,image_id,compl_compl] using g.image_compl Dᶜ
  have gDpl := hg.restrict hD.isPolyhedron (subset_univ D)
  rw [gD] at gDpl
  have gApl := hg.restrict disk.isPolyhedron (subset_univ A)
  rw [stay] at gApl
  have outB : m.F '' A = B := by
    apply Subset.antisymm
    · rintro _ ⟨_,⟨x,hx,rfl⟩,rfl⟩
      exact (m.left_inv (patch.within hx)).symm ▸ hx
    · intro x hx
      exact ⟨m.g x,mem_image_of_mem m.g hx,m.left_inv (patch.within hx)⟩
  have pF := m.hF.restrict disk.isPolyhedron AD
  rw [outB] at pF
  have pG := m.hg.restrict patch.disk.isPolyhedron patch.within
  let f := m.F ∘ (g ∘ m.g)
  have localfix (x : E) (hx : x ∈ W) (hi : m.g x ∉ interior A) : f x = x := by
    change m.F (g (m.g x)) = x
    have eq : g (m.g x) = m.g x := off hi
    rw [eq,m.left_inv hx]
  refine ⟨f,patch,(m.hg.trans gDpl).trans m.hF,(pG.trans gApl).trans pF,?_,?_,?_⟩
  · intro x hx
    change m.F (g (m.g x)) = φ x
    rw [agree (mem_image_of_mem m.g hx),pg x (xW hx),m.left_inv (hφ.bijOn.mapsTo (xW hx))]
  · intro x hx
    apply localfix x hx.1
    intro hi
    obtain ⟨v,hv,he⟩ := (interior_subset hi : m.g x ∈ A)
    exact hx.2 (m.hg.bijOn.injOn (patch.within hv) hx.1 he ▸ hv)
  · intro q hq x hx
    obtain ⟨u,hu,rfl⟩ := hx
    have qB := hq.bijOn.mapsTo hu.1
    apply localfix _ (patch.within qB)
    exact ((hq.trans pG).image_stdSimplexBoundary_eq_frontier_real_prod.subset
      (mem_image_of_mem (m.g ∘ q) hu)).2

/-- Each closed edge in every refined mesh has a supported PL realization on
the same whole face. The threshold uses the current face and chart before
choosing the mesh, and gives both disk diameter bounds. -/
theorem actual_rim_local_maps {C : Bool → Set E} {S₀ S T Outer : Set E}
    {m₀ : BoundaryMatching C S₀ S} {m₁ : BoundaryMatching C S T}
    (p : PhysicalWitness C m₀ m₁ Outer) (H : E ≃ₜ E) {ε : ℝ} (he : 0 < ε) :
    ∃ δ > (0 : ℝ), ∀ {τ : ℝ} {R Q : BingMovingFaceMesh.Complex},
      MovingFaces H (face C) (S ∩ face C) (T ∩ face C) (m₁.boundary false) τ R Q →
      ∀ s ∈ rimEdges R (S ∩ face C),
        (∃ (B : Set E) (f : E → E),
          EdgeRealization (face C) (Outer ∩ face C) (simplex s) B (m₁.boundary false) f) ∧
        ∀ x ∈ simplex s, dist (m₁.boundary false x) x + τ/2 < δ →
          ∃ (B : Set E) (f : E → E),
            EdgeRealization (face C) (Outer ∩ face C) (simplex s) B (m₁.boundary false) f ∧
            diam B < ε ∧ diam (H.symm '' B) < ε := by
  obtain ⟨m⟩ := actual_model p
  obtain ⟨δ,hd,patches⟩ := actual_compact_rim_patches p H he
  have fixP : EqOn (m₁.boundary false) id (Outer ∩ face C) :=
    fun x hx => m₁.exterior_fixed false ⟨hx.2.1,p.outer_frontier.symm.subset hx.1⟩
  refine ⟨δ,hd,?_⟩
  intro τ R Q rows s hs
  obtain ⟨basic,small⟩ := patches rows s hs
  have hc := ((BingFaceRowEnvelope.row_envelope_bounds rows).compact s hs.1.1).1
  constructor
  · obtain ⟨B,b⟩ := basic
    obtain ⟨f,hf⟩ := realize_patch m b hc p.face_pl fixP
    exact ⟨B,f,hf⟩
  · intro x hx bound
    obtain ⟨B,b,pay,payInv⟩ := small x hx bound
    obtain ⟨f,hf⟩ := realize_patch m b hc p.face_pl fixP
    exact ⟨B,f,hf,pay,payInv⟩

end RauzyN4.BingActualRimLocalMaps
