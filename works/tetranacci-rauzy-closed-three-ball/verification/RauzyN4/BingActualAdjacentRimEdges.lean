import RauzyN4.BingActualRimPatchFamily
import DifferentialGeometry.Topology.PiecewiseLinear.GeneralPosition

/-! Two genuinely adjacent edges in the old rim, and their common relative
neighborhoods in the actual supporting disks. -/
noncomputable section

open Set Topology
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear

namespace RauzyN4.BingActualAdjacentRimEdges

open BingRadialSuccessor (E)
open BingClosedCellSuccessor (BoundaryMatching)
open BingSharedFacePhysical (face PhysicalWitness)
open BingMovingFaceMesh (MovingFaces simplex)
open BingMovingFaceEdges (rimEdges)
open BingCompactRimPatch (Model)
open BingActualRimLocalMaps (EdgeRealization)

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2500000

/-- The link of a vertex of the restricted old triangulation gives two
distinct edges. As closed simplices they meet exactly at that vertex. -/
theorem adjacent_rim_edges {H : E ≃ₜ E} {W J L : Set E} {φ : E → E}
    {τ : ℝ} {R Q : BingMovingFaceMesh.Complex} (rows : MovingFaces H W J L φ τ R Q)
    (hJ : IsPLSphere 1 J) :
    ∃ (i j : ↥(rimEdges R J)) (x : E),
      i ≠ j ∧ x ∈ i.val ∧ x ∈ j.val ∧ simplex i.val ∩ simplex j.val = {x} := by
  classical
  let K := PiecewiseLinear.restrict R J
  let _ : Finite K.faces :=
    (rows.finite_source.subset (restrict_faces_subset R J)).to_subtype
  have circle : IsPLSphere 1 K.space := rows.source_rim.symm ▸ hJ
  obtain ⟨z,hz⟩ := circle.nonempty
  obtain ⟨s,hs,_⟩ := K.mem_space_iff.mp hz
  obtain ⟨x,hx⟩ := K.nonempty_of_mem_faces hs
  have vertex : ({x} : Finset E) ∈ K.faces :=
    K.down_closed hs (Finset.singleton_subset_iff.mpr hx) (Finset.singleton_nonempty x)
  have manifold : IsCombinatorialManifold 1 K := circle.isCombinatorialManifold (n := 0)
  obtain ⟨a,b,hab,pair⟩ := ((isCombinatorialManifold_one_iff K).mp manifold).2 x vertex
  have incident (y : E) (hy : y ∈ ({a,b} : Set E)) :
      y ≠ x ∧ ({x,y} : Finset E) ∈ K.faces := by
    rw [← pair] at hy
    exact ⟨hy.1,by convert hy.2⟩
  have ha := incident a (by simp)
  have hb := incident b (by simp)
  let i : ↥(rimEdges R J) := ⟨{x,a},ha.2,Finset.card_pair ha.1.symm⟩
  let j : ↥(rimEdges R J) := ⟨{x,b},hb.2,Finset.card_pair hb.1.symm⟩
  have distinct : i ≠ j := by
    intro eq
    have hai : a ∈ i.val := by simp [i]
    rw [eq] at hai
    change a ∈ ({x,b} : Finset E) at hai
    exact (Finset.mem_insert.mp hai).elim ha.1 (fun h => hab (Finset.mem_singleton.mp h))
  have meet : (i.val : Set E) ∩ (j.val : Set E) = {x} := by
    change (({x,a} : Finset E) : Set E) ∩ (({x,b} : Finset E) : Set E) = _
    rw [Finset.coe_pair,Finset.coe_pair]
    ext y
    simp only [Set.mem_inter_iff,Set.mem_insert_iff,Set.mem_singleton_iff]
    constructor
    · rintro ⟨h | h,k | k⟩
      · exact h
      · exact h
      · exact k
      · exact (hab (h.symm.trans k)).elim
    · intro h
      exact ⟨Or.inl h,Or.inl h⟩
  refine ⟨i,j,x,distinct,by simp [i],by simp [j],?_⟩
  change convexHull ℝ (i.val : Set E) ∩ convexHull ℝ (j.val : Set E) = {x}
  rw [R.convexHull_inter_convexHull i.property.1.1 j.property.1.1,meet,convexHull_singleton]

/-- The common vertex of the actual two old rim edges moves to the
new disjoint rim under the same face map that defines the edge labels. -/
theorem actual_adjacent_rim_edges {C : Bool → Set E} {S₀ S T Outer : Set E}
    {m₀ : BoundaryMatching C S₀ S} {m₁ : BoundaryMatching C S T}
    {H : E ≃ₜ E} {τ : ℝ} {R Q : BingMovingFaceMesh.Complex} (p : PhysicalWitness C m₀ m₁ Outer)
    (rows : MovingFaces H (face C) (S ∩ face C) (T ∩ face C) (m₁.boundary false) τ R Q) :
    ∃ (i j : ↥(rimEdges R (S ∩ face C))) (x : E),
      i ≠ j ∧ x ∈ i.val ∧ x ∈ j.val ∧ simplex i.val ∩ simplex j.val = {x} ∧
      x ∈ S ∩ face C ∧ x ≠ m₁.boundary false x := by
  obtain ⟨i,j,x,hij,hxi,hxj,hmeet⟩ := adjacent_rim_edges rows p.source_circle
  have hx : x ∈ S ∩ face C := i.property.1.2 (subset_convexHull ℝ (i.val : Set E) hxi)
  have hy : m₁.boundary false x ∈ T ∩ face C :=
    (p.rim_image false).subset (mem_image_of_mem (m₁.boundary false) hx)
  refine ⟨i,j,x,hij,hxi,hxj,hmeet,hx,?_⟩
  intro eq
  exact Set.disjoint_left.mp p.disjoint_rims hx (eq.symm ▸ hy)

private theorem inter_mem_nhdsWithin_of_chart {W P B₁ B₂ : Set E} (m : Model W P)
    (hb₁ : B₁ ⊆ W) (hb₂ : B₂ ⊆ W) {x : E} (hx : x ∈ W)
    (hint : m.g x ∈ interior (m.g '' B₁) ∩ interior (m.g '' B₂)) :
    B₁ ∩ B₂ ∈ 𝓝[W] x := by
  let V := interior (m.g '' B₁) ∩ interior (m.g '' B₂)
  have op : IsOpen V := isOpen_interior.inter isOpen_interior
  have pre : m.g ⁻¹' V ∈ 𝓝[W] x :=
    (m.hg.isPiecewiseAffineOn.continuousOn x hx).preimage_mem_nhdsWithin (op.mem_nhds hint)
  have sub : (m.g ⁻¹' V) ∩ W ⊆ B₁ ∩ B₂ := by
    rintro y ⟨hy,hyW⟩
    obtain ⟨z₁,hz₁,he₁⟩ := interior_subset hy.1
    obtain ⟨z₂,hz₂,he₂⟩ := interior_subset hy.2
    exact ⟨m.hg.bijOn.injOn (hb₁ hz₁) hyW he₁ ▸ hz₁,
      m.hg.bijOn.injOn (hb₂ hz₂) hyW he₂ ▸ hz₂⟩
  exact Filter.mem_of_superset (Filter.inter_mem pre self_mem_nhdsWithin) sub

/-- The same face chart sees a two-dimensional interior overlap at both
the shared vertex and its prescribed image. This overlap contains
relative open neighborhoods of both physical points in the face. -/
theorem common_face_neighborhood {W P X Y B₁ B₂ : Set E} {φ f₁ f₂ : E → E}
    (m : Model W P) (ei : EdgeRealization W P X B₁ φ f₁)
    (ej : EdgeRealization W P Y B₂ φ f₂) {x : E} (hxi : x ∈ X) (hxj : x ∈ Y) :
    m.g x ∈ interior (m.g '' B₁) ∩ interior (m.g '' B₂) ∧
    m.g (φ x) ∈ interior (m.g '' B₁) ∩ interior (m.g '' B₂) ∧
    B₁ ∩ B₂ ∈ 𝓝[W] x ∧ B₁ ∩ B₂ ∈ 𝓝[W] (φ x) := by
  have hxW : x ∈ W := by
    obtain ⟨q,hq,inner⟩ := ei.patch.interior_chart
    exact ei.patch.within ((inner (Or.inl hxi)).1)
  have hyW : φ x ∈ W := by
    obtain ⟨q,hq,inner⟩ := ei.patch.interior_chart
    exact ei.patch.within ((inner (Or.inr (mem_image_of_mem φ hxi))).1)
  have xinner : m.g x ∈ interior (m.g '' B₁) ∩ interior (m.g '' B₂) :=
    ⟨(ei.patch.in_model m).2.1 (mem_image_of_mem m.g (Or.inl hxi)),
      (ej.patch.in_model m).2.1 (mem_image_of_mem m.g (Or.inl hxj))⟩
  have yinner : m.g (φ x) ∈ interior (m.g '' B₁) ∩ interior (m.g '' B₂) :=
    ⟨(ei.patch.in_model m).2.1 (mem_image_of_mem m.g (Or.inr (mem_image_of_mem φ hxi))),
      (ej.patch.in_model m).2.1 (mem_image_of_mem m.g (Or.inr (mem_image_of_mem φ hxj)))⟩
  exact ⟨xinner,yinner,
    inter_mem_nhdsWithin_of_chart m ei.patch.within ej.patch.within hxW xinner,
    inter_mem_nhdsWithin_of_chart m ei.patch.within ej.patch.within hyW yinner⟩

end RauzyN4.BingActualAdjacentRimEdges
