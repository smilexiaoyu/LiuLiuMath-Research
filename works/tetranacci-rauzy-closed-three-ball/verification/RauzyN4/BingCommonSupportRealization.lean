import RauzyN4.BingActualRimLocalMaps
import Mathlib.Topology.Connected.Clopen

noncomputable section
open Set Metric Topology
open DifferentialGeometry.Topology.PiecewiseLinear

namespace RauzyN4.BingCommonSupportRealization

open BingRadialSuccessor (E)
open BingCompactRimPatch (CompactPatch Model)
open BingActualRimLocalMaps (EdgeRealization)
open BingClosedCellSuccessor (BoundaryMatching)
open BingSharedFacePhysical (face PhysicalWitness)

set_option autoImplicit false
set_option Elab.async false

private theorem carried {W P K B : Set E} (b : CompactPatch W P K B) : K ⊆ B := by
  obtain ⟨q,hq,inner⟩ := b.interior_chart
  exact inner.trans sdiff_subset

private theorem narrow {W P X Y B : Set E} (p : CompactPatch W P Y B) (h : X ⊆ Y) :
    CompactPatch W P X B := by
  obtain ⟨q,hq,within⟩ := p.interior_chart
  exact {p with interior_chart := ⟨q,hq,h.trans within⟩}

/-- A map supported on A also preserves each larger labelled disk B. Its
whole intrinsic perimeter is fixed when A lies in its intrinsic interior. -/
theorem extend_support {W P X Y A B : Set E} {φ f : E → E}
    (m : Model W P) (e : EdgeRealization W P Y A φ f)
    (outer : CompactPatch W P A B) (sub : X ⊆ Y) :
    EdgeRealization W P X B φ f := by
  have inA : X ∪ φ '' X ⊆ A :=
    (union_subset_union sub (image_mono sub)).trans (carried e.patch)
  have AB := carried outer
  have stay : f '' B = B := by
    apply Subset.antisymm
    · rintro _ ⟨x,hx,rfl⟩
      by_cases ha : x ∈ A
      · exact AB (e.disk_pl.bijOn.mapsTo ha)
      · have eq : f x = x := e.outside_fixed ⟨outer.within hx,ha⟩
        rwa [eq]
    · intro y hy
      by_cases ha : y ∈ A
      · obtain ⟨x,hx,hxy⟩ := e.disk_pl.bijOn.surjOn ha
        exact ⟨x,AB hx,hxy⟩
      · exact ⟨y,hy,e.outside_fixed ⟨outer.within hy,ha⟩⟩
  have res := e.face_pl.restrict outer.disk.isPolyhedron outer.within
  rw [stay] at res
  refine ⟨narrow outer inA,e.face_pl,res,e.agrees.mono sub,?_,?_⟩
  · intro x hx
    exact e.outside_fixed ⟨hx.1,fun ha => hx.2 (AB ha)⟩
  · intro q hq x hx
    have xB : x ∈ B := by
      obtain ⟨v,hv,rfl⟩ := hx
      exact hq.bijOn.mapsTo hv.1
    apply e.outside_fixed
    refine ⟨outer.within xB,?_⟩
    intro ha
    have inB := (outer.in_model m).2.1 (mem_image_of_mem m.g ha)
    have cut := m.hg.restrict outer.disk.isPolyhedron outer.within
    have fr := (hq.trans cut).image_stdSimplexBoundary_eq_frontier_real_prod
    have on : m.g x ∈ frontier (m.g '' B) := by
      obtain ⟨v,hv,rfl⟩ := hx
      exact fr.subset (mem_image_of_mem (m.g ∘ q) hv)
    exact on.2 inB

/-- Restrictions to the two supports are bijections on their entire
overlap. In particular the two restricted inverses agree there. -/
theorem overlap_restrictions {W B₀ B₁ : Set E} {f : E → E}
    (whole : IsPLHomeomorphOn f W W) (h₀ : IsPLHomeomorphOn f B₀ B₀)
    (h₁ : IsPLHomeomorphOn f B₁ B₁) (b₀ : B₀ ⊆ W) (b₁ : B₁ ⊆ W)
    (poly : IsPolyhedron (B₀ ∩ B₁)) :
    IsPLHomeomorphOn f (B₀ ∩ B₁) (B₀ ∩ B₁) ∧ f '' (B₀ ∩ B₁) = B₀ ∩ B₁ ∧
      EqOn (Function.invFunOn f B₀) (Function.invFunOn f B₁) (B₀ ∩ B₁) := by
  have same (y : E) (hy : y ∈ B₀ ∩ B₁) :
      Function.invFunOn f B₀ y = Function.invFunOn f B₁ y := by
    apply whole.bijOn.injOn (b₀ (h₀.symm.bijOn.mapsTo hy.1)) (b₁ (h₁.symm.bijOn.mapsTo hy.2))
    exact (h₀.bijOn.invOn_invFunOn.2 hy.1).trans (h₁.bijOn.invOn_invFunOn.2 hy.2).symm
  have onto : f '' (B₀ ∩ B₁) = B₀ ∩ B₁ := by
    apply Subset.antisymm
    · rintro _ ⟨x,hx,rfl⟩
      exact ⟨h₀.bijOn.mapsTo hx.1,h₁.bijOn.mapsTo hx.2⟩
    · intro y hy
      refine ⟨_,⟨h₀.symm.bijOn.mapsTo hy.1,?_⟩,h₀.bijOn.invOn_invFunOn.2 hy.1⟩
      rw [same y hy]
      exact h₁.symm.bijOn.mapsTo hy.2
  have cell := whole.restrict poly (inter_subset_left.trans b₀)
  rw [onto] at cell
  exact ⟨cell,onto,fun y hy => same y hy⟩

/-- The physical update is applied once. The inverse displacement is
evaluated at the actual preimage of y, in the inherited chart H. -/
theorem one_update_cost {W P X B : Set E} {φ f : E → E}
    (e : EdgeRealization W P X B φ f) (H : E ≃ₜ E) :
    (∀ x ∈ W, dist (f x) x ≤ diam B) ∧
      (∀ y ∈ W, dist (H.symm (Function.invFunOn f W y)) (H.symm y) ≤ diam (H.symm '' B)) := by
  refine ⟨fun x hx => (e.displacement_le H hx).1,?_⟩
  intro y hy
  have pre := e.face_pl.symm.bijOn.mapsTo hy
  have bound := (e.displacement_le H pre).2
  rwa [e.face_pl.bijOn.invOn_invFunOn.2 hy] at bound

/-- If a fixed-perimeter patch sends its entire old trace to the
disjoint new circle, it must contain the entire connected old circle. -/
theorem entire_trace_forces_entire_rim {C : Bool → Set E} {S₀ S T Outer : Set E}
    {m₀ : BoundaryMatching C S₀ S} {m₁ : BoundaryMatching C S T}
    (p : PhysicalWitness C m₀ m₁ Outer) {X B : Set E} {f : E → E}
    (e : EdgeRealization (face C) (Outer ∩ face C) X B (m₁.boundary false) f)
    (hit : ((S ∩ face C) ∩ B).Nonempty)
    (trace : MapsTo f ((S ∩ face C) ∩ B) (T ∩ face C)) :
    S ∩ face C ⊆ B := by
  let J := S ∩ face C
  let L := T ∩ face C
  have conn := p.source_circle.isConnected.isPreconnected.image f
    (e.face_pl.isPiecewiseAffineOn.continuousOn.mono inter_subset_right)
  have cover : f '' J ⊆ J ∪ L := by
    rintro _ ⟨x,hx,rfl⟩
    by_cases hb : x ∈ B
    · exact Or.inr (trace ⟨hx,hb⟩)
    · have fixed : f x = x := e.outside_fixed ⟨hx.2,hb⟩
      exact Or.inl (fixed.symm ▸ hx)
  have sep : f '' J ∩ (J ∩ L) = ∅ := by rw [p.disjoint_rims.inter_eq,inter_empty]
  have sides := isPreconnected_iff_subset_of_disjoint_closed.mp conn J L
    p.source_circle.isPolyhedron.isClosed p.target_circle.isPolyhedron.isClosed cover sep
  have finalSide : f '' J ⊆ L := sides.resolve_left (by
    intro old
    obtain ⟨z,hz⟩ := hit
    exact Set.disjoint_left.mp p.disjoint_rims (old (mem_image_of_mem f hz.1)) (trace hz))
  intro x hx
  by_contra hb
  have unchanged : f x = x := e.outside_fixed ⟨hx.2,hb⟩
  have moved := finalSide (mem_image_of_mem f hx)
  rw [unchanged] at moved
  exact Set.disjoint_left.mp p.disjoint_rims hx moved

end RauzyN4.BingCommonSupportRealization
