import RauzyN4.R148GlobalFacetParents
import RauzyN4.R148SteppedGlobalGeometry

/-! Locally finite closed covers by the whole, labelled macro bodies on the
original stable plane, at every depth. Invalid body addresses give empty
sets. No topology or incidence of a prototype is needed here. -/

noncomputable section
open Set

namespace RauzyN4.R148AmbientMacroCover

open Coloured R148SteppedSurfaceProjection R148LiteralMacroVertexOracle
open R148GlobalFacetParents R148SteppedSurfaceHomeomorph R148SteppedSurfaceLocallyFinite

set_option autoImplicit false

def body (n : ℕ) (s : R148LiteralMacroVertexOracle.Address) : Set stablePlane :=
  {y | ∃ t : R148LiteralMacroVertexOracle.Address, ancestor t n = s ∧ y ∈ projectedCarrier t}

theorem body_locallyFinite (n : ℕ) : LocallyFinite (body n) := by
  intro x
  obtain ⟨U, hU, hfin⟩ := projectedCarrier_locallyFinite x
  refine ⟨U, hU, (hfin.image (fun t => ancestor t n)).subset ?_⟩
  rintro s ⟨y, ⟨t, ht, hy⟩, hyU⟩
  exact ⟨t, ⟨y, hy, hyU⟩, ht⟩

theorem isClosed_body (n : ℕ) (s : R148LiteralMacroVertexOracle.Address) : IsClosed (body n s) := by
  let I := {t : R148LiteralMacroVertexOracle.Address // ancestor t n = s}
  have he : body n s = ⋃ t : I, projectedCarrier t.val := by
    ext y
    constructor
    · rintro ⟨t, ht, hy⟩
      exact mem_iUnion.mpr ⟨⟨t, ht⟩, hy⟩
    · intro hy
      obtain ⟨t, ht⟩ := mem_iUnion.mp hy
      exact ⟨t.val, t.property, ht⟩
  rw [he]
  exact (projectedCarrier_locallyFinite.comp_injective
    (Subtype.val_injective : Function.Injective (fun t : I => t.val))).isClosed_iUnion
      (fun t => isClosed_projectedCarrier t.val)

theorem iUnion_body (n : ℕ) : (⋃ s, body n s) = univ := by
  apply eq_univ_of_forall
  intro y
  have hc : y ∈ ⋃ t, projectedCarrier t := by rw [iUnion_projectedCarrier]; trivial
  obtain ⟨t, ht⟩ := mem_iUnion.mp hc
  exact mem_iUnion.mpr ⟨ancestor t n, t, rfl, ht⟩

theorem mem_body_iff (n : ℕ) (s : R148LiteralMacroVertexOracle.Address) (y : stablePlane) :
    y ∈ body n s ↔ ValidFacet s.1 s.2 ∧ y.val ∈ P '' macroCarrier s n := by
  constructor
  · rintro ⟨t, rfl, ⟨x, hx, he⟩⟩
    have ht : ValidFacet t.1 t.2 ∧ x.val ∈ facet t.1 t.2 := hx
    refine ⟨ancestor_valid t ht.1 n, x.val, ⟨t, ?_, ht.2⟩, ?_⟩
    · exact (mem_tiles_iff _ _ _).mpr (ancestor_reaches t ht.1 n)
    · exact congrArg (fun z : stablePlane => z.val) he
  · rintro ⟨hs, x, ⟨t, ht, hx⟩, he⟩
    have hd := (mem_tiles_iff _ _ _).mp ht
    have hv := descendant_valid hs hd
    refine ⟨t, ancestor_of_descendant hs hd, ⟨x, ⟨t.1, t.2, hv, hx⟩⟩, ⟨hv, hx⟩, ?_⟩
    exact Subtype.ext he

end RauzyN4.R148AmbientMacroCover
