import Mathlib.Topology.Homeomorph.Lemmas

/-! Identify the literal ambient closed complement with the same
relative closed side used by a collared open cover.  No replacement
carrier is selected; the resulting homeomorphism preserves every point. -/

noncomputable section
open Set Topology

namespace RauzyN4.ClosedCutCarrierIdentification

set_option autoImplicit false
set_option Elab.async false

variable {X : Type*} [TopologicalSpace X]

theorem closure_complement_eq_left {P Q : Set X}
    (hcover : P ∪ Q = univ) (hregular : closure (P \ Q) = P) :
    closure Qᶜ = P := by
  have heq : P \ Q = Qᶜ := by
    ext x
    constructor
    · exact fun hx => hx.2
    · intro hx
      exact ⟨(hcover.symm.subset (mem_univ x)).resolve_right hx, hx⟩
  rwa [heq] at hregular

theorem preimage_literal_remainder {N B R : Set X} {P Q : Set N}
    (hQ : ((↑) : N → X) ⁻¹' B = Q)
    (hR : R = closure (N \ B))
    (hcover : P ∪ Q = univ) (hregular : closure (P \ Q) = P) :
    ((↑) : N → X) ⁻¹' R = P := by
  have himage : ((↑) : N → X) '' Qᶜ = N \ B := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact ⟨y.property, fun hB => hy (hQ.subset hB)⟩
    · rintro ⟨hxN, hxB⟩
      exact ⟨⟨x, hxN⟩, fun hxQ => hxB (hQ.symm.subset hxQ), rfl⟩
  calc
    ((↑) : N → X) ⁻¹' R = ((↑) : N → X) ⁻¹' closure (N \ B) := by rw [hR]
    _ = closure Qᶜ := by
      ext x
      change (x : X) ∈ closure (N \ B) ↔ x ∈ closure Qᶜ
      rw [closure_subtype, himage]
    _ = P := closure_complement_eq_left hcover hregular

def subspaceHomeomorph {R N : Set X} (hRN : R ⊆ N) :
    R ≃ₜ (((↑) : N → X) ⁻¹' R) where
  toFun x := ⟨⟨x.val, hRN x.property⟩, x.property⟩
  invFun x := ⟨x.val.val, x.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := (continuous_subtype_val.subtype_mk _).subtype_mk _
  continuous_invFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _

/-- The actual finite carrier and the relative cut side are related
by a pointwise identity, so every marked subset and every inclusion
map is preserved. -/
def literalRemainderHomeomorph {N B R : Set X} {P Q : Set N}
    (hRN : R ⊆ N) (hQ : ((↑) : N → X) ⁻¹' B = Q)
    (hR : R = closure (N \ B))
    (hcover : P ∪ Q = univ) (hregular : closure (P \ Q) = P) : R ≃ₜ P :=
  (subspaceHomeomorph hRN).trans
    (Homeomorph.setCongr (preimage_literal_remainder hQ hR hcover hregular))

theorem literalRemainderHomeomorph_coe {N B R : Set X} {P Q : Set N}
    (hRN : R ⊆ N) (hQ : ((↑) : N → X) ⁻¹' B = Q)
    (hR : R = closure (N \ B))
    (hcover : P ∪ Q = univ) (hregular : closure (P \ Q) = P) (x : R) :
    (((literalRemainderHomeomorph hRN hQ hR hcover hregular x : P) : N) : X) = (x : X) := rfl

end RauzyN4.ClosedCutCarrierIdentification
