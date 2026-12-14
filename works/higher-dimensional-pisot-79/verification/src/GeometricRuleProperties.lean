/-
Copyright (c) 2026 Chunqing Liu, Chuyu Liu. All rights reserved.
Released under Apache 2.0 license.

Primitivity of the actual fixed geometric rule, at actual real anchors.
This is a statement about its recursively substituted rectangle patches,
not only about a separate incidence matrix.
-/
import GenerativeRectangles
import FiniteLocalComplexity

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

namespace Pisot79.Native

open Pisot79.Rule
open LiuLiuMath.CRC

theorem superInterval_two_contains (a b : CoverLetter) :
    ∃ u : ℝ, (b,u) ∈ superInterval 2 a := by
  have hb : b ∈ blockWord coverRule 2 a := cover_primitive_later 0 a b
  obtain ⟨l,r,he⟩ := List.append_of_mem hb
  exact ⟨total cover.ℓ l,l,r,he,rfl⟩

theorem superRectangle_two_contains (a b : RectangleLabel) :
    ∃ u : Plane, (b,u) ∈ superRectangle 2 a := by
  obtain ⟨u,hu⟩ := superInterval_two_contains (a.1,1) (b.1,1)
  obtain ⟨v,hv⟩ := superInterval_two_contains (a.2.1,a.2.2) (b.2.1,b.2.2)
  refine ⟨(u,v),1,b.2.2,hu,hv,?_⟩
  simp [relative]

/-- Every one of the 24 original marked rectangle types occurs in the
second geometric iterate of every original marked rectangle type. -/
theorem original_rule_primitive (a b : RectangleLabel) :
    ∃ u : Plane, (b,u) ∈ rectangleIterate 2 a := by
  rw [← superRectangle_eq_iterate]
  exact superRectangle_two_contains a b

#print axioms original_rule_primitive

end Pisot79.Native
