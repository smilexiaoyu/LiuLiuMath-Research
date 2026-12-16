import RauzyN4.BingPuncturedPLDiskHomotopy
import RauzyN4.FiniteClosedPasting

/-!
Research candidate; native elaboration and foundation audit are pending.

Attach an actual PL disk along its entire rim to a closed retained set.
Deleting an actual interior point of the disk gives a map back to the
retained set.  The inclusion into the whole attachment is homotopic to
that map, fixed on the entire retained set.  Every nonconstant time
track lies in the actual attached disk.

The punctured-disk map and homotopy are constructed internally.  The
homotopy is allowed to pass through the deleted point: its target is
the whole attachment.  A loop consumer must genuinely avoid the point
before applying this theorem.
-/

noncomputable section
open Set Topology
open DifferentialGeometry.Topology.PiecewiseLinear
open scoped ContinuousMap

namespace RauzyN4.BingPuncturedDiskAttachmentHomotopy

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2800000

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]

/-- The actual punctured attachment retracts to its retained part, with
an actual disk-supported homotopy in the whole attachment. -/
theorem exists_retained_homotopy_of_punctured_disk_attachment
    {P F J : Set E} (hP : IsClosed P)
    {f : (Fin 3 → ℝ) → E}
    (hf : IsPLHomeomorphOn f (stdSimplex ℝ (Fin 3)) F)
    (hfJ : f '' stdSimplexBoundary 2 = J) (hPF : P ∩ F = J)
    {a : E} (ha : a ∈ F \ J) :
    ∃ (R : C(↥((P ∪ F) \ {a}), ↥P))
      (H : C(unitInterval × ↥((P ∪ F) \ {a}), ↥(P ∪ F))),
      (∀ x : ↥((P ∪ F) \ {a}), (H (0, x) : E) = x) ∧
      (∀ x : ↥((P ∪ F) \ {a}), (H (1, x) : E) = R x) ∧
      (∀ x : ↥((P ∪ F) \ {a}), (x : E) ∈ P → (R x : E) = x) ∧
      (∀ (t : unitInterval) (x : ↥((P ∪ F) \ {a})),
        (x : E) ∈ P → (H (t, x) : E) = x) ∧
      ∀ (t : unitInterval) (x : ↥((P ∪ F) \ {a})),
        (H (t, x) : E) = x ∨ (H (t, x) : E) ∈ F := by
  obtain ⟨R₀, H₀, hR₀, hH₀zero, hH₀one, hH₀fix⟩ :=
    BingPuncturedPLDiskHomotopy.exists_rim_fixed_homotopy_of_punctured_pl_disk
      hf (a := a) ⟨ha.1, fun hx => ha.2 (hfJ.subset hx)⟩
  let X := ↥((P ∪ F) \ {a})
  let Y := ↥(P ∪ F)
  let A : Bool → Set X
    | false => Subtype.val ⁻¹' P
    | true => Subtype.val ⁻¹' F
  have hAclosed : ∀ b, IsClosed (A b) := by
    intro b
    cases b
    · exact hP.preimage continuous_subtype_val
    · exact (show IsPLBall 2 F from ⟨f, hf⟩).isPolyhedron.isClosed.preimage
        continuous_subtype_val
  have hAcover : (⋃ b, A b) = univ := by
    apply eq_univ_of_forall
    intro x
    rcases x.property.1 with hx | hx
    · exact mem_iUnion.mpr ⟨false, hx⟩
    · exact mem_iUnion.mpr ⟨true, hx⟩
  let toP : C(A false, ↥P) :=
    ⟨fun x => ⟨x.val.val, x.property⟩,
      (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _⟩
  let toF : C(A true, ↥(F \ {a})) :=
    ⟨fun x => ⟨x.val.val, x.property, x.val.property.2⟩,
      (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _⟩
  have hJP : f '' stdSimplexBoundary 2 ⊆ P :=
    fun _ hx => (hPF.symm.subset (hfJ.subset hx)).1
  let rimToP : C(↥(f '' stdSimplexBoundary 2), ↥P) :=
    ⟨Set.inclusion hJP, continuous_inclusion hJP⟩
  let piecesR : ∀ b, C(A b, ↥P)
    | false => toP
    | true => rimToP.comp (R₀.comp toF)
  have hRagree : ∀ i j x (hi : x ∈ A i) (hj : x ∈ A j),
      piecesR i ⟨x, hi⟩ = piecesR j ⟨x, hj⟩ := by
    intro i j x hi hj
    cases i <;> cases j
    · rfl
    · apply Subtype.ext
      exact (hR₀ (toF ⟨x, hj⟩) (hfJ.symm.subset (hPF.subset ⟨hi, hj⟩))).symm
    · apply Subtype.ext
      exact hR₀ (toF ⟨x, hi⟩) (hfJ.symm.subset (hPF.subset ⟨hj, hi⟩))
    · rfl
  let R : C(X, ↥P) := ClosedPasting.paste A hAclosed hAcover piecesR hRagree
  have hRP (x : X) (hx : (x : E) ∈ P) : (R x : E) = x := by
    change (ClosedPasting.paste A hAclosed hAcover piecesR hRagree x : E) = x
    rw [ClosedPasting.paste_on A hAclosed hAcover piecesR hRagree false ⟨x, hx⟩]
    rfl
  have hRF (x : X) (hx : (x : E) ∈ F) :
      (R x : E) = (R₀ (toF ⟨x, hx⟩) : E) := by
    change (ClosedPasting.paste A hAclosed hAcover piecesR hRagree x : E) = _
    rw [ClosedPasting.paste_on A hAclosed hAcover piecesR hRagree true ⟨x, hx⟩]
    rfl
  let B : Bool → Set (unitInterval × X) := fun b => Prod.snd ⁻¹' A b
  have hBclosed : ∀ b, IsClosed (B b) :=
    fun b => (hAclosed b).preimage continuous_snd
  have hBcover : (⋃ b, B b) = univ := by
    apply eq_univ_of_forall
    intro z
    have hz : z.2 ∈ ⋃ b, A b := by rw [hAcover]; exact mem_univ _
    obtain ⟨b, hb⟩ := mem_iUnion.mp hz
    exact mem_iUnion.mpr ⟨b, hb⟩
  let fixedP : C(B false, Y) :=
    ⟨fun z => ⟨z.val.2.val, Or.inl z.property⟩,
      (continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val)).subtype_mk _⟩
  let timeToF : C(B true, unitInterval × ↥(F \ {a})) :=
    ⟨fun z => (z.val.1, ⟨z.val.2.val, z.property, z.val.2.property.2⟩),
      (continuous_fst.comp continuous_subtype_val).prodMk
        ((continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val)).subtype_mk _)⟩
  let includeF : C(↥F, Y) :=
    ⟨Set.inclusion subset_union_right, continuous_inclusion subset_union_right⟩
  let piecesH : ∀ b, C(B b, Y)
    | false => fixedP
    | true => includeF.comp (H₀.comp timeToF)
  have hHagree : ∀ i j z (hi : z ∈ B i) (hj : z ∈ B j),
      piecesH i ⟨z, hi⟩ = piecesH j ⟨z, hj⟩ := by
    intro i j z hi hj
    cases i <;> cases j
    · rfl
    · apply Subtype.ext
      exact (hH₀fix z.1 (timeToF ⟨z, hj⟩).2
        (hfJ.symm.subset (hPF.subset ⟨hi, hj⟩))).symm
    · apply Subtype.ext
      exact hH₀fix z.1 (timeToF ⟨z, hi⟩).2
        (hfJ.symm.subset (hPF.subset ⟨hj, hi⟩))
    · rfl
  let H : C(unitInterval × X, Y) :=
    ClosedPasting.paste B hBclosed hBcover piecesH hHagree
  have hHP (t : unitInterval) (x : X) (hx : (x : E) ∈ P) :
      (H (t, x) : E) = x := by
    change (ClosedPasting.paste B hBclosed hBcover piecesH hHagree (t, x) : E) = x
    rw [ClosedPasting.paste_on B hBclosed hBcover piecesH hHagree false ⟨(t, x), hx⟩]
    rfl
  have hHF (t : unitInterval) (x : X) (hx : (x : E) ∈ F) :
      (H (t, x) : E) = (H₀ (t, toF ⟨x, hx⟩) : E) := by
    change (ClosedPasting.paste B hBclosed hBcover piecesH hHagree (t, x) : E) = _
    rw [ClosedPasting.paste_on B hBclosed hBcover piecesH hHagree true ⟨(t, x), hx⟩]
    rfl
  refine ⟨R, H, ?_, ?_, hRP, hHP, ?_⟩
  · intro x
    rcases x.property.1 with hx | hx
    · exact hHP 0 x hx
    · exact (hHF 0 x hx).trans (hH₀zero (toF ⟨x, hx⟩))
  · intro x
    rcases x.property.1 with hx | hx
    · exact (hHP 1 x hx).trans (hRP x hx).symm
    · exact (hHF 1 x hx).trans ((hH₀one (toF ⟨x, hx⟩)).trans (hRF x hx).symm)
  · intro t x
    rcases x.property.1 with hx | hx
    · exact Or.inl (hHP t x hx)
    · exact Or.inr ((hHF t x hx).symm ▸ (H₀ (t, toF ⟨x, hx⟩)).property)

end RauzyN4.BingPuncturedDiskAttachmentHomotopy
