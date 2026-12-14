/-
Copyright (c) 2026 Chunqing Liu and Chuyu Liu. All rights reserved.
Released under Apache 2.0 license.

The standard orbit quotient of X × X by the diagonal deck action, its genuine
quotient topology/Borel structure, and the pushforward product probability.
-/
import DiagonalCylinderObstruction
import Mathlib.Topology.Algebra.ConstMulAction
import Mathlib.Topology.Metrizable.Urysohn
import Mathlib.MeasureTheory.Constructions.Polish.Basic

noncomputable section

open Set Filter MeasureTheory Topology
open scoped ENNReal

namespace LiuLiuMath.Pisot79.SpectralBridge

abbrev DiagonalQuotient (G X : Type*) [Group G] [MulAction G X] :=
  Quotient (MulAction.orbitRel G (X × X))

def diagonalProjection (G X : Type*) [Group G] [MulAction G X] :
    X × X → DiagonalQuotient G X := Quotient.mk''

section Topology

variable (G X : Type*) [Group G] [MulAction G X] [TopologicalSpace X]

theorem diagonalProjection_isQuotientMap : IsQuotientMap (diagonalProjection G X) :=
  isQuotientMap_quotient_mk'

theorem diagonalProjection_continuous : Continuous (diagonalProjection G X) :=
  continuous_quotient_mk'

theorem diagonalProjection_isOpenMap [ContinuousConstSMul G X] :
    IsOpenMap (diagonalProjection G X) := isOpenMap_quotient_mk'_mul

theorem diagonalQuotient_secondCountable [SecondCountableTopology X]
    [ContinuousConstSMul G X] : SecondCountableTopology (DiagonalQuotient G X) :=
  ContinuousConstSMul.secondCountableTopology

/-- A compact Hausdorff second-countable space carries its usual Polish structure. -/
theorem compact_polish [CompactSpace X] [T2Space X] [SecondCountableTopology X] :
    PolishSpace X := by
  letI := TopologicalSpace.metrizableSpaceMetric X
  infer_instance

/-- The standard measurable orbit quotient is the Borel quotient, not a
replacement measurable space. -/
theorem diagonalQuotient_borel [Finite G] [CompactSpace X] [T2Space X]
    [SecondCountableTopology X] [ContinuousConstSMul G X]
    [MeasurableSpace X] [BorelSpace X] : BorelSpace (DiagonalQuotient G X) := by
  letI : PolishSpace X := compact_polish X
  letI : SecondCountableTopology (DiagonalQuotient G X) :=
    diagonalQuotient_secondCountable G X
  infer_instance

end Topology

section Measure

variable (G : Type*) {X : Type*} [Group G] [MulAction G X] [MeasurableSpace X]

theorem diagonalProjection_measurable : Measurable (diagonalProjection G X) :=
  measurable_quotient_mk''

/-- Pushforward of the actual product probability under the standard quotient. -/
def diagonalMeasure (μ : Measure X) : Measure (DiagonalQuotient G X) :=
  Measure.map (diagonalProjection G X) (μ.prod μ)

instance diagonalMeasure_probability (μ : Measure X) [IsProbabilityMeasure μ] :
    IsProbabilityMeasure (diagonalMeasure G μ) := by
  unfold diagonalMeasure
  infer_instance

theorem diagonalProjection_preserving (μ : Measure X) :
    MeasurePreserving (diagonalProjection G X) (μ.prod μ) (diagonalMeasure G μ) :=
  ⟨diagonalProjection_measurable G, rfl⟩

end Measure

/-- The precise commutation relation used to descend the physical product flow. -/
class DeckFlowCommutes (G X : Type*) [Group G] [MulAction G X] [AddAction ℝ X] : Prop where
  commute : ∀ (g : G) (t : ℝ) (x : X), g • (t +ᵥ x) = t +ᵥ (g • x)

section ProductFlow

variable {G X : Type*} [Group G] [MulAction G X] [AddAction ℝ X]
  [DeckFlowCommutes G X]

def productTranslate (t : ℝ × ℝ) (z : X × X) : X × X :=
  (t.1 +ᵥ z.1, t.2 +ᵥ z.2)

theorem productTranslate_respects (t : ℝ × ℝ) {z w : X × X}
    (h : MulAction.orbitRel G (X × X) z w) :
    MulAction.orbitRel G (X × X) (productTranslate t z) (productTranslate t w) := by
  rcases h with ⟨g, hg⟩
  refine ⟨g, ?_⟩
  rw [← hg]
  exact Prod.ext (DeckFlowCommutes.commute g t.1 w.1)
    (DeckFlowCommutes.commute g t.2 w.2)

def diagonalTranslate (t : ℝ × ℝ) : DiagonalQuotient G X → DiagonalQuotient G X :=
  Quotient.map (sa := MulAction.orbitRel G (X × X))
    (sb := MulAction.orbitRel G (X × X)) (productTranslate t) (by
      intro z w h
      exact productTranslate_respects (G := G) t h)

instance diagonalAddAction : AddAction (ℝ × ℝ) (DiagonalQuotient G X) where
  vadd := diagonalTranslate
  zero_vadd q := by
    induction q using Quotient.inductionOn with
    | _ z =>
      change diagonalProjection G X (productTranslate 0 z) = diagonalProjection G X z
      congr 1
      simp [productTranslate]
  add_vadd t u q := by
    induction q using Quotient.inductionOn with
    | _ z =>
      change diagonalProjection G X (productTranslate (t + u) z) =
        diagonalProjection G X (productTranslate t (productTranslate u z))
      congr 1
      simp [productTranslate, add_vadd]

theorem diagonalProjection_physical (t : ℝ × ℝ) (x y : X) :
    diagonalProjection G X (t.1 +ᵥ x, t.2 +ᵥ y) =
      t +ᵥ diagonalProjection G X (x, y) := rfl

theorem diagonalProjection_horizontal (t : ℝ) (x y : X) :
    diagonalProjection G X (t +ᵥ x, y) =
      (t, (0 : ℝ)) +ᵥ diagonalProjection G X (x, y) := by
  simpa using diagonalProjection_physical (G := G) (t, (0 : ℝ)) x y

variable [MeasurableSpace X] [MeasurableConstVAdd ℝ X]

theorem productTranslate_measurable (t : ℝ × ℝ) :
    Measurable (productTranslate (X := X) t) :=
  (measurable_const_vadd t.1).comp measurable_fst |>.prodMk
    ((measurable_const_vadd t.2).comp measurable_snd)

instance diagonalMeasurableConstVAdd :
    MeasurableConstVAdd (ℝ × ℝ) (DiagonalQuotient G X) where
  measurable_const_vadd t := by
    apply measurable_from_quotient.mpr
    change Measurable (diagonalProjection G X ∘ productTranslate (X := X) t)
    exact (diagonalProjection_measurable G).comp (productTranslate_measurable (X := X) t)

theorem productTranslate_preserving (μ : Measure X) [IsProbabilityMeasure μ]
    [VAddInvariantMeasure ℝ X μ] (t : ℝ × ℝ) :
    MeasurePreserving (productTranslate (X := X) t) (μ.prod μ) (μ.prod μ) :=
  (measurePreserving_vadd t.1 μ).prod (measurePreserving_vadd t.2 μ)

theorem diagonalTranslate_preserving (μ : Measure X) [IsProbabilityMeasure μ]
    [VAddInvariantMeasure ℝ X μ] (t : ℝ × ℝ) :
    MeasurePreserving (fun q : DiagonalQuotient G X => t +ᵥ q)
      (diagonalMeasure G μ) (diagonalMeasure G μ) := by
  refine ⟨measurable_const_vadd t, ?_⟩
  unfold diagonalMeasure
  rw [Measure.map_map (measurable_const_vadd t) (diagonalProjection_measurable G)]
  have heq : (fun q : DiagonalQuotient G X => t +ᵥ q) ∘ diagonalProjection G X =
      diagonalProjection G X ∘ productTranslate t := rfl
  rw [heq, ← Measure.map_map (diagonalProjection_measurable G) (productTranslate_measurable t),
    (productTranslate_preserving μ t).map_eq]

instance diagonalInvariantMeasure (μ : Measure X) [IsProbabilityMeasure μ]
    [VAddInvariantMeasure ℝ X μ] :
    VAddInvariantMeasure (ℝ × ℝ) (DiagonalQuotient G X) (diagonalMeasure G μ) where
  measure_preimage_vadd t s hs :=
    (diagonalTranslate_preserving (G := G) μ t).measure_preimage hs.nullMeasurableSet

end ProductFlow

section DiagonalCylinder

variable {G X : Type*} [Group G] [MulAction G X]

def diagonalCylinder (G : Type*) [Group G] [MulAction G X] (D : Set X) :
    Set (DiagonalQuotient G X) := diagonalProjection G X '' (D ×ˢ D)

theorem diagonalCylinder_preimage (D : Set X) :
    diagonalProjection G X ⁻¹' diagonalCylinder G D =
      ⋃ g : G, deckSet g D ×ˢ deckSet g D := by
  ext z
  constructor
  · rintro ⟨w, hw, hq⟩
    obtain ⟨g, hg⟩ := Quotient.exact hq
    apply Set.mem_iUnion.mpr
    refine ⟨g⁻¹, ?_, ?_⟩
    · change (g⁻¹)⁻¹ • z.1 ∈ D
      have hg1 : g • z.1 = w.1 := congrArg Prod.fst hg
      rw [inv_inv, hg1]
      exact hw.1
    · change (g⁻¹)⁻¹ • z.2 ∈ D
      have hg2 : g • z.2 = w.2 := congrArg Prod.snd hg
      rw [inv_inv, hg2]
      exact hw.2
  · intro h
    obtain ⟨g, hx, hy⟩ := Set.mem_iUnion.mp h
    refine ⟨(g⁻¹ • z.1, g⁻¹ • z.2), ⟨hx, hy⟩, ?_⟩
    exact Quotient.sound ⟨g⁻¹, rfl⟩

theorem diagonalCylinder_select (D : Set X)
    (hdis : ∀ (g h : G), g ≠ h → Disjoint (deckSet g D) (deckSet h D)) :
    ∀ x y, y ∈ D → (diagonalProjection G X (x, y) ∈ diagonalCylinder G D ↔ x ∈ D) := by
  intro x y hy
  constructor
  · intro hq
    have h : (x, y) ∈ ⋃ g : G, deckSet g D ×ˢ deckSet g D := by
      rw [← diagonalCylinder_preimage]
      exact hq
    obtain ⟨g, hxg, hyg⟩ := Set.mem_iUnion.mp h
    have hg : g = 1 := by
      by_contra hne
      exact Set.disjoint_left.mp (hdis g 1 hne) hyg (by simpa [deckSet] using hy)
    simpa [hg, deckSet] using hxg
  · intro hx
    exact ⟨(x, y), ⟨hx, hy⟩, rfl⟩

variable [Finite G] [MeasurableSpace X] [MeasurableConstSMul G X]

theorem diagonalCylinder_measurable {D : Set X} (hD : MeasurableSet D) :
    MeasurableSet (diagonalCylinder G D) := by
  apply measurableSet_quotient.mpr
  change MeasurableSet (diagonalProjection G X ⁻¹' diagonalCylinder G D)
  rw [diagonalCylinder_preimage]
  exact MeasurableSet.iUnion fun g => (deckSet_measurable g hD).prod (deckSet_measurable g hD)

end DiagonalCylinder

end LiuLiuMath.Pisot79.SpectralBridge
