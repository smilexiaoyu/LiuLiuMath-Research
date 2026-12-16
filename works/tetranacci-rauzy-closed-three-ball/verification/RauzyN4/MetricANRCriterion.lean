import Mathlib.Topology.TietzeExtension
import Mathlib.Topology.MetricSpace.Basic

/-! The metric ANR target is the ordinary universal closed-embedding property,
not a redefinition as LC1, a homology condition, or an unknown recognition axiom.
A neighborhood retraction in ONE Tietze ambient space produces neighborhood
extensions from EVERY closed subset of a metric space (of any fixed universe).
For a closed subspace of a metric Tietze space the converse also holds. -/
noncomputable section
open Set Topology
namespace RauzyN4.ANR
universe u v w
set_option maxHeartbeats 2000000

/-- A genuine retraction on an open neighborhood of the entire embedded space. -/
def NeighborhoodRetraction {X : Type u} {Y : Type v}
    [TopologicalSpace X] [TopologicalSpace Y] (e : C(X,Y)) : Prop :=
  ∃ U : Set Y,IsOpen U ∧ ∃ (hU : ∀ x,e x ∈ U) (r : C(U,X)),
    ∀ x,r ⟨e x,hU x⟩=x

/-- Absolute neighborhood extensor for metric source spaces. No finite-domain
or polyhedral-source restriction is hidden in the definition. -/
def MetricANE (X : Type u) [TopologicalSpace X] : Prop :=
  ∀ (Y : Type v) (_ : MetricSpace Y),∀ A : Set Y,IsClosed A → ∀ f : C(A,X),
    ∃ U : Set Y,IsOpen U ∧ ∃ (hAU : A ⊆ U) (F : C(U,X)),
      ∀ a : A,F ⟨a.val,hAU a.property⟩=f a

/-- Absolute neighborhood retract for arbitrary metric ambient spaces. -/
def MetricANR (X : Type u) [TopologicalSpace X] : Prop :=
  ∀ (Y : Type v) (_ : MetricSpace Y),∀ e : C(X,Y),
    IsClosedEmbedding e → NeighborhoodRetraction e

/-- ANE yields actual open-neighborhood retractions for every closed embedding. -/
theorem metricANE_implies_ANR {X : Type u} [TopologicalSpace X]
    (h : MetricANE.{u,v} X) : MetricANR.{u,v} X := by
  intro Y _ e he
  let E : X ≃ₜ range e := he.isEmbedding.toHomeomorph
  obtain ⟨U,hU,hAU,F,hF⟩ := h Y inferInstance (range e) he.isClosed_range (E.symm : C(range e,X))
  refine ⟨U,hU,(fun x => hAU ⟨x,rfl⟩),F,?_⟩
  intro x
  have hh := hF (E x)
  change F ⟨e x,hAU ⟨x,rfl⟩⟩=E.symm (E x) at hh
  exact hh.trans (E.symm_apply_apply x)

/-- The nontrivial bridge: extend into the ambient Tietze space, restrict to
the inverse image of the retracting neighborhood, and compose its retraction.
No extension into X itself is assumed. -/
theorem neighborhoodRetraction_implies_metricANE
    {X : Type u} [TopologicalSpace X] {Z : Type w} [TopologicalSpace Z]
    [TietzeExtension.{v,w} Z] (e : C(X,Z)) (h : NeighborhoodRetraction e) :
    MetricANE.{u,v} X := by
  obtain ⟨O,hO,hXO,r,hr⟩ := h
  intro Y _ A hA f
  obtain ⟨g,hg⟩ := (e.comp f).exists_restrict_eq hA
  let U : Set Y := g ⁻¹' O
  have hAU : A ⊆ U := by
    intro a ha
    have he : g a=e (f ⟨a,ha⟩) := congrArg (fun k : C(A,Z) => k ⟨a,ha⟩) hg
    change g a ∈ O
    rw [he]
    exact hXO (f ⟨a,ha⟩)
  let gU : C(U,O) := ⟨fun y => ⟨g y.val,y.property⟩,
    (g.continuous.comp continuous_subtype_val).subtype_mk _⟩
  refine ⟨U,hO.preimage g.continuous,hAU,r.comp gU,?_⟩
  intro a
  have he : g a.val=e (f a) := congrArg (fun k : C(A,Z) => k a) hg
  have he' : gU ⟨a.val,hAU a.property⟩=⟨e (f a),hXO (f a)⟩ := Subtype.ext he
  change r (gU ⟨a.val,hAU a.property⟩)=f a
  rw [he']
  exact hr (f a)

/-- The criterion is proved, not postulated: one Euclidean neighborhood
retraction suffices for the FULL universal metric ANR property. -/
theorem closed_subspace_ANR_iff_neighborhoodRetraction
    {Z : Type u} [MetricSpace Z] [TietzeExtension.{u,u} Z]
    (A : Set Z) (hA : IsClosed A) :
    MetricANR.{u,u} A ↔ NeighborhoodRetraction (⟨Subtype.val,continuous_subtype_val⟩ : C(A,Z)) := by
  constructor
  · intro h
    exact h Z inferInstance _ (IsClosedEmbedding.subtypeVal hA)
  · intro h
    exact metricANE_implies_ANR (neighborhoodRetraction_implies_metricANE _ h)

/-- Homeomorphisms preserve the universal property, including every ambient
embedding, not only the original Euclidean realization. -/
theorem metricANR_of_homeomorph {X Z : Type u} [TopologicalSpace X] [TopologicalSpace Z]
    (e : X ≃ₜ Z) (h : MetricANR.{u,v} Z) : MetricANR.{u,v} X := by
  intro Y _ f hf
  let g : C(Z,Y) := f.comp (e.symm : C(Z,X))
  have hg : IsClosedEmbedding g := hf.comp e.symm.isClosedEmbedding
  obtain ⟨U,hU,hgU,r,hr⟩ := h Y inferInstance g hg
  refine ⟨U,hU,(fun x => by simpa [g] using hgU (e x)),
    (e.symm : C(Z,X)).comp r,?_⟩
  intro x
  change e.symm (r ⟨f x,_⟩)=x
  calc
    _ = e.symm (r ⟨g (e x),hgU (e x)⟩) := by
      congr 2
      apply Subtype.ext
      change f x=f (e.symm (e x))
      rw [e.symm_apply_apply]
    _ = e.symm (e x) := congrArg e.symm (hr (e x))
    _ = x := e.symm_apply_apply x

theorem closedEmbedding_ANR_iff_neighborhoodRetraction
    {X Z : Type u} [TopologicalSpace X] [MetricSpace Z] [TietzeExtension.{u,u} Z]
    (e : C(X,Z)) (he : IsClosedEmbedding e) :
    MetricANR.{u,u} X ↔ NeighborhoodRetraction e := by
  constructor
  · intro h; exact h Z inferInstance e he
  · intro h; exact metricANE_implies_ANR (neighborhoodRetraction_implies_metricANE e h)

theorem closedEmbedding_metricANE_iff_ANR
    {X Z : Type u} [TopologicalSpace X] [MetricSpace Z] [TietzeExtension.{u,u} Z]
    (e : C(X,Z)) (he : IsClosedEmbedding e) : MetricANE.{u,u} X ↔ MetricANR.{u,u} X :=
  ⟨metricANE_implies_ANR,fun h => neighborhoodRetraction_implies_metricANE e (h Z inferInstance e he)⟩

end RauzyN4.ANR
