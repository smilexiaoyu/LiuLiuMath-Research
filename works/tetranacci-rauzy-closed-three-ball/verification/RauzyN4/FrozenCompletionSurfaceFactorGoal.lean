import RauzyN4.FrozenCompletionRetractionGoal

/-! Actual surface neighborhoods and induced factorization, not arbitrary
supplied group homomorphisms. A neighborhood retraction/homotopy is OUTPUT. -/
noncomputable section
open Set Topology
open scoped ContinuousMap unitInterval
namespace RauzyN4.CompletionSurfaceFactorGoal
open CompletionGluing CompletionBoundaryCharts CompletionBoundarySurfaceGoal
open CompletionBoundaryDecompositionGoal
set_option autoImplicit false
set_option Elab.async false

def componentVal {X : Type} [TopologicalSpace X] (c : Completion X)
    (i : ComponentIndex c) : C(↥(componentSet c i),c.Carrier) :=
  ⟨fun x => x.val.val,continuous_subtype_val.comp continuous_subtype_val⟩

structure SurfaceNeighborhood {X : Type} [TopologicalSpace X] (c : Completion X)
    (i : ComponentIndex c) where
  domain : Set c.Carrier
  domain_open : IsOpen domain
  contains_surface : componentImage c i ⊆ domain
  exact_trace : domain ∩ c.coreᶜ = componentImage c i
  retraction : C(↥domain,↥(componentSet c i))
  fixes_surface : ∀ (b : ↥(componentSet c i)) (hb : b.val.val ∈ domain),
    retraction ⟨b.val.val,hb⟩ = b
  homotopy : (⟨Subtype.val,continuous_subtype_val⟩ : C(↥domain,c.Carrier)).Homotopy
    ((componentVal c i).comp retraction)

/-- The literal completed image lifted into the PRODUCED neighborhood. -/
def surfaceLift {X A : Type} [TopologicalSpace X] [TopologicalSpace A]
    {c : Completion X} {i : ComponentIndex c} (D : SurfaceNeighborhood c i)
    (f : C(A,X)) (hf : ∀ a, c.inclusion (f a) ∈ D.domain) : C(A,↥(componentSet c i)) :=
  D.retraction.comp ⟨fun a => ⟨c.inclusion (f a),hf a⟩,
    (c.inclusion.continuous.comp f.continuous).subtype_mk _⟩

def FrozenActualSurfaceFactorizationGoal : Prop :=
  ∀ (X : Type) [TopologicalSpace X] (c : Completion X),
    BoundaryCharts halfInterior c →
      ∀ i : ComponentIndex c, ∃ D : SurfaceNeighborhood c i,
        ∀ (A : Type) [TopologicalSpace A] (f : C(A,X))
          (hf : ∀ a, c.inclusion (f a) ∈ D.domain) (a : A),
          ∃ psi : FundamentalGroup ↥(componentSet c i) (surfaceLift D f hf a) →*
              FundamentalGroup X (f a),
            psi.comp (FundamentalGroup.map (surfaceLift D f hf) a) = FundamentalGroup.map f a

end RauzyN4.CompletionSurfaceFactorGoal
