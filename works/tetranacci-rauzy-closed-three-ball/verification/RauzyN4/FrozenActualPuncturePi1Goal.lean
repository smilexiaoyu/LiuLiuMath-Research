import RauzyN4.ActualSurfaceDiskRelation

/-! Acceptance target fixed using the literal point complement and the two
literal inclusions.  This file imports no puncture-retraction implementation. -/
noncomputable section
open Set Topology
open scoped ContinuousMap Manifold
namespace RauzyN4.PuncturePi1Goal
open SurfaceDiskGoal SurfaceDiskRelationGoal
set_option autoImplicit false
set_option Elab.async false

variable {S : Type} [TopologicalSpace S] (d : ChartDisk S)

theorem core_avoids_centre (a : ↥(core d)) : a.val ≠ d.chart 0 := by
  intro h
  apply a.property
  rw [h]
  exact ⟨0, by simp, rfl⟩

/-- The frozen inclusion is defined independently of every retraction. -/
def literalCoreInclusion : C(↥(core d), ↥({d.chart 0}ᶜ : Set S)) :=
  ⟨fun a => ⟨a.val, core_avoids_centre d a⟩,
    continuous_subtype_val.subtype_mk _⟩

def literalPunctureInclusion : C(↥({d.chart 0}ᶜ : Set S), S) :=
  ⟨Subtype.val, continuous_subtype_val⟩

/-- No free basis, spine, polygon relation, genus or classification input. -/
def FrozenActualPuncturePi1Goal : Prop :=
  ∀ (S : Type) [TopologicalSpace S] [T2Space S]
    [ChartedSpace SurfaceDiskGoal.Plane S] [PathConnectedSpace S],
    ∀ (d : ChartDisk S) (a : ↥(core d)) (q : Path a (boundaryLoop d 0)),
      Function.Bijective (FundamentalGroup.map (literalCoreInclusion d) a) ∧
      Function.Surjective (FundamentalGroup.map (literalPunctureInclusion d)
        (literalCoreInclusion d a)) ∧
      (FundamentalGroup.map (literalPunctureInclusion d) (literalCoreInclusion d a)).ker =
        Subgroup.normalClosure
          {FundamentalGroup.map (literalCoreInclusion d) a (meridian d a q)} ∧
      ∃ E : (FundamentalGroup ↥({d.chart 0}ᶜ : Set S) (literalCoreInclusion d a) ⧸
          Subgroup.normalClosure
            {FundamentalGroup.map (literalCoreInclusion d) a (meridian d a q)}) ≃*
          FundamentalGroup S a.val,
        ∀ g, E (QuotientGroup.mk g) =
          FundamentalGroup.map (literalPunctureInclusion d) (literalCoreInclusion d a) g

end RauzyN4.PuncturePi1Goal
