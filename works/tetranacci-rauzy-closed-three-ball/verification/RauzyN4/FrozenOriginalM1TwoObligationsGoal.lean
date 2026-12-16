import RauzyN4.OriginalCollarlessCertified

/-! Only two explicitly named general mathematical obligations remain for
original local disk filling. No product collar, local factorization, surface
retraction, nullhomotopy, or filling radius is supplied by the caller. -/
noncomputable section
open Set Topology
open scoped Manifold
open DifferentialGeometry.Topology
namespace RauzyN4.OriginalM1TwoObligationsGoal
open CompletionBoundarySurfaceGoal EndImageFillingGoal
set_option autoImplicit false
set_option Elab.async false

/-- Standard closed-surface group statement, NOT proved by this definition. -/
def ClosedSurfaceGroupPrinciple : Prop :=
  ∀ (S : Type) [TopologicalSpace S] [T2Space S]
    [ChartedSpace Plane2 S] [IsManifold (𝓡 2) 0 S]
    [CompactSpace S] [SecondCountableTopology S] [PathConnectedSpace S],
    ∀ s : S, NoPerfectSubgroups (FundamentalGroup S s)

def FrozenOriginalM1TwoObligationsGoal : Prop :=
  CapTreeCompletion.TerminalCompletion → ClosedSurfaceGroupPrinciple →
    OriginalTwoSidedM1

end RauzyN4.OriginalM1TwoObligationsGoal
