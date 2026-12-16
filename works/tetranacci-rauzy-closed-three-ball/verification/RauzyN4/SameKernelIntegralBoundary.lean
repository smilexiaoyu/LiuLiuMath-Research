import RauzyN4.IntegralLoopCommutator

noncomputable section
open Set Topology
open scoped ContinuousMap
open DifferentialGeometry.Topology
namespace RauzyN4.SameKernelIntegralBoundary
open R148ActualEuclideanBoundarySphere SameKernelHomotopyGoal SameKernelCommutatorGoal
open OriginalDiskReplacement IntegralLoopCommutator
set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000

/-- Naturality puts EVERY transported source loop in the same fixed kernel. -/
theorem transported_source_mem_kernel
    {X A N : Type} [TopologicalSpace X] [TopologicalSpace A] [TopologicalSpace N]
    (h : C(X,A)) (j : C(A,N)) (hn : (j.comp h).Nullhomotopic)
    (x : X) (a : A) (β : Path a (h x)) (z : FundamentalGroup X x) :
    fundamentalGroupChangeBasepoint β (FundamentalGroup.map h x z) ∈
      (FundamentalGroup.map j a).ker := by
  change FundamentalGroup.map j a
    (fundamentalGroupChangeBasepoint β (FundamentalGroup.map h x z)) = 1
  rw [← fundamentalGroupChangeBasepoint_map, actual_pi1_comp,
    fundamentalGroup_map_eq_one_of_nullhomotopic _ hn]
  exact map_one _

/-- This is the actual based map, restricted to its proved kernel image. -/
def sourceToKernel
    {X A N : Type} [TopologicalSpace X] [TopologicalSpace A] [TopologicalSpace N]
    (h : C(X,A)) (j : C(A,N)) (hn : (j.comp h).Nullhomotopic)
    (x : X) (a : A) (β : Path a (h x)) :
    FundamentalGroup X x →* (FundamentalGroup.map j a).ker :=
  ((fundamentalGroupChangeBasepoint β).toMonoidHom.comp
    (FundamentalGroup.map h x)).codRestrict (FundamentalGroup.map j a).ker
      (transported_source_mem_kernel h j hn x a β)

theorem sourceToKernel_actual
    {X A N : Type} [TopologicalSpace X] [TopologicalSpace A] [TopologicalSpace N]
    (h : C(X,A)) (j : C(A,N)) (hn : (j.comp h).Nullhomotopic)
    (x : X) (a : A) (β : Path a (h x)) (z : FundamentalGroup X x) :
    (sourceToKernel h j hn x a β z).val =
      fundamentalGroupChangeBasepoint β (FundamentalGroup.map h x z) := rfl

theorem map_mem_commutator {G H : Type} [Group G] [Group H]
    (f : G →* H) {g : G} (hg : g ∈ commutator G) : f g ∈ commutator H := by
  have hmap : (commutator G).map f ≤ commutator H := by
    change (⁅(⊤ : Subgroup G), ⊤⁆ : Subgroup G).map f ≤ ⁅(⊤ : Subgroup H), ⊤⁆
    rw [Subgroup.map_commutator]
    exact Subgroup.commutator_mono le_top le_top
  exact hmap ⟨g, hg, rfl⟩

/-- A source INTEGER boundary is sent into [κ,κ], not merely into the
commutator of π₁(A), because the ENTIRE source group was factored into κ. -/
theorem integral_boundary_in_same_kernel_commutator
    {X A N : Type} [TopologicalSpace X] [TopologicalSpace A] [TopologicalSpace N]
    [PathConnectedSpace X]
    (h : C(X,A)) (j : C(A,N)) (hn : (j.comp h).Nullhomotopic)
    (x : X) (p : Path x x) (c : (integralSingularChains X).X 2)
    (hc : (integralSingularChains X).d 2 1 c = integralPathChain p)
    (a : A) (β : Path a (h x)) :
    fundamentalGroupChangeBasepoint β (FundamentalGroup.map h x
      (Path.Homotopic.Quotient.mk p)) ∈
        (commutator (FundamentalGroup.map j a).ker).map (FundamentalGroup.map j a).ker.subtype := by
  let φ := sourceToKernel h j hn x a β
  have hp := loop_mem_commutator_of_integral_boundary p c hc
  exact ⟨φ (Path.Homotopic.Quotient.mk p), map_mem_commutator φ hp, rfl⟩

/-- Original-side theorem: proximity to the SAME actual disk PAYS the whole
replacement nullhomotopy. The conclusion is in the commutator of the SAME
fixed local kernel, with arbitrary original anchor connector preserved. -/
theorem original_same_kernel_commutator : OriginalSameKernelCommutatorGoal := by
  intro inside O hO D
  obtain ⟨δ, hδ, hreplace⟩ := original_disk_replacement inside O hO D
  refine ⟨δ, hδ, ?_⟩
  intro X _ _ r h hdist x p c hc a β
  obtain ⟨H, hfixed, hn, hzero⟩ := hreplace X r h hdist
  exact integral_boundary_in_same_kernel_commutator h (localInclusion inside O)
    hn x p c hc a β

theorem original_frozen_goal : OriginalSameKernelCommutatorGoal :=
  original_same_kernel_commutator

end RauzyN4.SameKernelIntegralBoundary
