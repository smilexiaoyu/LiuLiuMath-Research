import RauzyN4.TerminalShellCertified
import Mathlib.GroupTheory.FinitelyPresentedGroup

/-! Finite relations versus ALL relations: a finite presentation produces an
actual group-theoretic splitting at one later ordinary shell. This does not
assume that finitely generated implies finitely presented, and it does not
assert a geometric retraction or a collar. -/
noncomputable section
open Set Topology
open scoped Classical
namespace RauzyN4.FinitePresentationLift
open TerminalShellExhaustion TerminalGeneratorShell TerminalFiniteRelations
set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 8000000

/-- A finite set normally generates the ENTIRE kernel. One stage killing
that set kills the kernel, not just a chosen finite batch of words. -/
theorem normal_kernel_captured {G H : Type*} [Group G] [Group H]
    {J : Type*} {F : J → Type*} [∀ j, Group (F j)]
    (q0 : G →* H) (m : ∀ j, G →* F j) (q : ∀ j, F j →* H)
    (hc : ∀ j x, q j (m j x) = q0 x)
    (hkill : ∀ S : Set G, S.Finite → S ⊆ q0.ker → ∃ j, ∀ x ∈ S, m j x = 1)
    (hN : q0.ker.IsFinitelyNormallyGenerated) :
    ∃ j, (m j).ker = q0.ker := by
  obtain ⟨S,hS,hSN⟩ := hN
  have hsub : S ⊆ q0.ker := hSN ▸ Subgroup.subset_normalClosure
  obtain ⟨j,hj⟩ := hkill S hS hsub
  refine ⟨j,le_antisymm ?_ ?_⟩
  · intro x hx
    change q0 x = 1
    rw [← hc j x,show m j x = 1 from hx,map_one]
  · rw [← hSN]
    exact Subgroup.normalClosure_le_normal (fun x hx => hj x hx)

/-- A finitely PRESENTED target lifts to one stage from finite relation
capture and a surjective source map. The section and its left inverse are
constructed using the presentation; no split-map premise is assumed. -/
theorem finitely_presented_target_splits {G H : Type*} [Group G] [Group H]
    [Group.IsFinitelyPresented H] {J : Type*} {F : J → Type*} [∀ j, Group (F j)]
    (q0 : G →* H) (hq0 : Function.Surjective q0)
    (m : ∀ j, G →* F j) (q : ∀ j, F j →* H)
    (hc : ∀ j x, q j (m j x) = q0 x)
    (hkill : ∀ S : Set G, S.Finite → S ⊆ q0.ker → ∃ j, ∀ x ∈ S, m j x = 1) :
    ∃ j, ∃ s : H →* F j, Function.LeftInverse (q j) s := by
  classical
  obtain ⟨n,φ,hφ,hφN⟩ := (inferInstance : Group.IsFinitelyPresented H).out
  have hgens (a : Fin n) : ∃ g : G, q0 g = φ (FreeGroup.of a) := hq0 _
  choose g hg using hgens
  let ψ : FreeGroup (Fin n) →* G := FreeGroup.lift g
  have hψ : q0.comp ψ = φ := by
    apply FreeGroup.lift.symm.injective
    funext a
    change q0 (ψ (FreeGroup.of a)) = φ (FreeGroup.of a)
    rw [show ψ (FreeGroup.of a) = g a from FreeGroup.lift_apply_of]
    exact hg a
  obtain ⟨R,hR,hRN⟩ := hφN
  have hRker : R ⊆ φ.ker := hRN ▸ Subgroup.subset_normalClosure
  have hSker : ψ '' R ⊆ q0.ker := by
    rintro x ⟨r,hr,rfl⟩
    change q0 (ψ r) = 1
    have hh := DFunLike.congr_fun hψ r
    exact hh.trans (hRker hr)
  obtain ⟨j,hj⟩ := hkill (ψ '' R) (hR.image ψ) hSker
  let f : FreeGroup (Fin n) →* F j := (m j).comp ψ
  have hker : φ.ker ≤ f.ker := by
    rw [← hRN]
    exact Subgroup.normalClosure_le_normal (fun r hr => hj _ ⟨r,hr,rfl⟩)
  let s : H →* F j := φ.liftOfSurjective hφ ⟨f,hker⟩
  have hs (w : FreeGroup (Fin n)) : s (φ w) = f w := by
    exact φ.liftOfRightInverse_comp_apply (Function.surjInv hφ)
      (Function.rightInverse_surjInv hφ) ⟨f,hker⟩ w
  refine ⟨j,s,?_⟩
  intro y
  obtain ⟨w,rfl⟩ := hφ y
  rw [hs]
  exact (hc j (ψ w)).trans (DFunLike.congr_fun hψ w)

section ActualShells
variable {U : Set stablePlane} (E : Exhaustion U) (i k : ℕ)
    (b : ↥(window U (E.carrier i) (E.carrier k)))

abbrev Stage := {j : ℕ // k ≤ j}

abbrev StageGroup (j : Stage k) :=
  FundamentalGroup ↥(window U (E.carrier i) (E.carrier j.val))
    (windowMap E i k j.val j.property b)

def tailMap : FundamentalGroup ↥(window U (E.carrier i) (E.carrier k)) b →*
    FundamentalGroup ↥(U \ E.carrier i) b.val :=
  FundamentalGroup.map (⟨Subtype.val,continuous_subtype_val⟩ :
    C(↥(window U (E.carrier i) (E.carrier k)),↥(U \ E.carrier i))) b

def stageMap (j : Stage k) :
    FundamentalGroup ↥(window U (E.carrier i) (E.carrier k)) b →* StageGroup E i k b j :=
  FundamentalGroup.map (windowMap E i k j.val j.property) b

def stageTailMap (j : Stage k) : StageGroup E i k b j →*
    FundamentalGroup ↥(U \ E.carrier i) b.val :=
  FundamentalGroup.map (⟨Subtype.val,continuous_subtype_val⟩ :
    C(↥(window U (E.carrier i) (E.carrier j.val)),↥(U \ E.carrier i)))
    (windowMap E i k j.val j.property b)

theorem stage_naturality (j : Stage k)
    (g : FundamentalGroup ↥(window U (E.carrier i) (E.carrier k)) b) :
    stageTailMap E i k b j (stageMap E i k b j g) = tailMap E i k b g := by
  obtain ⟨p,rfl⟩ := Path.Homotopic.Quotient.mk_surjective g
  change Path.Homotopic.Quotient.mk
    ((p.map (windowMap E i k j.val j.property).continuous).map continuous_subtype_val) =
    Path.Homotopic.Quotient.mk (p.map continuous_subtype_val)
  apply congrArg Path.Homotopic.Quotient.mk
  apply Path.ext
  rfl

/-- Finite group words are lifted to actual based paths, their original tail
nullhomotopies to a single compact ordinary window. -/
theorem finite_kernel_relations (S : Set (FundamentalGroup ↥(window U (E.carrier i) (E.carrier k)) b))
    (hS : S.Finite) (hSK : S ⊆ (tailMap E i k b).ker) :
    ∃ j : Stage k, ∀ g ∈ S, stageMap E i k b j g = 1 := by
  classical
  letI : Finite ↥S := hS.to_subtype
  have hrep (g : ↥S) : ∃ p : Path b b, Path.Homotopic.Quotient.mk p = g.val :=
    Path.Homotopic.Quotient.mk_surjective g.val
  choose p hp using hrep
  have hnull (g : ↥S) : ((p g).map continuous_subtype_val).Homotopic
      ((Path.refl b).map continuous_subtype_val) := by
    apply Path.Homotopic.Quotient.eq.mp
    have hh : tailMap E i k b (Path.Homotopic.Quotient.mk (p g)) = 1 := by
      rw [hp g]
      exact hSK g.property
    exact hh
  obtain ⟨j,hkj,hj⟩ := finite_relations_in_one_later_shell E i k b p (fun _ => Path.refl b) hnull
  refine ⟨⟨j,hkj⟩,?_⟩
  intro g hg
  have hpath := Path.Homotopic.Quotient.eq.mpr (hj ⟨g,hg⟩)
  change stageMap E i k b ⟨j,hkj⟩ (Path.Homotopic.Quotient.mk (p ⟨g,hg⟩)) = 1 at hpath
  have he : (Path.Homotopic.Quotient.mk (p ⟨g,hg⟩) :
      FundamentalGroup ↥(window U (E.carrier i) (E.carrier k)) b) = g := hp ⟨g,hg⟩
  rwa [he] at hpath

/-- This is equality of the SAME source kernels, uniformly for all source
loops. It does not claim that the later stage has no new independent kernel. -/
theorem actual_same_kernel_at_one_stage
    (hN : (tailMap E i k b).ker.IsFinitelyNormallyGenerated) :
    ∃ j : Stage k, (stageMap E i k b j).ker = (tailMap E i k b).ker :=
  normal_kernel_captured (tailMap E i k b) (stageMap E i k b) (stageTailMap E i k b)
    (stage_naturality E i k b) (finite_kernel_relations E i k b) hN

/-- Actual algebraic retraction onto the ENTIRE tail group, conditional only
on a finite presentation and surjectivity already provided by generator capture.
It is not a spatial deformation retraction or Scott core. -/
theorem actual_finitely_presented_tail_splits
    [Group.IsFinitelyPresented (FundamentalGroup ↥(U \ E.carrier i) b.val)]
    (hs : Function.Surjective (tailMap E i k b)) :
    ∃ j : Stage k, ∃ s : FundamentalGroup ↥(U \ E.carrier i) b.val →* StageGroup E i k b j,
      Function.LeftInverse (stageTailMap E i k b j) s :=
  finitely_presented_target_splits (tailMap E i k b) hs (stageMap E i k b)
    (stageTailMap E i k b) (stage_naturality E i k b) (finite_kernel_relations E i k b)

end ActualShells
/-- The source epimorphism is obtained from the ALREADY PROVED geometric
capture, not requested from the caller. Finite presentation at one basepoint
is transported along the actual path to the carried anchor. -/
theorem captured_tail_has_group_section {U : Set stablePlane} (E : Exhaustion U)
    (i : ℕ) (b : ↥(U \ E.carrier i))
    [Group.IsFinitelyPresented (FundamentalGroup ↥(U \ E.carrier i) b)] :
    ∃ a : ↥(U \ E.carrier i), ∃ ha : a ∈ window U (E.carrier i) (E.carrier (i+1)),
      Joined b a ∧ ∃ j : Stage (i+1),
        ∃ s : FundamentalGroup ↥(U \ E.carrier i) a →* StageGroup E i (i+1) ⟨a,ha⟩ j,
          Function.LeftInverse (stageTailMap E i (i+1) ⟨a,ha⟩ j) s := by
  obtain ⟨a,ha,hba,hs⟩ := E.captures i b
  letI : Group.IsFinitelyPresented (FundamentalGroup ↥(U \ E.carrier i) a) :=
    Group.IsFinitelyPresented.equiv (FundamentalGroup.fundamentalGroupMulEquivOfPath hba.somePath)
  have hsurj : Function.Surjective (tailMap E i (i+1) ⟨a,ha⟩) := by
    intro g
    obtain ⟨x,hx⟩ := hs ha g
    obtain ⟨p,rfl⟩ := Path.Homotopic.Quotient.mk_surjective x
    refine ⟨Path.Homotopic.Quotient.mk p,?_⟩
    rw [FiniteLoopCore.inclusionPi1,FundamentalGroup.mapOfEq_apply,
      Path.Homotopic.Quotient.cast_rfl_rfl,← Path.Homotopic.Quotient.mk_map] at hx
    change Path.Homotopic.Quotient.mk (p.map continuous_subtype_val) = g
    exact hx
  obtain ⟨j,s,hsection⟩ := actual_finitely_presented_tail_splits E i (i+1) ⟨a,ha⟩ hsurj
  exact ⟨a,ha,hba,j,s,hsection⟩

end RauzyN4.FinitePresentationLift

section ExactConsumers
open Set Topology
open RauzyN4 TerminalShellExhaustion TerminalGeneratorShell FinitePresentationLift
set_option autoImplicit false
example {U : Set stablePlane} (E : Exhaustion U) (i k : ℕ)
    (b : ↥(window U (E.carrier i) (E.carrier k)))
    (hN : (tailMap E i k b).ker.IsFinitelyNormallyGenerated) :
    ∃ j : Stage k, (stageMap E i k b j).ker = (tailMap E i k b).ker :=
  actual_same_kernel_at_one_stage E i k b hN

example {U : Set stablePlane} (E : Exhaustion U) (i k : ℕ)
    (b : ↥(window U (E.carrier i) (E.carrier k)))
    [Group.IsFinitelyPresented (FundamentalGroup ↥(U \ E.carrier i) b.val)]
    (hs : Function.Surjective (tailMap E i k b)) :
    ∃ j : Stage k, ∃ s : FundamentalGroup ↥(U \ E.carrier i) b.val →* StageGroup E i k b j,
      Function.LeftInverse (stageTailMap E i k b j) s :=
  actual_finitely_presented_tail_splits E i k b hs

example {U : Set stablePlane} (E : Exhaustion U) (i : ℕ) (b : ↥(U \ E.carrier i))
    [Group.IsFinitelyPresented (FundamentalGroup ↥(U \ E.carrier i) b)] :
    ∃ a : ↥(U \ E.carrier i), ∃ ha : a ∈ window U (E.carrier i) (E.carrier (i+1)),
      Joined b a ∧ ∃ j : Stage (i+1),
        ∃ s : FundamentalGroup ↥(U \ E.carrier i) a →* StageGroup E i (i+1) ⟨a,ha⟩ j,
          Function.LeftInverse (stageTailMap E i (i+1) ⟨a,ha⟩ j) s :=
  captured_tail_has_group_section E i b
end ExactConsumers

set_option Elab.async false
set_option maxHeartbeats 0
open Lean Elab Command in
run_cmd do
  let targets : List Name := [`RauzyN4.FinitePresentationLift.normal_kernel_captured,
    `RauzyN4.FinitePresentationLift.finitely_presented_target_splits,
    `RauzyN4.FinitePresentationLift.stage_naturality,
    `RauzyN4.FinitePresentationLift.finite_kernel_relations,
    `RauzyN4.FinitePresentationLift.actual_same_kernel_at_one_stage,
    `RauzyN4.FinitePresentationLift.actual_finitely_presented_tail_splits,
    `RauzyN4.FinitePresentationLift.captured_tail_has_group_section]
  let env ← getEnv
  for target in targets do
    let some ci := env.find? target | throwError "MISSING_LIFT_TARGET {target}"
    unless ci.isTheorem do throwError "LIFT_TARGET_NOT_THEOREM {target}"
    if ci.isUnsafe || ci.isPartial then throwError "UNSAFE_LIFT_TARGET {target}"
    let axs ← Lean.collectAxioms target
    for ax in axs do
      unless ax == `propext || ax == `Classical.choice || ax == `Quot.sound do
        throwError "UNPAID_LIFT_AXIOM {target}: {ax}"
    logInfo m!"LIFT_TARGET_ACCEPTED {target} :: {axs.toList}"
  logInfo m!"LIFT_TARGET_TOTAL {targets.length}"

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let mut count : Nat := 0
  for (name,info) in Lean.SMap.foldStage2 (fun acc n i => (n,i)::acc)
      ([] : List (Name × ConstantInfo)) env.constants do
    if "RauzyN4.FinitePresentationLift.".isPrefixOf name.toString then
      if info.isUnsafe || info.isPartial then throwError "UNSAFE_PARTIAL_LIFT_MATH {name}"
      count := count + 1
  logInfo m!"LIFT_CURRENT_DECLARATIONS {count}"
  logInfo "LIFT_UNSAFE_PARTIAL_MATH 0"
