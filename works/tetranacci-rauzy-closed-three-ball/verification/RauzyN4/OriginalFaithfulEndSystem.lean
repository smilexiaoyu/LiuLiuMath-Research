import RauzyN4.OriginalFaithfulCoreCertified

/-!
A recursively chosen family of faithful compact cores in the actual
original ends. Each next original stage lies beyond the support of every
current core. Thus the resulting actual tails are nested and cofinal,
and the intervening faithful cores are disjoint. This construction does
not identify these cores with the earlier fixed-root filled exhaustion.
-/
noncomputable section
open Set Topology Classical
open scoped ContinuousMap
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear

namespace RauzyN4.OriginalFaithfulEndSystem

open SphericalCoreDomains FiniteCapDecomposition OriginalPLSurfaceCore OriginalSurfaceCoreExhaustion
open OriginalComplementComponents OriginalIncompressibleEndSurfaces
open OriginalLayerPolyhedron OriginalRelativeLayerSource OriginalClosedSideGeometry
open OriginalRegionLayerGeometry OriginalRootNormalMinimalCore
open GeometricEngulfingGoal

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000
local instance : DecidableEq R3Coordinates := Classical.decEq _
local instance : LocallyPathConnectedSpace SphereThree :=
  ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 3)) SphereThree

structure Stage (O : Set SphereThree) (hO : ControlledDomain O)
    (p : SphereThree) (hp : p ∉ O) (n : ℕ) where
  base : ∀ i : Index O, surface (sequence O hO p hp n) i
  core : ∀ i : Index O, Result O hO p hp n i (base i)
  supportStage : ℕ
  stage_le : n ≤ supportStage
  support_le : ∀ i, (core i).supportStage ≤ supportStage

theorem exists_stage
    (O : Set SphereThree) (hO : ControlledDomain O) (p : SphereThree) (hp : p ∉ O)
    (n : ℕ) (h : ∀ i : Index O, ∀ b : surface (sequence O hO p hp n) i,
      Nonempty (Result O hO p hp n i b)) : Nonempty (Stage O hO p hp n) := by
  letI := OriginalFiniteEnds.actualComplementFinite O hO
  letI : Fintype (Index O) := Fintype.ofFinite _
  let base (i : Index O) : surface (sequence O hO p hp n) i :=
    ⟨(surface_nonempty (sequence O hO p hp n) i).choose,
      (surface_nonempty (sequence O hO p hp n) i).choose_spec⟩
  let core (i : Index O) : Result O hO p hp n i (base i) :=
    Classical.choice (h i (base i))
  let K := max n (Finset.univ.sup (fun i => (core i).supportStage))
  exact ⟨{
    base := base
    core := core
    supportStage := K
    stage_le := le_max_left _ _
    support_le := fun i =>
      (Finset.le_sup (f := fun i => (core i).supportStage) (Finset.mem_univ i)).trans
        (le_max_right _ _)
  }⟩

structure System (O : Set SphereThree) (hO : ControlledDomain O)
    (p : SphereThree) (hp : p ∉ O) where
  stage : ℕ → ℕ
  step : ∀ j, Stage O hO p hp (stage j)
  next_eq : ∀ j, stage (j + 1) = (step j).supportStage + 1

variable {O : Set SphereThree} {hO : ControlledDomain O} {p : SphereThree}
  {hp : p ∉ O}

abbrev System.core (d : System O hO p hp) (j : ℕ) (i : Index O) := (d.step j).core i
def System.original (d : System O hO p hp) (j : ℕ) (i : Index O) : Set SphereThree :=
  (d.core j i).originalCarrier
def System.tail (d : System O hO p hp) (j : ℕ) (i : Index O) : Set SphereThree :=
  closedEndBranch (sequence O hO p hp (d.stage j)) i \ d.original j i

theorem System.stage_strict (d : System O hO p hp) : StrictMono d.stage := by
  apply strictMono_nat_of_lt_succ
  intro j
  rw [d.next_eq]
  exact Nat.lt_succ_of_le (d.step j).stage_le

theorem System.index_le_stage (d : System O hO p hp) (j : ℕ) : j ≤ d.stage j := by
  induction j with
  | zero => exact Nat.zero_le _
  | succ j ih => exact (Nat.succ_le_succ ih).trans (d.stage_strict (Nat.lt_succ_self j))

theorem System.support_before_next (d : System O hO p hp) (j : ℕ) :
    (d.step j).supportStage < d.stage (j + 1) := by
  rw [d.next_eq]
  exact Nat.lt_succ_self _

theorem System.original_support (d : System O hO p hp) (j : ℕ) (i : Index O) :
    d.original j i ⊆ OriginalCompactLayer.carrier
      (sequence O hO p hp (d.stage j))
      (sequence O hO p hp (d.step j).supportStage) i := by
  rintro x ⟨y, hy, rfl⟩
  exact OriginalLayerExhaustion.layer_mono_later O hO p hp (d.stage j)
    ((d.step j).support_le i) i ((d.core j i).support hy)

theorem System.original_bijective (d : System O hO p hp) (j : ℕ) (i : Index O)
    (x : d.original j i) :
    Function.Bijective (FundamentalGroup.map (d.core j i).originalInclusion x) :=
  (d.core j i).original_bijective x

theorem System.original_compact (d : System O hO p hp) (j : ℕ) (i : Index O) :
    IsCompact (d.original j i) := (d.core j i).original_compact

theorem System.tail_pathConnected (d : System O hO p hp) (j : ℕ) (i : Index O) :
    IsPathConnected (d.tail j i) := (d.core j i).original_tail_pathConnected

/-- A later original closed end lies wholly past every earlier selected
core. Both inclusions are in the original sphere. -/
theorem System.later_branch_subset_tail (d : System O hO p hp)
    {j k : ℕ} (hjk : j < k) (i : Index O) :
    closedEndBranch (sequence O hO p hp (d.stage k)) i ⊆ d.tail j i := by
  have hsk : (d.step j).supportStage < d.stage k :=
    (d.support_before_next j).trans_le (d.stage_strict.monotone (Nat.succ_le_of_lt hjk))
  intro x hx
  have hx' : x ∈ closure (regionOf (sequence O hO p hp (d.stage k)) i) ∩ O := by
    simpa only [closedEndBranch_eq_original_relative_closure] using hx
  have hr : x ∈ regionOf (sequence O hO p hp (d.step j).supportStage) i :=
    later_ambient_closure_inside _ _ (OriginalLayerExhaustion.strict_nested O hO p hp hsk) i hx'.1
  refine ⟨?_, ?_⟩
  · rw [closedEndBranch_eq_original_relative_closure]
    exact ⟨subset_closure (OriginalEndResolution.region_antitone O
      (sequence_mono O hO p hp (d.step j).stage_le) i hr), hx'.2⟩
  · intro hA
    exact (d.original_support j i hA).2 hr

theorem System.tail_antitone (d : System O hO p hp) (i : Index O) :
    Antitone (fun j => d.tail j i) := by
  intro j k hjk
  rcases lt_or_eq_of_le hjk with h | rfl
  · exact fun _ hx => d.later_branch_subset_tail h i hx.1
  · exact Subset.rfl

theorem System.original_pairwise_disjoint (d : System O hO p hp) (i : Index O) :
    Pairwise (fun j k => Disjoint (d.original j i) (d.original k i)) := by
  have ordered {j k : ℕ} (h : j < k) : Disjoint (d.original j i) (d.original k i) := by
    apply Set.disjoint_left.mpr
    intro x hx hy
    exact (d.later_branch_subset_tail h i ((d.core k i).originalInside hy)).2 hx
  intro j k hne
  rcases lt_or_gt_of_ne hne with h | h
  · exact ordered h
  · exact (ordered h).symm

/-- One stage works for every original end. In particular the actual
tails escape every compact subset of the original open domain. -/
theorem System.tails_eventually_avoid_compact (d : System O hO p hp)
    (K : Set SphereThree) (hK : IsCompact K) (hKO : K ⊆ O) :
    ∃ j : ℕ, ∀ k : ℕ, j ≤ k → ∀ i : Index O, Disjoint K (d.tail k i) := by
  obtain ⟨j, hj⟩ := sequence_compact_cofinal O hO p hp K hK hKO
  refine ⟨j, ?_⟩
  intro k hjk i
  apply Set.disjoint_left.mpr
  intro x hx ht
  exact (branchSubsetExterior (sequence O hO p hp (d.stage k)) i ht.1).2
    (interior_mono (sequence_mono O hO p hp (hjk.trans (d.index_le_stage k))) (hj hx))

/-- No compatible selection, nesting, cofinality, normal generation,
compression operation or group faithfulness is requested as an input. -/
theorem exists_system (O : Set SphereThree) (hO : ControlledDomain O)
    (p : SphereThree) (hp : p ∉ O) (hSF : ChartwiseSphereFilling O)
    (hno : ¬ BallEngulfing O p) : Nonempty (System O hO p hp) := by
  obtain ⟨N, hN⟩ := OriginalFaithfulCoreCertified.all_original_results O hO p hp hSF hno
  let J := {n : ℕ // N ≤ n}
  let chooseStep (n : J) : Stage O hO p hp n.val :=
    Classical.choice (exists_stage O hO p hp n.val (hN n.val n.property))
  let advance (n : J) : J :=
    ⟨(chooseStep n).supportStage + 1,
      n.property.trans (Nat.le_succ_of_le (chooseStep n).stage_le)⟩
  let a : ℕ → J := fun j => Nat.rec (⟨N, le_rfl⟩ : J) (fun _ n => advance n) j
  exact ⟨{
    stage := fun j => (a j).val
    step := fun j => chooseStep (a j)
    next_eq := fun _ => rfl
  }⟩

end RauzyN4.OriginalFaithfulEndSystem
