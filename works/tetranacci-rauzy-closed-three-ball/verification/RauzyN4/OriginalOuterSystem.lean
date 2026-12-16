import RauzyN4.OriginalWholeLayerCore

/-! A recursively compatible family of actual outer-filled cores.  Each
step contains a whole original layer.  The next source stage is chosen
strictly past the support stage of EVERY current end core. -/
noncomputable section
open Set Topology Classical
open scoped ContinuousMap
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear
namespace RauzyN4.OriginalOuterSystem
open SphericalCoreDomains OriginalPLSurfaceCore OriginalSurfaceCoreExhaustion
open OriginalComplementComponents OriginalLayerPolyhedron OriginalRelativeLayerSource
open OriginalClosedSideGeometry OriginalSphereConfinementGoal OriginalLayerRootGerm
open OriginalIncompressibleEndSurfaces OriginalEndPi1Goal OriginalLayerMaps
open MixedCoreGoal RelativeInnerCoreGoal RelativeOuterMinimal OriginalOuterFilledCore
open OriginalWholeLayerCore
set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
local instance : DecidableEq R3Coordinates := Classical.decEq _

structure System (O : Set SphereThree) (hO : ControlledDomain O) (p : SphereThree)
    (hp : p ∉ O) (m : ℕ) where
  stage : ℕ → ℕ
  stage_zero_after : m < stage 0
  step : ∀ j, Step O hO p hp m (stage j)
  next_eq : ∀ j, stage (j + 1) = (step j).supportStage + 1

variable {O : Set SphereThree} {hO : ControlledDomain O} {p : SphereThree}
variable {hp : p ∉ O} {m : ℕ}

abbrev System.core (d : System O hO p hp m) (j : ℕ) (i : Index O) := (d.step j).core i
abbrev System.seed (d : System O hO p hp m) (j : ℕ) (i : Index O) := (d.step j).seed i
abbrev System.supportStage (d : System O hO p hp m) (j : ℕ) := (d.step j).supportStage
def System.original (d : System O hO p hp m) (j : ℕ) (i : Index O) : Set SphereThree :=
  coordinateChart p '' (d.core j i).carrier

theorem System.stage_strict (d : System O hO p hp m) : StrictMono d.stage := by
  apply strictMono_nat_of_lt_succ
  intro j
  rw [d.next_eq]
  exact Nat.lt_succ_of_le (d.step j).stage_le

theorem System.stage_after (d : System O hO p hp m) (j : ℕ) : m < d.stage j :=
  lt_of_lt_of_le d.stage_zero_after (d.stage_strict.monotone (Nat.zero_le j))

theorem System.index_le_stage (d : System O hO p hp m) (j : ℕ) : j ≤ d.stage j := by
  induction j with
  | zero => exact Nat.zero_le _
  | succ j ih =>
    exact (Nat.succ_le_succ ih).trans (d.stage_strict (Nat.lt_succ_self j))

theorem System.support_before_next (d : System O hO p hp m) (j : ℕ) :
    d.supportStage j < d.stage (j + 1) := by
  rw [d.next_eq]
  exact Nat.lt_succ_self _

theorem System.contains (d : System O hO p hp m) (j : ℕ) (i : Index O) :
    coordinateCarrier (sequence O hO p hp m) (sequence O hO p hp (d.stage j)) i ⊆
      (d.core j i).carrier := (d.step j).contains i

theorem System.connected (d : System O hO p hp m) (j : ℕ) (i : Index O) :
    IsConnected (d.core j i).carrier := (d.step j).rooted i |>.connected

theorem System.root_protected (d : System O hO p hp m) (j : ℕ) (i : Index O) :
    Protected (rootCoordinates (sequence O hO p hp m) i) (d.core j i) :=
  (d.step j).rooted i |>.root_protected

theorem System.outer (d : System O hO p hp m) (j : ℕ) (i : Index O) :
    OuterIncompressible (by simp [R3Coordinates]) (d.core j i) := (d.step j).outer i

theorem System.filling (d : System O hO p hp m) (j : ℕ) (i : Index O) :
    RetainedChartFillings.ChartSphereFilling p (d.core j i).carrier := (d.step j).filling i

theorem System.cost_le (d : System O hO p hp m) (j : ℕ) (i : Index O) :
    cost (d.core j i) ≤ cost (d.seed j i) := (d.step j).cost_le i

theorem System.generation (d : System O hO p hp m) (j : ℕ) (i : Index O) :
    ∀ x : d.original j i, Function.Surjective (FundamentalGroup.map
      (ContinuousMap.inclusion (original_inside (sequence O hO p hp m) i (d.core j i))) x) :=
  (d.step j).generation i

theorem System.carrier_mono (d : System O hO p hp m) (i : Index O) :
    Monotone (fun j => (d.core j i).carrier) := by
  apply monotone_nat_of_le_succ
  intro j x hx
  exact d.contains (j + 1) i (OriginalLayerExhaustion.layer_mono_later O hO p hp m
    (d.support_before_next j).le i ((d.step j).support i hx))

theorem System.original_mono (d : System O hO p hp m) (i : Index O) :
    Monotone (fun j => d.original j i) :=
  fun _ _ h => image_mono (d.carrier_mono i h)

theorem System.coordinate_compact_cofinal (d : System O hO p hp m)
    (i : Index O) (K : Set R3Coordinates) (hK : IsCompact K)
    (hKE : K ⊆ endCoordinates (sequence O hO p hp m) i) :
    ∃ j, K ⊆ (d.core j i).carrier := by
  have him : coordinateChart p '' K ⊆ closedEndBranch (sequence O hO p hp m) i := by
    rintro x ⟨y, hy, rfl⟩
    exact hKE hy
  obtain ⟨n, _, hn⟩ := coordinate_compact_capture O hO p hp m i K hK him
  exact ⟨n, fun x hx => d.contains n i (OriginalLayerExhaustion.layer_mono_later O hO p hp m
    (d.index_le_stage n) i (hn hx))⟩

/-- Literal original compact sets are captured, including points on the
protected early boundary.  This is cofinality, not just a union of loops. -/
theorem System.original_compact_cofinal (d : System O hO p hp m)
    (i : Index O) (K : Set SphereThree) (hK : IsCompact K)
    (hKE : K ⊆ closedEndBranch (sequence O hO p hp m) i) :
    ∃ j, K ⊆ d.original j i := by
  obtain ⟨n, _, hn⟩ := OriginalLayerExhaustion.compact_capture O hO p hp m i K hK hKE
  refine ⟨n, hn.trans ?_⟩
  change OriginalCompactLayer.carrier (sequence O hO p hp m) (sequence O hO p hp n) i ⊆ _
  rw [← coordinate_image (sequence O hO p hp m) (sequence O hO p hp n) hp i]
  exact image_mono (fun x hx => d.contains n i (OriginalLayerExhaustion.layer_mono_later
    O hO p hp m (d.index_le_stage n) i hx))

theorem System.original_union (d : System O hO p hp m) (i : Index O) :
    (⋃ j, d.original j i) = closedEndBranch (sequence O hO p hp m) i := by
  apply Subset.antisymm
  · rintro x hx
    obtain ⟨j, hj⟩ := mem_iUnion.mp hx
    exact original_inside _ i (d.core j i) hj
  · intro x hx
    obtain ⟨j, hj⟩ := d.original_compact_cofinal i {x} isCompact_singleton
      (singleton_subset_iff.mpr hx)
    exact mem_iUnion.mpr ⟨j, hj (mem_singleton x)⟩

theorem System.coordinate_union (d : System O hO p hp m) (i : Index O) :
    (⋃ j, (d.core j i).carrier) = endCoordinates (sequence O hO p hp m) i := by
  apply Subset.antisymm
  · rintro x hx
    obtain ⟨j, hj⟩ := mem_iUnion.mp hx
    exact (d.core j i).inside hj
  · intro x hx
    obtain ⟨j, hj⟩ := d.coordinate_compact_cofinal i {x} isCompact_singleton
      (singleton_subset_iff.mpr hx)
    exact mem_iUnion.mpr ⟨j, hj (mem_singleton x)⟩

/-- All common stages and all actual core objects are constructed from the
paid tail filling and original finite generation. No compatible-choice
or cofinality premise is requested. -/
theorem exists_system
    (O : Set SphereThree) (hO : ControlledDomain O) (p : SphereThree) (hp : p ∉ O)
    (m : ℕ) (hfill : TailSphereFilling O hO p (sequence O hO p hp m)) :
    Nonempty (System O hO p hp m) := by
  obtain ⟨N, hmN, hcap⟩ := OriginalEndLayerGenerators.all_ends_uniform_capture O hO p hp m
  let J := {n : ℕ // N ≤ n}
  have available (n : J) : Nonempty (Step O hO p hp m n.val) :=
    exists_step O hO p hp m n.val (lt_of_lt_of_le hmN n.property) hfill (hcap n.val n.property)
  let chooseStep (n : J) : Step O hO p hp m n.val := Classical.choice (available n)
  let advance (n : J) : J :=
    ⟨(chooseStep n).supportStage + 1,
      n.property.trans (Nat.le_succ_of_le (chooseStep n).stage_le)⟩
  let a : ℕ → J := fun j => Nat.rec (⟨N, le_rfl⟩ : J) (fun _ n => advance n) j
  exact ⟨{
    stage := fun j => (a j).val
    stage_zero_after := hmN
    step := fun j => chooseStep (a j)
    next_eq := fun _ => rfl
  }⟩

end RauzyN4.OriginalOuterSystem
