import RauzyN4.BingTerminalCollarCarriers
import RauzyN4.BingSphereSideCalibration
import RauzyN4.BingPLSphereAmbientApproximants

/-! Recursion along one singular collar of the actual fixed-word boundary.
The chart constructed from a terminal sphere is used in selecting the next slab. -/
noncomputable section
open Set Metric Filter Topology
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear
open scoped ContinuousMap
namespace RauzyN4.BingTerminalHistory
open BingTerminalCollarSelection BingTerminalCollarCarriers
open BingOriginalDenseMarks BingActualFixedWordThreeColor R148ActualEuclideanBoundarySphere
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 5000000

local notation "A" => sphere (0 : E) 1
local notation "B" => fixedWordBoundary
local notation "e" => boundaryEmbedding

/-- Data carried into a selection, including its actual preceding ambient chart. -/
structure Frame (a : E) where
  core : Set E
  compact : IsCompact core
  connected : IsConnected core
  anchored : a ∈ core
  side : core ⊆ connectedComponentIn Bᶜ a
  topTime : unitInterval
  before : topTime < 1
  chart : E ≃ₜ E
  width : ℝ
  positive : 0 < width

def labels (n : ℕ) (i : Fin (n+1)) : S2 := sphereParameter i.val

/-- The disk windows, the physical collar crossings and the chart refer to
the very same terminal sphere. The carrier is common to all sphere labels. -/
structure Transition (a : E) (C : C(unitInterval × S2,E)) (b : ℕ → ℝ) (n : ℕ)
    (old new : Frame a) where
  outer : ℝ
  physical : ℝ
  physical_pos : 0 < physical
  physical_le : physical ≤ b n
  physical_width : physical ≤ old.width
  labels_separated : Pairwise (fun i j =>
    Disjoint (ball (e (labels n i)) physical) (ball (e (labels n j)) physical))
  chosen : ControlledStage e a (labels n) C old.topTime old.core old.chart
    (min (b n) old.width) outer physical (b n)
  atTopTime : new.topTime = chosen.stage.upper
  accumulated : chosen.stage.protection ∪ chosen.stage.terminal ⊆ new.core
  tube_descends : new.width ≤ old.width
  tube : ∀ y ∈ B, thickening new.width B ⊆ connectedComponentIn chosen.stage.terminalᶜ y
  sphere_image : new.chart '' A = chosen.stage.terminal
  trace : Set (S2 × unitInterval)
  compact : IsCompact trace
  connected : IsConnected trace
  on_terminal : trace ⊆
    (slabMap C chosen.lower chosen.stage.upper chosen.stage.upper_after.le (ContinuousMap.id S2))
      ⁻¹' chosen.stage.terminal
  crosses : ∀ q : S2, ∃ t, (q,t) ∈ trace
  separates : Separates trace (range (fun q : S2 => (q,(0 : unitInterval))))
    (range (fun q : S2 => (q,(1 : unitInterval))))
  ticks : Fin (n+1) → unitInterval
  marked_member : ∀ i, (labels n i,ticks i) ∈ trace
  marked_value : ∀ i, new.chart (labels n i : E) =
    slabMap C chosen.lower chosen.stage.upper chosen.stage.upper_after.le
      (ContinuousMap.id S2) (labels n i,ticks i)
  inverse_mark : ∀ i, dist (new.chart.symm (e (labels n i))) (labels n i : E) < b n

theorem exists_transition (a : E) (ha : a ∈ Bᶜ) (C : C(unitInterval × S2,E))
    (hEnd : ∀ q, C (1,q) = e q)
    (hSide : ∀ t q, t < 1 → C (t,q) ∈ connectedComponentIn Bᶜ a)
    (b : ℕ → ℝ) (hb : ∀ n, 0 < b n) (n : ℕ) (old : Frame a) :
    ∃ new : Frame a, Nonempty (Transition a C b n old new) := by
  classical
  letI : SimplyConnectedSpace S2 := sphereTwoSimplyConnectedSpace
  letI : LocallyPathConnectedSpace S2 :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 2)) S2
  have ha' : a ∈ (range e)ᶜ := fixedWordBoundary_eq_embedding_range ▸ ha
  have distinct : Function.Injective (labels n) := sphereParameter_injective.comp Fin.val_injective
  obtain ⟨r,hr,hdis,haB⟩ := exists_root_window_radius e
    boundaryEmbedding_isClosedEmbedding.isEmbedding a ha' (labels n) distinct
  let h := min (min (b n) old.width) r
  have hh : 0 < h := lt_min (lt_min (hb n) old.positive) hr
  obtain ⟨s⟩ := exists_fixed_word_controlled_stage a ha (labels n) C hEnd hSide
    old.topTime old.before old.core old.compact old.connected old.anchored old.side old.chart
    (lt_min (hb n) old.positive) hr hh (hb n) hdis haB
  let f := slabMap C s.lower s.stage.upper s.stage.upper_after.le (ContinuousMap.id S2)
  obtain ⟨M,hMc,hMconn,hMT,hCross,hMsep,_,_,_,hClose⟩ := s.carriers (ContinuousMap.id S2)
  choose t ht using hCross
  let x (i : Fin (n+1)) := f (labels n i,t (labels n i))
  have hx (i : Fin (n+1)) : x i ∈ s.stage.terminal := hMT (ht _)
  have hBall (i : Fin (n+1)) : x i ∈ ball (e (labels n i)) r :=
    (hClose (labels n i,t (labels n i))).2.1.trans_le (min_le_right _ _)
  have hxInj : Function.Injective x := by
    intro i j he
    by_contra hn
    exact disjoint_left.mp (hdis hn) (hBall i) (he ▸ hBall j)
  obtain ⟨H,hH⟩ := BingPLSphereAmbientApproximants.exists_ambient_homeomorph_image_unit_sphere
    s.stage.isPLSphere
  obtain ⟨J,hJ,hAt,_⟩ := BingParametrizedDenseApproximants.exists_reparametrized_ambient_sphere
    H (labels n) x distinct hxInj (fun i => hH.symm ▸ hx i)
  have him : J '' A = s.stage.terminal := hJ.trans hH
  have away (i : Fin (n+1)) : J.symm (e (labels n i)) ∉ A := by
    intro hi
    have hT : e (labels n i) ∈ s.stage.terminal := him ▸
      ⟨J.symm (e (labels n i)),hi,J.apply_symm_apply _⟩
    exact connectedComponentIn_subset _ _ (s.stage.terminal_subset hT).1 (mem_range_self _)
  obtain ⟨g,hfix,hcal⟩ := BingSphereSideCalibration.exists_fixed_sphere_finite_recenter
    (fun i => J.symm (e (labels n i))) (fun i => (labels n i : E))
    (J.symm.injective.comp (boundaryEmbedding_injective.comp distinct)) away
    (fun i => (labels n i).property) (hb n)
  let G := g.symm.trans J
  have hG : EqOn G J A := by
    intro z hz
    change J (g.symm z) = J z
    exact congrArg J (g.injective ((g.apply_symm_apply z).trans (hfix hz).symm))
  obtain ⟨Q,d,hQc,hQconn,haQ,hQs,hacc,hd,hwidth,htube⟩ :=
    s.stage.exists_successor_protection ha' old.anchored old.positive
  let new : Frame a := ⟨Q,hQc,hQconn,haQ,fixedWordBoundary_eq_embedding_range.symm ▸ hQs,
    s.stage.upper,s.stage.upper_before,G,d,hd⟩
  refine ⟨new,⟨{
    outer := r, physical := h, physical_pos := hh, physical_le := (min_le_left _ _).trans (min_le_left _ _),
    physical_width := (min_le_left _ _).trans (min_le_right _ _),
    labels_separated := fun _ _ hn => (hdis hn).mono
      (ball_subset_ball (min_le_right _ _)) (ball_subset_ball (min_le_right _ _)),
    chosen := s, atTopTime := rfl, accumulated := hacc, tube_descends := hwidth,
    tube := fixedWordBoundary_eq_embedding_range.symm ▸ htube,
    sphere_image := hG.image_eq.trans him, trace := M, compact := hMc, connected := hMconn,
    on_terminal := hMT, crosses := fun q => ⟨t q,ht q⟩, separates := hMsep,
    ticks := fun i => t (labels n i), marked_member := fun i => ht _, marked_value := ?_,
    inverse_mark := hcal }⟩⟩
  intro i
  exact (hG (labels n i).property).trans (hAt i)

/-- An actual infinite history selected from the certified filling input. -/
theorem exists_terminal_history (a : E) (ha : a ∈ Bᶜ) (b : ℕ → ℝ) (hb : ∀ n, 0 < b n) :
    ∃ (C : C(unitInterval × S2,E)) (F : ℕ → Frame a),
      (∀ q, C (1,q) = e q) ∧
      (∀ t q, t < 1 → C (t,q) ∈ connectedComponentIn Bᶜ a) ∧
      Nonempty (∀ n, Transition a C b n (F n) (F (n+1))) := by
  obtain ⟨C,hEnd,hSide⟩ := exists_fixed_word_terminal_collar a ha
  choose step hstep using fun n old => exists_transition a ha C hEnd hSide b hb n old
  let start : Frame a := ⟨{a},isCompact_singleton,isConnected_singleton,mem_singleton _,
    singleton_subset_iff.mpr (mem_connectedComponentIn ha),0,zero_lt_one,Homeomorph.refl _,1,zero_lt_one⟩
  let F : ℕ → Frame a := fun n => Nat.rec start (fun i old => step i old) n
  exact ⟨C,F,hEnd,hSide,⟨fun n => Classical.choice (hstep n (F n))⟩⟩

/-- Later stages lie in the boundary component of each preceding sphere;
the earlier terminals all belong to the physically protected history. -/
theorem ordered_history {a : E} {C : C(unitInterval × S2,E)} {b : ℕ → ℝ}
    {F : ℕ → Frame a} (s : ∀ n, Transition a C b n (F n) (F (n+1))) :
    let T := fun n => (s n).chosen.stage.terminal
    Pairwise (fun i j => Disjoint (T i) (T j)) ∧
      ∀ i j, i < j → T i ⊆ (F j).core ∧
        (∀ y ∈ B, T j ⊆ connectedComponentIn (T i)ᶜ y) ∧
        (s i).chosen.stage.upper < (s j).chosen.lower := by
  let T := fun n => (s n).chosen.stage.terminal
  have monoC : Monotone (fun n => (F n).core) := monotone_nat_of_le_succ fun n z hz =>
    (s n).accumulated (Or.inl ((s n).chosen.stage.protection_contains (Or.inl hz)))
  have anti : Antitone (fun n => (F n).width) :=
    antitone_nat_of_succ_le fun n => (s n).tube_descends
  have times : StrictMono (fun n => (F n).topTime) := strictMono_nat_of_lt_succ fun n => by
    rw [(s n).atTopTime]
    exact (s n).chosen.lower_after.trans (s n).chosen.stage.upper_after
  have all (i j : ℕ) (hij : i < j) : T i ⊆ (F j).core ∧
      (∀ y ∈ B, T j ⊆ connectedComponentIn (T i)ᶜ y) ∧
        (s i).chosen.stage.upper < (s j).chosen.lower := by
    refine ⟨(fun z hz => monoC (Nat.succ_le_of_lt hij) ((s i).accumulated (Or.inr hz))),?_,?_⟩
    · intro y hy z hz
      have h := ((s j).chosen.stage.terminal_subset hz).2
      rw [← fixedWordBoundary_eq_embedding_range] at h
      apply (s i).tube y hy
      exact thickening_mono ((min_le_right _ _).trans (anti (Nat.succ_le_of_lt hij))) _ h
    · rw [← (s i).atTopTime]
      exact (times.monotone (Nat.succ_le_of_lt hij)).trans_lt (s j).chosen.lower_after
  have dis (i j : ℕ) (hij : i < j) : Disjoint (T i) (T j) := by
    apply disjoint_left.mpr
    intro x hi hj
    exact (s j).chosen.stage.separates_protection.right_subset_compl
      ((s j).chosen.stage.protection_contains (Or.inl ((all i j hij).1 hi))) hj
  exact ⟨fun i j h => (lt_or_gt_of_ne h).elim (dis i j) (fun h' => (dis j i h').symm),all⟩

/-- The same ambient maps hit every prescribed dense mark at all sufficiently
late stages. Both current charts and the preceding inverse chart are explicit. -/
theorem eventually_fits {a : E} {C : C(unitInterval × S2,E)} {b : ℕ → ℝ}
    {F : ℕ → Frame a} (s : ∀ n, Transition a C b n (F n) (F (n+1)))
    (hb : Tendsto b atTop (𝓝 0)) (i : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop,
      dist ((F (n+1)).chart (sphereParameter i)) (mark i : E) < ε ∧
      dist ((F (n+1)).chart.symm (mark i : E)) (sphereParameter i : E) < ε ∧
      dist ((F n).chart.symm ((F (n+1)).chart (sphereParameter i))) ((F n).chart.symm (mark i)) < ε := by
  filter_upwards [eventually_ge_atTop i,hb.eventually_lt_const hε] with n hn heps
  let j : Fin (n+1) := ⟨i,Nat.lt_succ_of_le hn⟩
  have h := (s n).chosen.close _ (slabTime_bounds _ _ (s n).chosen.stage.upper_after.le
    ((s n).ticks j)).1 (labels n j)
  have hval := (s n).marked_value j
  change (F (n+1)).chart (sphereParameter i) = _ at hval
  refine ⟨?_,((s n).inverse_mark j).trans heps,?_⟩
  · rw [hval]
    exact (h.1.trans_le (s n).physical_le).trans heps
  · rw [hval]
    exact h.2.trans heps

end RauzyN4.BingTerminalHistory
