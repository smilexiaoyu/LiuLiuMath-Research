import RauzyN4.BingCrossingWindowFamily
import RauzyN4.BingResidualMarkedMotion

/-! One recursion with crossing windows that contain both the old sphere
point and a preassigned ball about its actual boundary mark. -/
noncomputable section
open Set Metric Filter Topology DifferentialGeometry.Topology.PiecewiseLinear
open scoped ContinuousMap
namespace RauzyN4.BingLateCrossingMotion
open BingTerminalHistory BingTerminalCollarSelection BingTerminalCollarCarriers
open BingCrossingWindowFamily (CrossingWindows)
open R148ActualEuclideanBoundarySphere BingActualFixedWordThreeColor BingOriginalDenseMarks
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 3000000
local notation "A" => sphere (0 : E) 1
local notation "B" => fixedWordBoundary

structure Step (a : E) (C : C(unitInterval × S2,E)) (b : ℕ → ℝ) (n : ℕ)
    (old new : Frame a) where
  model : Frame a
  selected : Transition a C b n old model
  sphere_image : new.chart '' A = selected.chosen.stage.terminal
  window : CrossingWindows new.chart (fun i => ball (boundaryEmbedding (labels n i)) selected.physical)
    (fun i => boundaryEmbedding (labels n i)) (fun i => (labels n i : E)) (b n)
  window_budget : new.width ≤ window.radius
  decreasing : new.width ≤ old.width
  next_time : new.topTime = model.topTime
  next_core : new.core = model.core
  contact : Fin (n+1) → unitInterval
  after_lower : ∀ i, selected.chosen.lower ≤ contact i
  at_contact : ∀ i, new.chart (labels n i : E) = C (contact i,labels n i)

theorem exists_step (a : E) (ha : a ∈ Bᶜ) (C : C(unitInterval × S2,E))
    (he : ∀ q, C (1,q) = boundaryEmbedding q)
    (hside : ∀ t q, t < 1 → C (t,q) ∈ connectedComponentIn Bᶜ a)
    (b : ℕ → ℝ) (hb : ∀ n, 0 < b n) (n : ℕ) (old : Frame a) :
    ∃ new : Frame a, Nonempty (Step a C b n old new) := by
  obtain ⟨mid,⟨s⟩⟩ := exists_transition a ha C he hside b hb n old
  obtain ⟨t,_,G,_,_,hG,hit,⟨W⟩⟩ := BingCrossingWindowFamily.exists_actual_prefix_family s he (hb n)
  let new : Frame a := { mid with
    chart := G
    width := min mid.width W.radius
    positive := lt_min mid.positive W.pos }
  exact ⟨new,⟨{
    model := mid, selected := s, sphere_image := hG, window := W
    window_budget := min_le_right _ _, decreasing := (min_le_left _ _).trans s.tube_descends
    next_time := rfl, next_core := rfl, contact := t, after_lower := fun i => (hit i).1
    at_contact := fun i => (hit i).2.2.1
  }⟩⟩

theorem exists_history (a : E) (ha : a ∈ Bᶜ) (b : ℕ → ℝ) (hb : ∀ n, 0 < b n) :
    ∃ (C : C(unitInterval × S2,E)) (F : ℕ → Frame a),
      (∀ q, C (1,q) = boundaryEmbedding q) ∧
      Nonempty (∀ n, Step a C b n (F n) (F (n+1))) := by
  obtain ⟨C,he,hside⟩ := exists_fixed_word_terminal_collar a ha
  choose op hop using fun n old => exists_step a ha C he hside b hb n old
  let start : Frame a := ⟨{a},isCompact_singleton,isConnected_singleton,mem_singleton _,
    singleton_subset_iff.mpr (mem_connectedComponentIn ha),0,zero_lt_one,Homeomorph.refl _,1,zero_lt_one⟩
  let F : ℕ → Frame a := fun n => Nat.rec start (fun i old => op i old) n
  exact ⟨C,F,he,⟨fun n => Classical.choice (hop n (F n))⟩⟩

/-- For any later terminal of this history a single small ambient correction
matches every earlier marked point to its actual position on that later
terminal, with a common whole-space estimate for the map and its inverse. -/
theorem prefix_motion_to_later {a : E} {C : C(unitInterval × S2,E)} {b : ℕ → ℝ}
    {F : ℕ → Frame a} (s : ∀ n, Step a C b n (F n) (F (n+1)))
    (hb : ∀ n, 0 < b n) (k m : ℕ) (hkm : k < m) :
    ∃ h : E ≃ₜ E, EqOn h id (⋃ i, (s k).window.W i)ᶜ ∧
      EqOn h.symm id (⋃ i, (s k).window.W i)ᶜ ∧
      (∀ i ≤ k, ((F (k+1)).chart.trans h) (sphereParameter i) =
        (F (m+1)).chart (sphereParameter i)) ∧
      (∀ x, dist (((F (k+1)).chart.trans h) x) ((F (k+1)).chart x) < 2*b k) ∧
      ∀ x, dist (((F (k+1)).chart.trans h).symm x) ((F (k+1)).chart.symm x) < 2*b k := by
  let y (i : Fin (k+1)) := (F (m+1)).chart (sphereParameter i.val)
  have dec : Antitone (fun n => (F n).width) := antitone_nat_of_succ_le fun n => (s n).decreasing
  have inside (i : Fin (k+1)) : y i ∈ closedBall (boundaryEmbedding (labels k i)) (s k).window.radius := by
    let j : Fin (m+1) := ⟨i.val,i.isLt.trans_le (Nat.succ_le_succ hkm.le)⟩
    have val := (s m).at_contact j
    change y i = _ at val
    rw [val]
    have near := ((s m).selected.chosen.close _ ((s m).after_lower j) (labels m j)).1
    exact near.le.trans ((s m).selected.physical_width.trans
      ((dec (Nat.succ_le_of_lt hkm)).trans (s k).window_budget))
  obtain ⟨h,off,off',hits,moves,_,back⟩ := (s k).window.realize (hb k) (s k).selected.labels_separated y inside
  refine ⟨h,off,off',fun i hi => hits ⟨i,Nat.lt_succ_of_le hi⟩,?_,back⟩
  apply moves (2*b k) (mul_pos (by norm_num) (hb k))
  intro i x hx z hz
  let p := boundaryEmbedding (labels k i)
  have h₁ : dist x p < b k := (mem_ball.mp hx).trans_le (s k).selected.physical_le
  have h₂ : dist z p < b k := (mem_ball.mp hz).trans_le (s k).selected.physical_le
  calc
    dist x z ≤ dist x p + dist p z := dist_triangle _ _ _
    _ < b k + b k := add_lt_add h₁ ((dist_comm p z).trans_lt h₂)
    _ = 2 * b k := (two_mul _).symm

/-- Physical images and their own inverses converge on each fixed dense mark
along the full tail of this recursion. -/
theorem tail_of_mark {a : E} {C : C(unitInterval × S2,E)} {b : ℕ → ℝ}
    {F : ℕ → Frame a} (s : ∀ n, Step a C b n (F n) (F (n+1)))
    (hz : Tendsto b atTop (𝓝 0)) (i : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, BingResidualMarkedMotion.TwoWay (fun n => (F (n+1)).chart) n (sphereParameter i) ε := by
  filter_upwards [eventually_ge_atTop i,hz.eventually_lt_const hε] with n hi hn
  let j : Fin (n+1) := ⟨i,Nat.lt_succ_of_le hi⟩
  refine ⟨?_,((s n).window.inverse j ((s n).window.center j)).trans hn⟩
  have near := ((s n).selected.chosen.close _ ((s n).after_lower j) (labels n j)).1
  have val := (s n).at_contact j
  change (F (n+1)).chart (sphereParameter i) = _ at val
  change dist ((F (n+1)).chart (sphereParameter i)) (mark i : E) < ε
  rw [val]
  exact (near.trans_le (s n).selected.physical_le).trans hn

/-- Same recursive charts and all later prefix motions, with a summable budget
for those whole-space corrections. -/
theorem exists_summable_prefix_motions (a : E) (ha : a ∈ Bᶜ) (b : ℕ → ℝ)
    (hb : ∀ n, 0 < b n) (hs : Summable b) :
    ∃ G : ℕ → E ≃ₜ E,
      (∀ n, IsPLSphere 2 (G n '' A) ∧ G n '' A ⊆ connectedComponentIn Bᶜ a) ∧
      Summable (fun n => 2*b n) ∧
      (∀ i ε, 0 < ε → ∀ᶠ n in atTop, BingResidualMarkedMotion.TwoWay G n (sphereParameter i) ε) ∧
      ∀ k m, k < m → ∃ H : E ≃ₜ E,
        (∀ i ≤ k, H (sphereParameter i) = G m (sphereParameter i)) ∧
        (∀ x, dist (H x) (G k x) < 2*b k) ∧ ∀ x, dist (H.symm x) ((G k).symm x) < 2*b k := by
  obtain ⟨C,F,_,⟨s⟩⟩ := exists_history a ha b hb
  let G := fun n => (F (n+1)).chart
  refine ⟨G,?_,hs.mul_left 2,fun i ε hε => tail_of_mark s hs.tendsto_atTop_zero i hε,?_⟩
  · intro n
    change IsPLSphere 2 ((F (n+1)).chart '' A) ∧ _
    rw [(s n).sphere_image]
    refine ⟨(s n).selected.chosen.stage.isPLSphere,?_⟩
    rw [fixedWordBoundary_eq_embedding_range]
    exact fun _ hx => ((s n).selected.chosen.stage.terminal_subset hx).1
  · intro k m hkm
    obtain ⟨h,_,_,hit,fw,bw⟩ := prefix_motion_to_later s hb k m hkm
    exact ⟨(G k).trans h,hit,fw,bw⟩

end RauzyN4.BingLateCrossingMotion
