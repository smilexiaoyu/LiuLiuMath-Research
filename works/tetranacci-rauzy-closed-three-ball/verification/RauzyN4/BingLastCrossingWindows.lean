import RauzyN4.BingRelativePointMotion
import RauzyN4.BingTerminalHistory

/-! Open working windows crossing a terminal sphere, built from the last
contact of a collar path with that sphere. -/

noncomputable section

open Set Metric Filter Topology
open scoped ContinuousMap

namespace RauzyN4.BingLastCrossingWindows

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 3000000

abbrev E := EuclideanSpace ℝ (Fin 3)
abbrev A := sphere (0 : E) 1

private theorem preserves_open_domain {g : E ≃ₜ E} {D : Set E}
    (hfix : EqOn g id Dᶜ) : MapsTo g D D := by
  intro z hz
  by_contra hgz
  have h : g (g z) = g z := hfix hgz
  have he : g z = z := g.injective h
  exact hgz (by simpa only [he] using hz)

private theorem inverse_fixed_compl {g : E ≃ₜ E} {D : Set E}
    (hfix : EqOn g id Dᶜ) : EqOn g.symm id Dᶜ := by
  intro z hz
  have hg : g z = z := hfix hz
  apply g.injective
  change g (g.symm z) = g z
  rw [g.apply_symm_apply, hg]

/-- The last contact lies in the closure of the component of the endpoint.
The portion after the contact never leaves the prescribed physical window. -/
theorem exists_last_contact
    (γ : C(unitInterval, E)) (l : unitInterval) {U T : Set E} (hT : IsClosed T)
    (hγU : ∀ t : unitInterval, l ≤ t → γ t ∈ U) (hp : γ 1 ∉ T)
    (hmeet : ∃ t : unitInterval, l ≤ t ∧ γ t ∈ T) :
    ∃ t : unitInterval, l ≤ t ∧ t < 1 ∧ γ t ∈ T ∧
      (∀ s : unitInterval, t < s → γ s ∈ connectedComponentIn (U \ T) (γ 1)) ∧
      γ t ∈ closure (connectedComponentIn (U \ T) (γ 1)) := by
  let K : Set unitInterval := Ici l ∩ γ ⁻¹' T
  have hK : IsClosed K := isClosed_Ici.inter (hT.preimage γ.continuous)
  have hKc : IsCompact K := isCompact_univ.of_isClosed_subset hK (subset_univ _)
  obtain ⟨t, htK, hmax⟩ := hKc.exists_isGreatest hmeet
  have htlo : l ≤ t := htK.1
  have htT : γ t ∈ T := htK.2
  have ht1 : t < 1 := lt_of_le_of_ne t.property.2 (fun h => hp (h ▸ htT))
  let tail : Set unitInterval := Ioc t 1
  have hpImage : γ 1 ∈ γ '' tail := mem_image_of_mem γ ⟨ht1, le_rfl⟩
  have havoid : γ '' tail ⊆ U \ T := by
    rintro _ ⟨s, hs, rfl⟩
    have hts : t < s := hs.1
    have hls : l ≤ s := htlo.trans hts.le
    exact ⟨hγU s hls, fun h => (not_le_of_gt hts) (hmax ⟨hls, h⟩)⟩
  have hconn : IsPreconnected (γ '' tail) :=
    isPreconnected_Ioc.image γ γ.continuous.continuousOn
  have hin : γ '' tail ⊆ connectedComponentIn (U \ T) (γ 1) :=
    hconn.subset_connectedComponentIn hpImage havoid
  have htcl : t ∈ closure tail := by
    change t ∈ closure (Ioc t (1 : unitInterval))
    rw [closure_Ioc ht1.ne]
    exact ⟨le_rfl, ht1.le⟩
  exact ⟨t, htlo, ht1, htT, fun s hs => hin (mem_image_of_mem γ ⟨hs, s.property.2⟩),
    closure_mono hin (image_closure_subset_closure_image γ.continuous (mem_image_of_mem γ htcl))⟩

/-- A point of an open neighborhood of a frontier point can be moved to
the prescribed interior point while fixing the complement of its component. -/
theorem exists_supported_entry_from_closure
    {U T O : Set E} (hU : IsOpen U) (hT : IsClosed T) (hO : IsOpen O)
    {x p : E} (hxO : x ∈ O) (hp : p ∈ U \ T)
    (hx : x ∈ closure (connectedComponentIn (U \ T) p)) :
    ∃ u : E ≃ₜ E, EqOn u id (connectedComponentIn (U \ T) p)ᶜ ∧ p ∈ u '' O := by
  let D := connectedComponentIn (U \ T) p
  have hd : IsOpen D := (hU.sdiff hT).connectedComponentIn
  have hconn : IsConnected D := isConnected_connectedComponentIn_iff.mpr hp
  obtain ⟨z, hzO, hzD⟩ := mem_closure_iff.mp hx O hO hxO
  obtain ⟨u, _, hfix, hu⟩ := BingRelativePointMotion.exists_supported_motion_of_open_connected
    hd hconn hzD (mem_connectedComponentIn hp)
  exact ⟨u, hfix, z, hzO, hu⟩

/-- The window is the image of a small, already chosen source ball.
Its target radius is declared before the next move. -/
structure CrossingWindow (J : E ≃ₜ E) (T U : Set E) (q p : E) (b : ℝ) where
  adjustment : E ≃ₜ E
  supported : EqOn adjustment id (connectedComponentIn (U \ T) p)ᶜ
  fixed_terminal : EqOn adjustment id T
  sourceRadius : ℝ
  sourceRadius_pos : 0 < sourceRadius
  sourceRadius_le : sourceRadius ≤ b
  window : Set E
  window_image : window = (J.trans adjustment) '' ball q sourceRadius
  window_open : IsOpen window
  window_connected : IsConnected window
  window_subset : window ⊆ U
  contact_on_terminal : J q ∈ T
  crossing : J q ∈ window
  targetRadius : ℝ
  targetRadius_pos : 0 < targetRadius
  target_closedBall : closedBall p targetRadius ⊆ window
  inverse_control : MapsTo (J.trans adjustment).symm window (ball q b)

theorem CrossingWindow.eqOn_chart {J : E ≃ₜ E} {T U : Set E} {q p : E} {b : ℝ}
    (w : CrossingWindow J T U q p b) {S : Set E} (hJS : J '' S ⊆ T) :
    EqOn (J.trans w.adjustment) J S := by
  intro z hz
  exact w.fixed_terminal (hJS (mem_image_of_mem J hz))

/-- Open an actual crossing window without changing the terminal sphere.
The original physical window and source bound are fixed before choosing
the adjustment or its target radius. -/
theorem exists_crossing_window
    (J : E ≃ₜ E) {U T : Set E} (hU : IsOpen U) (hT : IsClosed T)
    {q p : E} {b : ℝ} (hb : 0 < b) (hxU : J q ∈ U) (hxT : J q ∈ T)
    (hp : p ∈ U \ T)
    (hx : J q ∈ closure (connectedComponentIn (U \ T) p)) :
    Nonempty (CrossingWindow J T U q p b) := by
  have hnear : J ⁻¹' U ∈ 𝓝 q :=
    J.continuous.continuousAt.preimage_mem_nhds (hU.mem_nhds hxU)
  obtain ⟨d, hd, hdU⟩ := Metric.mem_nhds_iff.mp hnear
  let r := min d b
  have hr : 0 < r := lt_min hd hb
  let V := ball q r
  have hqV : q ∈ V := mem_ball_self hr
  have hVU : J '' V ⊆ U := by
    rintro _ ⟨z, hz, rfl⟩
    exact hdU (ball_subset_ball (min_le_left d b) hz)
  have hJopen : IsOpen (J '' V) := J.isOpenMap _ isOpen_ball
  obtain ⟨u, hu, hpO⟩ := exists_supported_entry_from_closure hU hT hJopen
    (mem_image_of_mem J hqV) hp hx
  have hsubD : connectedComponentIn (U \ T) p ⊆ U \ T :=
    connectedComponentIn_subset _ _
  have huT : EqOn u id T := fun _ hz => hu (fun h => (hsubD h).2 hz)
  have huU : EqOn u id Uᶜ := fun _ hz => hu (fun h => hz (hsubD h).1)
  let G := J.trans u
  let W := G '' V
  have hoW : IsOpen W := G.isOpenMap _ isOpen_ball
  have hcV : IsConnected V := (convex_ball q r).isPathConnected ⟨q, hqV⟩ |>.isConnected
  have hcW : IsConnected W := hcV.image G G.continuous.continuousOn
  have hWU : W ⊆ U := by
    rintro _ ⟨z, hz, rfl⟩
    exact preserves_open_domain huU (hVU (mem_image_of_mem J hz))
  have hxW : J q ∈ W := ⟨q, hqV, huT hxT⟩
  have hpW : p ∈ W := by
    obtain ⟨z, ⟨v, hv, hvz⟩, hpz⟩ := hpO
    exact ⟨v, hv, (congrArg u hvz).trans hpz⟩
  obtain ⟨δ, hδ, hδW⟩ := Metric.mem_nhds_iff.mp (hoW.mem_nhds hpW)
  have hclosed : closedBall p (δ / 2) ⊆ W :=
    (closedBall_subset_ball (half_lt_self hδ)).trans hδW
  refine ⟨⟨u, hu, huT, r, hr, min_le_right _ _, W, rfl, hoW, hcW, hWU, hxT, hxW,
    δ / 2, half_pos hδ, hclosed, ?_⟩⟩
  rintro _ ⟨z, hz, rfl⟩
  rw [G.symm_apply_apply]
  exact ball_subset_ball (min_le_right d b) hz

private theorem dist_lt_twice {z w p : E} {R : ℝ} (hz : z ∈ ball p R) (hw : w ∈ ball p R) :
    dist z w < 2 * R := by
  have h := dist_triangle_right z w p
  linarith only [h, mem_ball.mp hz, mem_ball.mp hw]

/-- Every future point in the declared closed ball can be hit via the same
crossing window. Both estimates hold on the whole ambient space. -/
theorem CrossingWindow.exists_target_step
    {J : E ≃ₜ E} {T U : Set E} {q p : E} {b : ℝ}
    (w : CrossingWindow J T U q p b) {R : ℝ}
    (hU : U ⊆ ball p R) (hR : 0 < R) (hb : 0 < b)
    {y : E} (hy : y ∈ closedBall p w.targetRadius) :
    let G := J.trans w.adjustment
    ∃ k : E ≃ₜ E, EqOn k id w.windowᶜ ∧
      (G.trans k) q = y ∧ (G.trans k).symm y = q ∧
      (∀ z, dist (G z) ((G.trans k) z) < 2 * R) ∧
      ∀ z, dist (G.symm z) ((G.trans k).symm z) < 2 * b := by
  let G := J.trans w.adjustment
  have hGq : G q = J q := w.fixed_terminal w.contact_on_terminal
  obtain ⟨k, _, hk, hmove⟩ := BingRelativePointMotion.exists_supported_motion_of_open_connected
    w.window_open w.window_connected w.crossing (w.target_closedBall hy)
  have hit : (G.trans k) q = y := by
    change k (G q) = y
    rw [hGq]
    exact hmove
  refine ⟨k, hk, hit, ?_, ?_, ?_⟩
  · rw [← hit, Homeomorph.symm_apply_apply]
  · intro z
    change dist (G z) (k (G z)) < 2 * R
    by_cases hz : G z ∈ w.window
    · exact dist_lt_twice (hU (w.window_subset hz))
        (hU (w.window_subset (preserves_open_domain hk hz)))
    · have hfix : k (G z) = G z := hk hz
      rw [hfix, dist_self]
      positivity
  · intro z
    change dist (G.symm z) (G.symm (k.symm z)) < 2 * b
    have hki := inverse_fixed_compl hk
    by_cases hz : z ∈ w.window
    · have hzi : G.symm z ∈ ball q b := w.inverse_control hz
      have hkzi : G.symm (k.symm z) ∈ ball q b :=
        w.inverse_control (preserves_open_domain hki hz)
      exact dist_lt_twice hzi hkzi
    · have hfix : k.symm z = z := hki hz
      rw [hfix, dist_self]
      positivity

section Actual

open BingActualFixedWordThreeColor R148ActualEuclideanBoundarySphere
open BingTerminalHistory BingTerminalCollarCarriers
open BingTerminalCollarSelection (S2)

/-- A terminal-history crossing supplies a last contact for the same label.
The collar stays in the already chosen physical ball up to the actual boundary. -/
theorem exists_actual_last_contact
    {a : E} {C : C(unitInterval × S2, E)} {budget : ℕ → ℝ} {n : ℕ}
    {old new : Frame a} (s : Transition a C budget n old new)
    (hEnd : ∀ q, C (1,q) = boundaryEmbedding q) (q : S2) :
    let U := ball (boundaryEmbedding q) s.physical
    let T := s.chosen.stage.terminal
    ∃ t : unitInterval, s.chosen.lower ≤ t ∧ t < 1 ∧ C (t,q) ∈ T ∧
      C (t,q) ∈ U ∧ boundaryEmbedding q ∈ U \ T ∧
      C (t,q) ∈ closure (connectedComponentIn (U \ T) (boundaryEmbedding q)) := by
  let U := ball (boundaryEmbedding q) s.physical
  let T := s.chosen.stage.terminal
  let γ : C(unitInterval, E) :=
    C.comp ⟨fun t => (t,q), continuous_id.prodMk continuous_const⟩
  have hAt (t : unitInterval) : γ t = C (t,q) := rfl
  have hγp : γ 1 = boundaryEmbedding q := hEnd q
  have hTc : IsClosed T := s.chosen.stage.isPLSphere.isPolyhedron.isCompact.isClosed
  have hU (t : unitInterval) (ht : s.chosen.lower ≤ t) : γ t ∈ U :=
    mem_ball.mpr (s.chosen.close t ht q).1
  have hpT : boundaryEmbedding q ∉ T := by
    intro hp
    exact connectedComponentIn_subset _ _ (s.chosen.stage.terminal_subset hp).1
      (mem_range_self q)
  have hmeet : ∃ t : unitInterval, s.chosen.lower ≤ t ∧ γ t ∈ T := by
    obtain ⟨t, ht⟩ := s.crosses q
    let u := slabTime s.chosen.lower s.chosen.stage.upper s.chosen.stage.upper_after.le t
    have hu : s.chosen.lower ≤ u :=
      (slabTime_bounds _ _ s.chosen.stage.upper_after.le t).1
    exact ⟨u, hu, s.on_terminal ht⟩
  obtain ⟨t, hlo, hlt, htT, _, htcl⟩ := exists_last_contact γ s.chosen.lower hTc hU
    (hγp.symm ▸ hpT) hmeet
  have hcl : C (t,q) ∈ closure (connectedComponentIn (U \ T) (boundaryEmbedding q)) := by
    rw [← hγp, ← hAt]
    exact htcl
  exact ⟨t, hlo, hlt, htT, hU t hlo, ⟨mem_ball_self s.physical_pos, hpT⟩, hcl⟩

/-- On a sphere of the actual terminal history, assign a source label to
its last collar contact and open a crossing window in the prepaid physical
ball. The adjustment preserves the same terminal sphere pointwise. -/
theorem exists_actual_crossing_window
    {a : E} {C : C(unitInterval × S2, E)} {budget : ℕ → ℝ} {n : ℕ}
    {old new : Frame a} (s : Transition a C budget n old new)
    (hEnd : ∀ q, C (1,q) = boundaryEmbedding q) (q : S2) {d : ℝ} (hd : 0 < d) :
    let U := ball (boundaryEmbedding q) s.physical
    let T := s.chosen.stage.terminal
    ∃ (t : unitInterval) (J : E ≃ₜ E),
      s.chosen.lower ≤ t ∧ t < 1 ∧ J (q : E) = C (t,q) ∧ J '' A = T ∧
      Nonempty (CrossingWindow J T U (q : E) (boundaryEmbedding q) d) := by
  let U := ball (boundaryEmbedding q) s.physical
  let T := s.chosen.stage.terminal
  obtain ⟨t, hlo, hlt, htT, htU, hp, hcl⟩ := exists_actual_last_contact s hEnd q
  let labels : Fin 1 → S2 := fun _ => q
  let locations : Fin 1 → E := fun _ => C (t,q)
  have hl : Function.Injective labels := fun i j _ => Subsingleton.elim i j
  have hx : Function.Injective locations := fun i j _ => Subsingleton.elim i j
  have hin (i : Fin 1) : locations i ∈ new.chart '' A := s.sphere_image.symm ▸ htT
  obtain ⟨J, him, hfit, _⟩ :=
    BingParametrizedDenseApproximants.exists_reparametrized_ambient_sphere
      new.chart labels locations hl hx hin
  have hJq : J (q : E) = C (t,q) := hfit 0
  refine ⟨t, J, hlo, hlt, hJq, him.trans s.sphere_image, ?_⟩
  exact exists_crossing_window J isOpen_ball
    s.chosen.stage.isPLSphere.isPolyhedron.isCompact.isClosed hd
    (hJq.symm ▸ htU) (hJq.symm ▸ htT) hp (hJq.symm ▸ hcl)

end Actual

end RauzyN4.BingLastCrossingWindows
