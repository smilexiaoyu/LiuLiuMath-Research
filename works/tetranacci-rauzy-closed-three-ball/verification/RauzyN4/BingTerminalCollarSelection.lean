import RauzyN4.BingDisjointWindowIntrinsicDisks
import RauzyN4.BingSphereSideCollar
import DifferentialGeometry.Topology.Connected.Separation

noncomputable section
open Set Metric Topology
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear
open scoped ContinuousMap

namespace RauzyN4.BingTerminalCollarSelection

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 6000000

abbrev E := EuclideanSpace ℝ (Fin 3)
abbrev S2 := ↥(sphere (0 : E) 1)

abbrev includeMap {A B : Set E} (h : A ⊆ B) : C(↥A,↥B) :=
  ⟨Set.inclusion h,continuous_inclusion h⟩

/-- The actual image of a time slice of the one-sided singular collar. -/
def level (C : C(unitInterval × S2, E)) (t : unitInterval) : Set E :=
  range fun q : S2 => C (t, q)

/-- All collar points at or below the lower wall. -/
def lowerTrace (C : C(unitInterval × S2, E)) (t : unitInterval) : Set E :=
  C '' (Iic t ×ˢ (univ : Set S2))

/-- The disk replacement conclusion retained from the intrinsic window theorem. -/
def HasRootedDisks {n : ℕ} (e : C(S2, E)) (p : Fin n → S2)
    (T : Set E) (W : Fin n → Set E) (δ r : ℝ) : Prop :=
  ∀ J : Fin n → Set E,
    (∀ i, IsPLSphere 1 (J i)) →
    (∀ i, J i ⊆ T ∩ ball (e (p i)) δ) →
    ∃ (D : Fin n → Set E) (q : Fin n → (Fin 3 → ℝ) → E),
      (∀ i, IsPLHomeomorphOn (q i) (stdSimplex ℝ (Fin 3)) (D i) ∧
        D i ⊆ T ∩ W i ∧ q i '' stdSimplexBoundary 2 = J i ∧
        D i ⊆ ball (e (p i)) r ∧
        ∀ x ∈ D i, ∀ y ∈ D i, dist x y < 2 * r) ∧
      Pairwise (fun i j => Disjoint (D i) (D j))

/-- A common terminal sphere with its disk windows, protected earlier collar,
and ordered walls. The upper wall is chosen after the sphere. -/
structure Stage {n : ℕ} (e : C(S2, E)) (a : E) (p : Fin n → S2)
    (C : C(unitInterval × S2, E)) (τ : unitInterval) (Q : Set E) (ε r₀ : ℝ) where
  outerRadius : ℝ
  tolerance : ℝ
  windows : Fin n → Set E
  terminal : Set E
  upper : unitInterval
  protection : Set E
  outerRadius_pos : 0 < outerRadius
  outerRadius_le : outerRadius ≤ r₀
  tolerance_pos : 0 < tolerance
  tolerance_le : tolerance ≤ outerRadius / 2
  core_windows : ∀ i, closedBall (e (p i)) (outerRadius / 2) ⊆ windows i
  window_control : ∀ i, IsOpen (windows i) ∧ IsCompact (closure (windows i)) ∧
    closure (windows i) ⊆ ball (e (p i)) outerRadius
  window_disjoint : Pairwise (fun i j => Disjoint (windows i) (windows j))
  isPLSphere : IsPLSphere 2 terminal
  terminal_subset : terminal ⊆ connectedComponentIn (range e)ᶜ a ∩ thickening ε (range e)
  protection_compact : IsCompact protection
  protection_connected : IsConnected protection
  protection_side : protection ⊆ connectedComponentIn (range e)ᶜ a
  protection_contains : Q ∪ lowerTrace C τ ⊆ protection
  separates_protection : Separates terminal (range e) protection
  upper_after : τ < upper
  upper_before : upper < 1
  separates_upper_protection : Separates terminal (level C upper) protection
  separates_walls : Separates terminal (level C τ) (level C upper)
  intrinsic_loop_control :
    ∀ i, ∀ γ : C(loopCircle, ↥(terminal ∩ (windows i ∩ connectedComponentIn (range e)ᶜ a))),
      ((includeMap (show terminal ∩ (windows i ∩ connectedComponentIn (range e)ᶜ a) ⊆
        windows i ∩ connectedComponentIn (range e)ᶜ a from inter_subset_right)).comp γ).Nullhomotopic →
        γ.Nullhomotopic
  small_loop_filling :
    ∀ i, ∀ γ : C(loopCircle, ↥(terminal ∩ ball (e (p i)) tolerance)),
      ((includeMap (show terminal ∩ ball (e (p i)) tolerance ⊆ terminal ∩ windows i from
        fun _ hx => ⟨hx.1,core_windows i
          (mem_closedBall.mpr ((mem_ball.mp hx.2).le.trans tolerance_le))⟩)).comp γ).Nullhomotopic
  disks : HasRootedDisks e p terminal windows tolerance outerRadius

/-- Fill one prescribed simple PL circle in its own root window. There is no
requirement to supply circles at the other roots. -/
theorem Stage.fill_one {n : ℕ} {e : C(S2,E)} {a : E}
    {p : Fin n → S2} {C : C(unitInterval × S2,E)} {τ : unitInterval}
    {Q : Set E} {ε r₀ : ℝ} (s : Stage e a p C τ Q ε r₀)
    (i : Fin n) {J : Set E} (hJ : IsPLSphere 1 J)
    (hJsub : J ⊆ s.terminal ∩ ball (e (p i)) s.tolerance) :
    ∃ (D : Set E) (q : (Fin 3 → ℝ) → E),
      IsPLHomeomorphOn q (stdSimplex ℝ (Fin 3)) D ∧
      D ⊆ s.terminal ∩ s.windows i ∧ q '' stdSimplexBoundary 2 = J ∧
      D ⊆ ball (e (p i)) s.outerRadius ∧
      ∀ x ∈ D, ∀ y ∈ D, dist x y < 2 * s.outerRadius := by
  have hsmall : s.terminal ∩ ball (e (p i)) s.tolerance ⊆ s.terminal ∩ s.windows i :=
    fun _ hx => ⟨hx.1,s.core_windows i
      (mem_closedBall.mpr ((mem_ball.mp hx.2).le.trans s.tolerance_le))⟩
  have hins : J ⊆ s.terminal ∩ s.windows i := hJsub.trans hsmall
  obtain ⟨b⟩ := nonempty_homeomorph_loopCircle_of_isPLSphere_one hJ
  let γ : C(loopCircle, ↥(s.terminal ∩ ball (e (p i)) s.tolerance)) :=
    (includeMap hJsub).comp (b : C(loopCircle,J))
  have hn := (s.small_loop_filling i γ).comp_left (b.symm : C(J,loopCircle))
  have heq : ((includeMap hsmall).comp γ).comp (b.symm : C(J,loopCircle)) =
      includeMap hins := by
    apply ContinuousMap.ext
    intro x
    apply Subtype.ext
    change (b (b.symm x) : E) = (x : E)
    rw [b.apply_symm_apply]
  have hnull : (includeMap hins).Nullhomotopic := heq ▸ hn
  obtain ⟨D,q,hq,hD,hqJ⟩ :=
    BingOpenSphereIntrinsicDisk.exists_PL_disk_in_open_sphere_of_nullhomotopic
      s.isPLSphere (s.window_control i).1 hJ hins hnull
  have hDball : D ⊆ ball (e (p i)) s.outerRadius :=
    fun _ hx => (s.window_control i).2.2 (subset_closure (hD hx).2)
  refine ⟨D,q,hq,hD,hqJ,hDball,?_⟩
  intro x hx y hy
  have hx' := mem_ball.mp (hDball hx)
  have hy' : dist (e (p i)) y < s.outerRadius := by
    simpa only [dist_comm] using mem_ball.mp (hDball hy)
  calc
    dist x y ≤ dist x (e (p i)) + dist (e (p i)) y := dist_triangle _ _ _
    _ < s.outerRadius + s.outerRadius := add_lt_add hx' hy'
    _ = 2 * s.outerRadius := by ring

/-- Compactness of the label space gives a whole final time slab in an open
relation. The lower time may be chosen strictly after any prescribed time. -/
theorem exists_uniform_final_slice {Y : Type*} [TopologicalSpace Y] [CompactSpace Y]
    {O : Set (unitInterval × Y)} (hO : IsOpen O) (hEnd : ∀ q : Y, (1,q) ∈ O)
    {τ : unitInterval} (hτ : τ < 1) :
    ∃ σ : unitInterval, τ < σ ∧ σ < 1 ∧ ∀ t : unitInterval, σ ≤ t → ∀ q, (t,q) ∈ O := by
  have hprod : ({1} : Set unitInterval) ×ˢ (univ : Set Y) ⊆ O := by
    rintro ⟨t,q⟩ ⟨ht,_⟩
    have h : t = 1 := ht
    subst t
    exact hEnd q
  obtain ⟨V,W,hV,_,hOne,hW,hVW⟩ :=
    generalized_tube_lemma isCompact_singleton isCompact_univ hO hprod
  obtain ⟨d,hd,hBall⟩ := Metric.mem_nhds_iff.mp (hV.mem_nhds (hOne (mem_singleton 1)))
  have hlt : (τ : ℝ) < 1 := hτ
  let s : ℝ := min d (1 - (τ : ℝ)) / 2
  have hs : 0 < s := half_pos (lt_min hd (sub_pos.mpr hlt))
  have hsd : s < d := by
    dsimp [s]
    linarith [min_le_left d (1 - (τ : ℝ))]
  have hst : s < 1 - (τ : ℝ) := by
    dsimp [s]
    linarith [min_le_right d (1 - (τ : ℝ))]
  let σ : unitInterval := ⟨1 - s, ⟨by linarith [τ.property.1], by linarith⟩⟩
  refine ⟨σ, ?_, ?_, ?_⟩
  · change (τ : ℝ) < 1 - s
    linarith
  · change 1 - s < 1
    linarith
  · intro t ht q
    apply hVW
    refine ⟨hBall ?_, hW (mem_univ q)⟩
    have ht' : 1 - s ≤ (t : ℝ) := ht
    change dist (t : ℝ) 1 < d
    rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr t.property.2)]
    linarith

/-- Choose the disk-bearing terminal sphere while protecting a compact
connected side set and every earlier point of the same singular collar. -/
theorem exists_stage {n : ℕ} (e : C(S2, E)) (he : IsEmbedding e)
    (a : E) (ha : a ∈ (range e)ᶜ)
    (hfill : BingCircleControl.SmallCircleFilling (range e)ᶜ)
    (p : Fin n → S2) (C : C(unitInterval × S2, E))
    (hEnd : ∀ q, C (1,q) = e q)
    (hSide : ∀ t q, t < 1 → C (t,q) ∈ connectedComponentIn (range e)ᶜ a)
    (τ : unitInterval) (hτ : τ < 1)
    (Q : Set E) (hQc : IsCompact Q) (hQconn : IsConnected Q) (haQ : a ∈ Q)
    (hQside : Q ⊆ connectedComponentIn (range e)ᶜ a)
    {ε r₀ : ℝ} (hε : 0 < ε) (hr₀ : 0 < r₀)
    (hballs : Pairwise fun i j => Disjoint (ball (e (p i)) r₀) (ball (e (p j)) r₀))
    (haBalls : ∀ i, a ∉ ball (e (p i)) r₀) :
    Nonempty (Stage e a p C τ Q ε r₀) := by
  classical
  letI : ConnectedSpace S2 := isConnected_iff_connectedSpace.mp
    (isConnected_sphere (by rw [← Module.finrank_eq_rank]; norm_num [E])
      (0 : E) (by norm_num : (0 : ℝ) ≤ 1))
  let q₀ : S2 := Classical.choice inferInstance
  let U := connectedComponentIn (range e)ᶜ a
  have hEc : IsCompact (range e) := isCompact_range e.continuous
  have hEconn : IsConnected (range e) := isConnected_range e.continuous
  have haU : a ∈ U := mem_connectedComponentIn ha
  have hzeroτ : (0 : unitInterval) ≤ τ := τ.property.1
  have hzeroOne : (0 : unitInterval) < 1 := lt_of_le_of_lt hzeroτ hτ
  have hPathU : IsPathConnected U :=
    hEc.isClosed.isOpen_compl.connectedComponentIn.isConnected_iff_isPathConnected.mp
      (isConnected_connectedComponentIn_iff.mpr ha)
  have hJ : JoinedIn U a (C (0,q₀)) := hPathU.joinedIn _ haU _ (hSide 0 q₀ hzeroOne)
  let γ := hJ.somePath
  have hγU : range γ ⊆ U := by
    rintro _ ⟨t,rfl⟩
    exact hJ.somePath_mem t
  have haγ : a ∈ range γ := ⟨0,γ.source⟩
  have hγC : C (0,q₀) ∈ range γ := ⟨1,γ.target⟩
  have hClo : C (0,q₀) ∈ lowerTrace C τ := ⟨(0,q₀),⟨hzeroτ,mem_univ q₀⟩,rfl⟩
  have hloSide : lowerTrace C τ ⊆ U := by
    rintro _ ⟨⟨t,q⟩,hz,rfl⟩
    exact hSide t q (lt_of_le_of_lt hz.1 hτ)
  have hloC : IsCompact (lowerTrace C τ) :=
    ((isClosed_Iic : IsClosed (Iic τ)).isCompact.prod isCompact_univ).image C.continuous
  let J := Icc (0 : ℝ) (τ : ℝ)
  have hJsub : J ⊆ unitInterval := fun _ hx => ⟨hx.1,hx.2.trans τ.property.2⟩
  letI : ConnectedSpace J := isConnected_iff_connectedSpace.mp
    (isConnected_Icc τ.property.1)
  have hIic : IsConnected (Iic τ) := by
    have hrange : range (Set.inclusion hJsub) = Iic τ := by
      ext t
      constructor
      · rintro ⟨u,rfl⟩
        exact u.property.2
      · intro ht
        exact ⟨⟨(t : ℝ),⟨t.property.1,ht⟩⟩,Subtype.ext rfl⟩
    rw [← hrange]
    exact isConnected_range (continuous_inclusion hJsub)
  have hloConn : IsConnected (lowerTrace C τ) :=
    (hIic.prod isConnected_univ).image C C.continuous.continuousOn
  let P := (Q ∪ range γ) ∪ lowerTrace C τ
  have hPC : IsCompact P :=
    (hQc.union (isCompact_range γ.continuous)).union hloC
  have hPconn : IsConnected P := IsConnected.union ⟨C (0,q₀),Or.inr hγC,hClo⟩
    (IsConnected.union ⟨a,haQ,haγ⟩ hQconn (isConnected_range γ.continuous)) hloConn
  have haP : a ∈ P := Or.inl (Or.inl haQ)
  have hContains : Q ∪ lowerTrace C τ ⊆ P := by
    rintro x (hx | hx)
    · exact Or.inl (Or.inl hx)
    · exact Or.inr hx
  have hPSide : P ⊆ U := union_subset (union_subset hQside hγU) hloSide
  have hEP : range e ⊆ Pᶜ := by
    intro x hx hxP
    exact connectedComponentIn_subset (range e)ᶜ a (hPSide hxP) hx
  obtain ⟨d,hd,hGap⟩ := hEc.exists_thickening_subset_open hPC.isClosed.isOpen_compl hEP
  let η := min ε d
  let r := min r₀ η
  have hη : 0 < η := lt_min hε hd
  have hr : 0 < r := lt_min hr₀ hη
  have hrη : r ≤ η := min_le_right _ _
  have hrr₀ : r ≤ r₀ := min_le_left _ _
  have hrBalls : Pairwise fun i j => Disjoint (ball (e (p i)) r) (ball (e (p j)) r) := by
    intro i j hij
    exact (hballs hij).mono (ball_subset_ball hrr₀) (ball_subset_ball hrr₀)
  have har : ∀ i, a ∉ ball (e (p i)) r := fun i hi => haBalls i (ball_subset_ball hrr₀ hi)
  obtain ⟨δ,hδr,W,hCW,T,hδ,hW,hWdis,hT,hTsub,hsep,hterm,hloop,hdisks⟩ :=
    BingDisjointWindowIntrinsicDisks.exists_original_side_sphere_with_simultaneous_small_PL_disks
      e he a ha hfill n p hη hr hrη hrBalls har
  have hPT : P ⊆ Tᶜ := by
    intro x hxP hxT
    exact (hGap (thickening_mono (min_le_right ε d) _ (hTsub hxT).2)) hxP
  have hsepP : Separates T (range e) P :=
    (separates_iff_not_mem_connectedComponentIn hT.isPolyhedron.isCompact.isClosed
      hEconn.isPreconnected hPconn.isPreconnected hsep.left_subset_compl hPT
      (mem_range_self q₀) haP).mpr
        (hsep.not_mem_connectedComponentIn (mem_range_self q₀) (mem_singleton a))
  obtain ⟨V₁,V₂,hV₁,hV₂,hdis,hUV,heV₁,hPV₂⟩ := hsepP
  obtain ⟨σ,hτσ,hσ,hσV⟩ := exists_uniform_final_slice (hV₁.preimage C.continuous)
    (fun q => show C (1,q) ∈ V₁ by rw [hEnd]; exact heV₁ (mem_range_self q)) hτ
  have hUpper : level C σ ⊆ V₁ := by
    rintro _ ⟨q,rfl⟩
    exact hσV σ le_rfl q
  have hLower : level C τ ⊆ V₂ := by
    rintro _ ⟨q,rfl⟩
    exact hPV₂ (Or.inr ⟨(τ,q),⟨(show τ ∈ Iic τ from self_mem_Iic),mem_univ q⟩,rfl⟩)
  refine ⟨{
    outerRadius := r
    tolerance := δ
    windows := W
    terminal := T
    upper := σ
    protection := P
    outerRadius_pos := hr
    outerRadius_le := hrr₀
    tolerance_pos := hδ
    tolerance_le := hδr
    core_windows := hCW
    window_control := hW
    window_disjoint := hWdis
    isPLSphere := hT
    terminal_subset := fun x hx => ⟨(hTsub hx).1,
      thickening_mono (min_le_left ε d) _ (hTsub hx).2⟩
    protection_compact := hPC
    protection_connected := hPconn
    protection_side := hPSide
    protection_contains := hContains
    separates_protection := ⟨V₁,V₂,hV₁,hV₂,hdis,hUV,heV₁,hPV₂⟩
    upper_after := hτσ
    upper_before := hσ
    separates_upper_protection := ⟨V₁,V₂,hV₁,hV₂,hdis,hUV,hUpper,hPV₂⟩
    separates_walls := (show Separates T (level C σ) (level C τ) from
      ⟨V₁,V₂,hV₁,hV₂,hdis,hUV,hUpper,hLower⟩).symm
    intrinsic_loop_control := hterm
    small_loop_filling := hloop
    disks := hdisks
  }⟩

/-- Prepare a successor on the same side of the original sphere. The old
stage and everything it protected stay in a single anchored compact set.
The new tube lies wholly in the original-boundary component of the old
terminal sphere. -/
theorem Stage.exists_successor_protection {n : ℕ} {e : C(S2,E)} {a : E}
    {p : Fin n → S2} {C : C(unitInterval × S2,E)} {τ : unitInterval}
    {Q : Set E} {ε r₀ : ℝ} (s : Stage e a p C τ Q ε r₀)
    (ha : a ∈ (range e)ᶜ) (haQ : a ∈ Q) {b : ℝ} (hb : 0 < b) :
    ∃ (Q' : Set E) (η : ℝ), IsCompact Q' ∧ IsConnected Q' ∧ a ∈ Q' ∧
      Q' ⊆ connectedComponentIn (range e)ᶜ a ∧ s.protection ∪ s.terminal ⊆ Q' ∧
      0 < η ∧ η ≤ b ∧
      ∀ y ∈ range e, thickening η (range e) ⊆ connectedComponentIn s.terminalᶜ y := by
  classical
  letI : ConnectedSpace S2 := isConnected_iff_connectedSpace.mp
    (isConnected_sphere (by rw [← Module.finrank_eq_rank]; norm_num [E])
      (0 : E) (by norm_num : (0 : ℝ) ≤ 1))
  let U := connectedComponentIn (range e)ᶜ a
  have hEc : IsCompact (range e) := isCompact_range e.continuous
  have hPathU : IsPathConnected U :=
    hEc.isClosed.isOpen_compl.connectedComponentIn.isConnected_iff_isPathConnected.mp
      (isConnected_connectedComponentIn_iff.mpr ha)
  obtain ⟨x,hx⟩ := s.isPLSphere.nonempty
  have j : JoinedIn U a x := hPathU.joinedIn a (mem_connectedComponentIn ha) x
    (s.terminal_subset hx).1
  let γ := j.somePath
  have haγ : a ∈ range γ := ⟨0,γ.source⟩
  have hxγ : x ∈ range γ := ⟨1,γ.target⟩
  have haP : a ∈ s.protection := s.protection_contains (Or.inl haQ)
  let Q' := (s.protection ∪ range γ) ∪ s.terminal
  have hQ'c : IsCompact Q' :=
    (s.protection_compact.union (isCompact_range γ.continuous)).union
      s.isPLSphere.isPolyhedron.isCompact
  have hQ'conn : IsConnected Q' :=
    IsConnected.union ⟨x,Or.inr hxγ,hx⟩
      (IsConnected.union ⟨a,haP,haγ⟩ s.protection_connected (isConnected_range γ.continuous))
      (IsPLSphere.isConnected (n := 1) s.isPLSphere)
  have hQ'sub : Q' ⊆ U := by
    rintro _ ((hp | ⟨t,rfl⟩) | hT)
    · exact s.protection_side hp
    · exact j.somePath_mem t
    · exact (s.terminal_subset hT).1
  let q₀ : S2 := Classical.choice inferInstance
  let B := connectedComponentIn s.terminalᶜ (e q₀)
  have hBopen : IsOpen B := s.isPLSphere.isPolyhedron.isCompact.isClosed.isOpen_compl.connectedComponentIn
  have hBS : range e ⊆ B := (isConnected_range e.continuous).isPreconnected.subset_connectedComponentIn
    (mem_range_self q₀) s.separates_protection.left_subset_compl
  obtain ⟨d,hd,hdB⟩ := hEc.exists_thickening_subset_open hBopen hBS
  refine ⟨Q',min b d,hQ'c,hQ'conn,Or.inl (Or.inl haP),hQ'sub,?_,lt_min hb hd,
    min_le_left b d,?_⟩
  · rintro _ (hp | hp)
    · exact Or.inl (Or.inl hp)
    · exact Or.inr hp
  · intro y hy
    rw [← connectedComponentIn_eq (hBS hy)]
    exact (thickening_mono (min_le_right b d) _).trans hdB

/-- Distinct prescribed centers and an off-boundary anchor supply a common
positive window radius, including when the prescribed list is empty. -/
theorem exists_root_window_radius {n : ℕ} (e : C(S2,E)) (he : IsEmbedding e)
    (a : E) (ha : a ∈ (range e)ᶜ) (p : Fin n → S2) (hp : Function.Injective p) :
    ∃ r : ℝ, 0 < r ∧
      Pairwise (fun i j => Disjoint (ball (e (p i)) r) (ball (e (p j)) r)) ∧
      ∀ i, a ∉ ball (e (p i)) r := by
  classical
  let pairs : Finset (Fin n × Fin n) := Finset.univ.filter fun ij => ij.1 ≠ ij.2
  let marks : Finset ℝ := Finset.univ.image fun i : Fin n => dist a (e (p i))
  let distances : Finset ℝ := pairs.image fun ij => dist (e (p ij.1)) (e (p ij.2))
  let V := insert 1 (marks ∪ distances)
  have hV : V.Nonempty := ⟨1, Finset.mem_insert_self _ _⟩
  have hMarkPos (i : Fin n) : 0 < dist a (e (p i)) :=
    dist_pos.mpr fun h => ha ⟨p i,h.symm⟩
  have hPairPos (i j : Fin n) (hij : i ≠ j) : 0 < dist (e (p i)) (e (p j)) :=
    dist_pos.mpr fun h => hij (hp (he.injective h))
  let d := V.min' hV
  have hd : 0 < d := by
    rcases Finset.mem_insert.mp (Finset.min'_mem V hV) with h | h
    · rw [show d = 1 from h]
      exact zero_lt_one
    rcases Finset.mem_union.mp h with h | h
    · obtain ⟨i,_,hi⟩ := Finset.mem_image.mp h
      change dist a (e (p i)) = d at hi
      rw [← hi]
      exact hMarkPos i
    · obtain ⟨⟨i,j⟩,hij,heq⟩ := Finset.mem_image.mp h
      change dist (e (p i)) (e (p j)) = d at heq
      rw [← heq]
      exact hPairPos i j (Finset.mem_filter.mp hij).2
  refine ⟨d / 3,by positivity,?_,?_⟩
  · intro i j hij
    have hdist : d ≤ dist (e (p i)) (e (p j)) := Finset.min'_le V _
      (Finset.mem_insert_of_mem (Finset.mem_union_right _
        (Finset.mem_image.mpr ⟨(i,j),Finset.mem_filter.mpr ⟨Finset.mem_univ _,hij⟩,rfl⟩)))
    apply Set.disjoint_left.mpr
    intro x hxi hxj
    have hi := mem_ball.mp hxi
    have hj := mem_ball.mp hxj
    have ht := dist_triangle (e (p i)) x (e (p j))
    rw [dist_comm (e (p i)) x] at ht
    linarith
  · intro i hi
    have hdist : d ≤ dist a (e (p i)) := Finset.min'_le V _
      (Finset.mem_insert_of_mem (Finset.mem_union_left _
        (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩)))
    linarith [mem_ball.mp hi]

end RauzyN4.BingTerminalCollarSelection
