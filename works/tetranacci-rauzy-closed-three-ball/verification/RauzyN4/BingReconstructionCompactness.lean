import RauzyN4.BingCofinalMarkedTravel
import RauzyN4.BingAmbientImageLimit
import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli

noncomputable section
open Set Filter Metric Topology
open scoped ContinuousMap

namespace RauzyN4.BingReconstructionCompactness

open BingRadialSuccessor (E A)
open BingCofinalDenseCrossings (Row accuracy summable_accuracy)
open BingOriginalDenseMarks (mark sphereParameter fixedWordBoundary_isCompact)
open BingActualFixedWordThreeColor R148ActualEuclideanBoundarySphere

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2500000

/-- Compactness in the product of the forward and inverse function spaces
gives a single subsequence of row indices. Outside the two working sets
the sequences agree pointwise with the fixed root chart and its inverse. -/
theorem same_subsequence_of_two_moduli
    (J : ℕ → E ≃ₜ E) (H₀ : E ≃ₜ E) {S K : Set E}
    (hS : IsCompact S) (hK : IsCompact K)
    (forward : ∀ n, MapsTo (J n) S K) (inverse : ∀ n, MapsTo (J n).symm K S)
    (outForward : ∀ n, EqOn (J n) H₀ Sᶜ)
    (outInverse : ∀ n, EqOn (J n).symm H₀.symm Kᶜ)
    (modForward : UniformEquicontinuous (fun (n : ℕ) (x : S) => J n x))
    (modInverse : UniformEquicontinuous (fun (n : ℕ) (x : K) => (J n).symm x)) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧ ∃ f g : E → E,
      TendstoUniformly (fun n x => J (σ n) x) f atTop ∧
      TendstoUniformly (fun n x => (J (σ n)).symm x) g atTop := by
  classical
  let _ : CompactSpace S := isCompact_iff_compactSpace.mp hS
  let _ : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let F : ℕ → BoundedContinuousFunction S E := fun n =>
    BoundedContinuousFunction.mkOfCompact ⟨fun x => J n x, (J n).continuous.comp continuous_subtype_val⟩
  let G : ℕ → BoundedContinuousFunction K E := fun n =>
    BoundedContinuousFunction.mkOfCompact
      ⟨fun x => (J n).symm x, (J n).symm.continuous.comp continuous_subtype_val⟩
  have equiF : Equicontinuous (fun (q : range F) (x : S) => q.val x) := by
    have hf (q : range F) : ∃ n : ℕ, F n = q.val := q.property
    choose ix hix using hf
    have eq : (fun (q : range F) (x : S) => F (ix q) x) =
        (fun (q : range F) (x : S) => q.val x) := by
      funext q x
      rw [hix q]
    rw [← eq]
    exact modForward.equicontinuous.comp ix
  have equiG : Equicontinuous (fun (q : range G) (x : K) => q.val x) := by
    have hg (q : range G) : ∃ n : ℕ, G n = q.val := q.property
    choose ix hix using hg
    have eq : (fun (q : range G) (x : K) => G (ix q) x) =
        (fun (q : range G) (x : K) => q.val x) := by
      funext q x
      rw [hix q]
    rw [← eq]
    exact modInverse.equicontinuous.comp ix
  have compactF : IsCompact (closure (range F)) :=
    BoundedContinuousFunction.arzela_ascoli K hK (range F)
      (by rintro _ x ⟨n, rfl⟩; exact forward n x.property) equiF
  have compactG : IsCompact (closure (range G)) :=
    BoundedContinuousFunction.arzela_ascoli S hS (range G)
      (by rintro _ x ⟨n, rfl⟩; exact inverse n x.property) equiG
  obtain ⟨⟨f, g⟩, _, σ, mono, lim⟩ := (compactF.prod compactG).tendsto_subseq
    (x := fun n => (F n, G n))
    (fun n => ⟨subset_closure (mem_range_self n), subset_closure (mem_range_self n)⟩)
  have f_lim : Tendsto (fun n => F (σ n)) atTop (𝓝 f) :=
    (continuous_fst.tendsto (f, g)).comp lim
  have g_lim : Tendsto (fun n => G (σ n)) atTop (𝓝 g) :=
    (continuous_snd.tendsto (f, g)).comp lim
  let f₁ : E → E := fun x => if hx : x ∈ S then f ⟨x, hx⟩ else H₀ x
  let g₁ : E → E := fun x => if hx : x ∈ K then g ⟨x, hx⟩ else H₀.symm x
  refine ⟨σ, mono, f₁, g₁, ?_, ?_⟩
  · apply Metric.tendstoUniformly_iff.mpr
    intro ε hε
    filter_upwards [Metric.tendsto_nhds.mp f_lim ε hε] with n hn x
    by_cases hx : x ∈ S
    · rw [show f₁ x = f ⟨x, hx⟩ by simp [f₁, hx], dist_comm]
      exact (BoundedContinuousFunction.dist_coe_le_dist (f := F (σ n)) (g := f) ⟨x, hx⟩).trans_lt hn
    · rw [show f₁ x = H₀ x by simp [f₁, hx], outForward (σ n) hx, dist_self]
      exact hε
  · apply Metric.tendstoUniformly_iff.mpr
    intro ε hε
    filter_upwards [Metric.tendsto_nhds.mp g_lim ε hε] with n hn x
    by_cases hx : x ∈ K
    · rw [show g₁ x = g ⟨x, hx⟩ by simp [g₁, hx], dist_comm]
      exact (BoundedContinuousFunction.dist_coe_le_dist (f := G (σ n)) (g := g) ⟨x, hx⟩).trans_lt hn
    · rw [show g₁ x = H₀.symm x by simp [g₁, hx], outInverse (σ n) hx, dist_self]
      exact hε

private theorem accuracy_pos {tail : ℝ} (htail : 0 < tail) (n : ℕ) :
    0 < accuracy tail n := by
  unfold accuracy
  positivity

private theorem accuracy_succ_le {tail : ℝ} (htail : 0 < tail) (n : ℕ) :
    accuracy tail (n + 1) ≤ accuracy tail n := by
  have eq : accuracy tail (n + 1) = accuracy tail n / 2 := by
    unfold accuracy
    rw [pow_succ]
    ring
  rw [eq]
  linarith [accuracy_pos htail n]

private theorem accuracy_bound {tail : ℝ} (htail : 0 < tail) (n : ℕ) :
    accuracy tail n ≤ tail / 4 := by
  unfold accuracy
  exact mul_le_of_le_one_right (by positivity) (pow_le_one₀ (by norm_num) (by norm_num))

theorem working_pair_of_exterior (H₀ F : E ≃ₜ E) (K : Set E)
    (fix : EqOn F H₀ (H₀ ⁻¹' K)ᶜ) :
    MapsTo F (H₀ ⁻¹' K) K ∧ MapsTo F.symm K (H₀ ⁻¹' K) ∧
      EqOn F.symm H₀.symm Kᶜ := by
  have fixInv : EqOn F.symm H₀.symm Kᶜ := by
    intro y hy
    have outside : H₀.symm y ∈ (H₀ ⁻¹' K)ᶜ := by
      change H₀ (H₀.symm y) ∉ K
      rwa [H₀.apply_symm_apply]
    apply F.injective
    rw [F.apply_symm_apply, fix outside, H₀.apply_symm_apply]
  refine ⟨?_, ?_, fixInv⟩
  · intro x hx
    by_contra! bad
    have eq : x = H₀.symm (F x) := (F.symm_apply_apply x).symm.trans (fixInv bad)
    have eqF : H₀ x = F x := (congrArg H₀ eq).trans (H₀.apply_symm_apply (F x))
    exact bad (eqF ▸ hx)
  · intro y hy
    by_contra! bad
    have eq : y = H₀ (F.symm y) := (F.apply_symm_apply y).symm.trans (fix bad)
    exact bad (by
      change H₀ (F.symm y) ∈ K
      rwa [← eq])

/-- The original row certificates bound all support windows in a single
closed ball. Its root-chart preimage is the companion source compact set. -/
theorem original_rows_common_ball {T D : ℕ → Set E} {B : Set E} {H₀ : E ≃ₜ E}
    {tail : ℝ} (htail : 0 < tail) (hB : IsCompact B)
    (enclose : euclideanTile ⊆ interior B)
    (rows : (n : ℕ) → Row T D B H₀ tail n) :
    ∃ R > (0 : ℝ),
      B ⊆ closedBall (0 : E) R ∧
      let K := closedBall (0 : E) R
      let S := H₀ ⁻¹' K
      IsCompact S ∧ IsCompact K ∧
      ∀ n, (⋃ i, (rows n).U i) ⊆ K ∧
        EqOn (rows n).incoming H₀ Sᶜ ∧
        EqOn ((rows n).incoming.trans (rows n).h) H₀ Sᶜ ∧
        EqOn (rows n).final H₀ Sᶜ := by
  obtain ⟨R, hR, inBall⟩ := hB.isBounded.subset_closedBall_lt 0 (0 : E)
  let K := closedBall (0 : E) (R + tail / 4)
  let S := H₀ ⁻¹' K
  have sub : B ⊆ K := inBall.trans (closedBall_subset_closedBall (by linarith))
  have hk : IsCompact K := isCompact_closedBall _ _
  refine ⟨R + tail / 4, by linarith, sub, H₀.isCompact_preimage.mpr hk, hk, ?_⟩
  intro n
  let row := rows n
  have windows : (⋃ i, row.U i) ⊆ K := by
    intro z hz
    obtain ⟨i, hi⟩ := mem_iUnion.mp hz
    have hm : (mark i.val : E) ∈ B :=
      interior_subset (enclose (BingCrossBoundaryFirstStep.boundary_in_tile (mark i.val).property))
    have hz' := mem_ball.mp (row.windows_near i hi)
    have hm' := mem_closedBall.mp (inBall hm)
    apply mem_closedBall.mpr
    have hnear := hz'.le.trans (accuracy_bound htail n)
    have htri := dist_triangle z (mark i.val : E) 0
    change dist z 0 ≤ R + tail / 4
    linarith only [hnear, hm', htri]
  obtain ⟨fixedH, fixedJ⟩ := row.realized.batch.fixed_outside
  refine ⟨windows, ?_, ?_, ?_⟩
  · intro x hx
    have hg : row.g (H₀ x) = H₀ x :=
      row.first.fixed (fun hi => hx (sub (interior_subset hi)))
    exact hg
  · intro x hx
    have hg : row.g (H₀ x) = H₀ x :=
      row.first.fixed (fun hi => hx (sub (interior_subset hi)))
    have hh : row.h (H₀ x) = H₀ x := fixedH (fun hi => hx (windows hi))
    change row.h (row.g (H₀ x)) = H₀ x
    rw [hg, hh]
  · intro x hx
    have hg : row.g (H₀ x) = H₀ x :=
      row.first.fixed (fun hi => hx (sub (interior_subset hi)))
    have hh : row.h (H₀ x) = H₀ x := fixedH (fun hi => hx (windows hi))
    have hj : row.j (H₀ x) = H₀ x := fixedJ (fun hi => hx (windows hi))
    change row.j (row.h (row.g (H₀ x))) = H₀ x
    rw [hg, hh, hj]

private theorem pointwise_le_drift {H₀ F G : E ≃ₜ E} {S K : Set E}
    (hK : IsCompact K) (fK : MapsTo F S K) (gK : MapsTo G S K)
    (fixF : EqOn F H₀ Sᶜ) (fixG : EqOn G H₀ Sᶜ) (x : E) :
    dist (G x) (F x) ≤ BingTwoLocalUpdates.drift F G := by
  unfold BingTwoLocalUpdates.drift
  refine le_ciSup (f := fun z : E => dist (G z) (F z)) ?_ x
  refine ⟨diam K, ?_⟩
  rintro _ ⟨z, rfl⟩
  change dist (G z) (F z) ≤ diam K
  by_cases hz : z ∈ S
  · exact dist_le_diam_of_mem hK.isBounded (gK hz) (fK hz)
  · rw [fixF hz, fixG hz, dist_self]
    exact diam_nonneg

/-- On the actual rows the two final updates change both maps by a
uniformly null amount in the ambient Euclidean metric. The proof uses
boundedness before reading the conditional supremum as a pointwise bound. -/
theorem original_row_uniform_local_change {T D : ℕ → Set E} {B K : Set E}
    {H₀ : E ≃ₜ E} {tail : ℝ} {n : ℕ} (row : Row T D B H₀ tail n)
    (hK : IsCompact K) (hB : B ⊆ K) (hWin : (⋃ i, row.U i) ⊆ K) :
    ∀ x, dist (row.final x) (row.incoming x) < accuracy tail n / 2 ∧
      dist (row.final.symm x) (row.incoming.symm x) < accuracy tail n / 2 := by
  let S := H₀ ⁻¹' K
  let F := row.incoming
  let G := F.trans row.h
  let J := row.final
  have hS : IsCompact S := H₀.isCompact_preimage.mpr hK
  obtain ⟨fixedH, fixedJ⟩ := row.realized.batch.fixed_outside
  have outF : EqOn F H₀ Sᶜ := by
    intro x hx
    exact row.first.fixed (fun hi => hx (hB (interior_subset hi)))
  have outG : EqOn G H₀ Sᶜ := by
    intro x hx
    change row.h (F x) = H₀ x
    rw [outF hx, fixedH (fun hi => hx (hWin hi)), id_eq]
  have outJ : EqOn J H₀ Sᶜ := by
    intro x hx
    change row.j (G x) = H₀ x
    rw [outG hx, fixedJ (fun hi => hx (hWin hi)), id_eq]
  obtain ⟨fK, fS, fi⟩ := working_pair_of_exterior H₀ F K outF
  obtain ⟨gK, gS, gi⟩ := working_pair_of_exterior H₀ G K outG
  obtain ⟨jK, jS, ji⟩ := working_pair_of_exterior H₀ J K outJ
  have pos (V W : E ≃ₜ E) : 0 ≤ BingTwoLocalUpdates.drift V W :=
    Real.iSup_nonneg fun _ => dist_nonneg
  have cost := row.realized.total_cost.2
  change BingTwoLocalUpdates.drift F G + BingTwoLocalUpdates.drift F.symm G.symm +
    BingTwoLocalUpdates.drift G J + BingTwoLocalUpdates.drift G.symm J.symm <
      accuracy tail n / 2 at cost
  intro x
  constructor
  · have p₁ := pointwise_le_drift hK fK gK outF outG x
    have p₂ := pointwise_le_drift hK gK jK outG outJ x
    have tri := dist_triangle (J x) (G x) (F x)
    change dist (J x) (F x) < _
    linarith only [cost, p₁, p₂, tri, pos F.symm G.symm, pos G.symm J.symm]
  · have p₁ := pointwise_le_drift hS fS gS fi gi x
    have p₂ := pointwise_le_drift hS gS jS gi ji x
    have tri := dist_triangle (J.symm x) (G.symm x) (F.symm x)
    change dist (J.symm x) (F.symm x) < _
    linarith only [cost, p₁, p₂, tri, pos F G, pos G J]

private theorem equicontinuous_of_uniform_null_change
    {X Y : Type*} [MetricSpace X] [MetricSpace Y] [CompactSpace X]
    {F G : ℕ → X → Y} (c : ℕ → ℝ)
    (hc : Tendsto c atTop (𝓝 0)) (hF : ∀ n, Continuous (F n))
    (small : ∀ n x, dist (F n x) (G n x) ≤ c n)
    (modG : UniformEquicontinuous G) : UniformEquicontinuous F := by
  apply Metric.uniformEquicontinuous_iff.mpr
  intro ε hε
  have ε₃ : 0 < ε / 3 := by positivity
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hc.eventually_lt_const ε₃)
  obtain ⟨δ, hδ, near⟩ := Metric.uniformEquicontinuous_iff.mp modG (ε / 3) ε₃
  have finite : UniformEquicontinuous (fun (i : Fin N) => F i.val) :=
    uniformEquicontinuous_finite.mpr fun i =>
      CompactSpace.uniformContinuous_of_continuous (hF i.val)
  obtain ⟨δ₁, hδ₁, near₁⟩ := Metric.uniformEquicontinuous_iff.mp finite ε hε
  refine ⟨min δ δ₁, lt_min hδ hδ₁, ?_⟩
  intro x y hxy n
  by_cases hn : n < N
  · exact near₁ x y (hxy.trans_le (min_le_right _ _)) ⟨n, hn⟩
  · have small₁ := (small n x).trans_lt (hN n (not_lt.mp hn))
    have small₂ := (small n y).trans_lt (hN n (not_lt.mp hn))
    have mid := near x y (hxy.trans_le (min_le_left _ _)) n
    have tri := dist_triangle4 (F n x) (G n x) (G n y) (F n y)
    rw [dist_comm (G n y) (F n y)] at tri
    linarith

/-- Equicontinuity of the final pair on the common compact domains is
equivalent to equicontinuity of the incoming pair. The changes inside a row
have a summably vanishing bound, and the finite initial segment is automatic. -/
theorem original_row_moduli_iff_incoming {T D : ℕ → Set E} {B K : Set E}
    {H₀ : E ≃ₜ E} {tail : ℝ} (rows : (n : ℕ) → Row T D B H₀ tail n)
    (hK : IsCompact K) (hB : B ⊆ K) (hWin : ∀ n, (⋃ i, (rows n).U i) ⊆ K) :
    let S := H₀ ⁻¹' K
    (UniformEquicontinuous (fun (n : ℕ) (x : S) => (rows n).final x) ∧
      UniformEquicontinuous (fun (n : ℕ) (x : K) => (rows n).final.symm x)) ↔
    (UniformEquicontinuous (fun (n : ℕ) (x : S) => (rows n).incoming x) ∧
      UniformEquicontinuous (fun (n : ℕ) (x : K) => (rows n).incoming.symm x)) := by
  let S := H₀ ⁻¹' K
  let _ : CompactSpace S := isCompact_iff_compactSpace.mp (H₀.isCompact_preimage.mpr hK)
  let _ : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let c := fun n => accuracy tail n / 2
  have hc : Tendsto c atTop (𝓝 0) := by
    simpa [c] using ((summable_accuracy tail).tendsto_atTop_zero.div_const (2 : ℝ))
  have small := fun n => original_row_uniform_local_change (rows n) hK hB (hWin n)
  constructor
  · rintro ⟨forward, inverse⟩
    exact ⟨equicontinuous_of_uniform_null_change c hc
      (fun n => (rows n).incoming.continuous.comp continuous_subtype_val)
      (fun n x => by rw [dist_comm]; exact (small n (x : E)).1.le) forward,
      equicontinuous_of_uniform_null_change c hc
      (fun n => (rows n).incoming.symm.continuous.comp continuous_subtype_val)
      (fun n x => by rw [dist_comm]; exact (small n (x : E)).2.le) inverse⟩
  · rintro ⟨forward, inverse⟩
    exact ⟨equicontinuous_of_uniform_null_change c hc
      (fun n => (rows n).final.continuous.comp continuous_subtype_val)
      (fun n x => (small n (x : E)).1.le) forward,
      equicontinuous_of_uniform_null_change c hc
      (fun n => (rows n).final.symm.continuous.comp continuous_subtype_val)
      (fun n x => (small n (x : E)).2.le) inverse⟩

/-- Uniform convergence of both directions allows a further common
subsequence with actual summable whole-space increments. -/
theorem geometric_subsequence (J : ℕ → E ≃ₜ E) {f g : E → E}
    (hf : TendstoUniformly (fun n x => J n x) f atTop)
    (hg : TendstoUniformly (fun n x => (J n).symm x) g atTop) :
    ∃ τ : ℕ → ℕ, StrictMono τ ∧
      (∀ n x, dist (J (τ n) x) (J (τ (n + 1)) x) ≤ 2 * accuracy 1 n) ∧
      (∀ n x, dist ((J (τ n)).symm x) ((J (τ (n + 1))).symm x) ≤ 2 * accuracy 1 n) := by
  have pos (n : ℕ) : 0 < accuracy 1 n := accuracy_pos (by norm_num) n
  have threshold (n : ℕ) : ∃ m : ℕ, ∀ k ≥ m,
      (∀ x, dist (f x) (J k x) < accuracy 1 n) ∧
      (∀ x, dist (g x) ((J k).symm x) < accuracy 1 n) :=
    eventually_atTop.mp ((Metric.tendstoUniformly_iff.mp hf _ (pos n)).and
      (Metric.tendstoUniformly_iff.mp hg _ (pos n)))
  choose m hm using threshold
  let τ : ℕ → ℕ := Nat.rec (m 0) (fun n prev => max (prev + 1) (m (n + 1)))
  have mono : StrictMono τ := by
    apply strictMono_nat_of_lt_succ
    intro n
    exact (Nat.lt_succ_self (τ n)).trans_le (le_max_left _ _)
  have above (n : ℕ) : m n ≤ τ n := by
    cases n with
    | zero => exact le_rfl
    | succ n => exact le_max_right _ _
  refine ⟨τ, mono, ?_, ?_⟩
  · intro n x
    have h₁ := (hm n (τ n) (above n)).1 x
    have h₂ := (hm (n + 1) (τ (n + 1)) (above (n + 1))).1 x
    have h₃ := dist_triangle (J (τ n) x) (f x) (J (τ (n + 1)) x)
    rw [dist_comm (J (τ n) x) (f x)] at h₃
    linarith [accuracy_succ_le (tail := 1) (by norm_num) n]
  · intro n x
    have h₁ := (hm n (τ n) (above n)).2 x
    have h₂ := (hm (n + 1) (τ (n + 1)) (above (n + 1))).2 x
    have h₃ := dist_triangle ((J (τ n)).symm x) (g x) ((J (τ (n + 1))).symm x)
    rw [dist_comm ((J (τ n)).symm x) (g x)] at h₃
    linarith [accuracy_succ_le (tail := 1) (by norm_num) n]

/-- The same original rows supply the image approximation, and their
subsequence preserves the original dense mark limits. The two compact-set
moduli are the further continuity information used in the construction. -/
theorem reconstruct_original_rows {T D : ℕ → Set E} {B S K : Set E}
    {H₀ : E ≃ₜ E} {tail : ℝ}
    (rows : (n : ℕ) → Row T D B H₀ tail n)
    (hS : IsCompact S) (hK : IsCompact K)
    (forward : ∀ n, MapsTo (rows n).final S K)
    (inverse : ∀ n, MapsTo (rows n).final.symm K S)
    (outForward : ∀ n, EqOn (rows n).final H₀ Sᶜ)
    (outInverse : ∀ n, EqOn (rows n).final.symm H₀.symm Kᶜ)
    (modForward : UniformEquicontinuous (fun (n : ℕ) (x : S) => (rows n).final x))
    (modInverse : UniformEquicontinuous (fun (n : ℕ) (x : K) => (rows n).final.symm x)) :
    ∃ (σ : ℕ → ℕ) (H : E ≃ₜ E), StrictMono σ ∧
      TendstoUniformly (fun n x => (rows (σ n)).final x) H atTop ∧
      TendstoUniformly (fun n x => (rows (σ n)).final.symm x) H.symm atTop ∧
      H '' A = fixedWordBoundary ∧
      ∀ i, H (sphereParameter i : E) = (mark i : E) := by
  obtain ⟨σ, σmono, f, g, hf, hg⟩ :=
    same_subsequence_of_two_moduli (fun n => (rows n).final) H₀ hS hK
      forward inverse outForward outInverse modForward modInverse
  obtain ⟨τ, τmono, step, stepInv⟩ := geometric_subsequence
    (fun n => (rows (σ n)).final) hf hg
  let φ := σ ∘ τ
  have mono : StrictMono φ := σmono.comp τmono
  have hstep : ∀ n x, dist ((rows (φ n)).final x) ((rows (φ (n + 1))).final x) ≤
      2 * accuracy 1 n := step
  have hstepInv : ∀ n x,
      dist ((rows (φ n)).final.symm x) ((rows (φ (n + 1))).final.symm x) ≤
        2 * accuracy 1 n := stepInv
  have hc : Tendsto (fun n => accuracy tail (φ n)) atTop (𝓝 0) :=
    (summable_accuracy tail).tendsto_atTop_zero.comp mono.tendsto_atTop
  have closeForward (n : ℕ) (x : E) (hx : x ∈ A) :
      ∃ q ∈ fixedWordBoundary, dist ((rows (φ n)).final x) q ≤ accuracy tail (φ n) := by
    obtain ⟨q, hq, near⟩ := (BingCofinalSphereImages.sphere_image_boundary_distance
      (rows (φ n))).1 _ (mem_image_of_mem _ hx)
    exact ⟨q, hq, near.le⟩
  have closeInverse (n : ℕ) (q : E) (hq : q ∈ fixedWordBoundary) :
      ∃ x ∈ A, dist ((rows (φ n)).final x) q ≤ accuracy tail (φ n) := by
    obtain ⟨_, ⟨x, hx, rfl⟩, near⟩ :=
      (BingCofinalSphereImages.sphere_image_boundary_distance (rows (φ n))).2 q hq
    exact ⟨x, hx, (dist_comm _ _).trans_le near.le⟩
  obtain ⟨H, hH, hHi, hImage⟩ :=
    BingAmbientImageLimit.exists_homeomorph_of_summable_control_and_image_approximation
      (fun n => (rows (φ n)).final) (fun n => 2 * accuracy 1 n)
      ((summable_accuracy 1).mul_left 2) hstep hstepInv
      (show IsCompact A from isCompact_sphere (0 : E) 1)
      fixedWordBoundary_isCompact.isClosed (fun n => accuracy tail (φ n)) hc closeForward closeInverse
  refine ⟨φ, H, mono, hH, hHi, hImage, ?_⟩
  intro i
  have trace : Tendsto (fun n => (rows n).final (sphereParameter i : E)) atTop (𝓝 (mark i : E)) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    filter_upwards [eventually_ge_atTop i, (summable_accuracy tail).tendsto_atTop_zero.eventually_lt_const hε]
      with n hin hδ
    exact ((rows n).marked_distance (hin.trans_lt (rows n).prefix_gt)).trans hδ
  exact tendsto_nhds_unique (hH.tendsto_at (sphereParameter i : E)) (trace.comp mono.tendsto_atTop)

/-- On a certified common ball, only the two moduli of the incoming rows
are needed. The original finite batches themselves provide all the range and
exterior conditions for the final rows. -/
theorem reconstruct_original_rows_of_incoming_moduli
    {T D : ℕ → Set E} {B K : Set E} {H₀ : E ≃ₜ E} {tail : ℝ}
    (rows : (n : ℕ) → Row T D B H₀ tail n)
    (hK : IsCompact K) (hB : B ⊆ K) (hWin : ∀ n, (⋃ i, (rows n).U i) ⊆ K)
    (modForward : UniformEquicontinuous (fun (n : ℕ) (x : H₀ ⁻¹' K) => (rows n).incoming x))
    (modInverse : UniformEquicontinuous (fun (n : ℕ) (x : K) => (rows n).incoming.symm x)) :
    ∃ (σ : ℕ → ℕ) (H : E ≃ₜ E), StrictMono σ ∧
      TendstoUniformly (fun n x => (rows (σ n)).final x) H atTop ∧
      TendstoUniformly (fun n x => (rows (σ n)).final.symm x) H.symm atTop ∧
      H '' A = fixedWordBoundary ∧
      ∀ i, H (sphereParameter i : E) = (mark i : E) := by
  let S := H₀ ⁻¹' K
  have out (n : ℕ) : EqOn (rows n).final H₀ Sᶜ := by
    intro x hx
    obtain ⟨fixedH, fixedJ⟩ := (rows n).realized.batch.fixed_outside
    have hg : (rows n).g (H₀ x) = H₀ x :=
      (rows n).first.fixed (fun hi => hx (hB (interior_subset hi)))
    have hh : (rows n).h (H₀ x) = H₀ x := fixedH (fun hi => hx (hWin n hi))
    have hj : (rows n).j (H₀ x) = H₀ x := fixedJ (fun hi => hx (hWin n hi))
    change (rows n).j ((rows n).h ((rows n).g (H₀ x))) = H₀ x
    rw [hg, hh, hj]
  have book := fun n => working_pair_of_exterior H₀ (rows n).final K (out n)
  obtain ⟨fwd, inv⟩ := (original_row_moduli_iff_incoming rows hK hB hWin).mpr ⟨modForward, modInverse⟩
  exact reconstruct_original_rows rows (H₀.isCompact_preimage.mpr hK) hK
    (fun n => (book n).1) (fun n => (book n).2.1) out (fun n => (book n).2.2) fwd inv

end RauzyN4.BingReconstructionCompactness
