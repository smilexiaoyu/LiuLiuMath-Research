import RauzyN4.BingCompatibleBoundaryRefinement
import RauzyN4.BingExactDenseInterpolation
import RauzyN4.BingAmbientLimit

/-! One sequence for all the actual boundary marks. Each target acquires a
fixed source on the round sphere. All later stages keep this source, and the
whole forward family has the prescribed summable uniform motion bound. -/
noncomputable section
open Set Metric Filter Topology
namespace RauzyN4.BingForwardMarkedIteration
open BingOriginalDenseMarks BingActualFixedWordThreeColor
open BingCompatibleBoundaryRefinement

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 3000000

/-- Every target has one persistent source. The statements about inverse values
refer to marked points. The uniform step and tail estimates apply on all of E. -/
structure ForwardMarkedLimit (b : ℕ → ℝ) (H : ℕ → E ≃ₜ E) (f : E → E)
    (source : ℕ → ↥A) : Prop where
  motion : ∀ n x, dist (H n x) (H (n+1) x) ≤ b n
  away_step : ∀ n y, y ∉ thickening (b n / 3) fixedWordBoundary →
    (H (n+1)).symm y = (H n).symm y
  uniform : TendstoUniformly (fun n => (H n : E → E)) f atTop
  tails : ∀ n x, dist (H n x) (f x) ≤ ∑' m, b (n + m)
  continuous : Continuous f
  source_injective : Function.Injective source
  exact : ∀ i n, i < n → H n (source i : E) = (mark i : E)
  inverse_exact : ∀ i n, i < n → (H n).symm (mark i : E) = (source i : E)
  limit_exact : ∀ i, f (source i : E) = (mark i : E)
  covers_boundary : fixedWordBoundary ⊆ f '' A

/-- With a fine enough initial prefix on the seed sphere, all remaining
prefixes can be interpolated with a single prescribed summable forward budget. -/
theorem exists_forward_marked_limit_from_seed (b : ℕ → ℝ)
    (hb : ∀ n, 0 < b n) (hs : Summable b) :
    ∃ N₀ : ℕ, ∀ H₀ : E ≃ₜ E, (∀ i < N₀, (mark i : E) ∈ H₀ '' A) →
      ∃ (H : ℕ → E ≃ₜ E) (f : E → E) (source : ℕ → ↥A),
        H 0 = H₀ ∧ ForwardMarkedLimit b H f source := by
  classical
  choose δ hδ refinePrefix using fun n =>
    exists_supported_refinement_radius (div_pos (hb n) (by norm_num : 0 < (3 : ℝ)))
  obtain ⟨N, hN, hnet⟩ := exists_strictMono_prefix_nets δ hδ
  refine ⟨N 0, ?_⟩
  intro H₀ hseed
  let Stage (n : ℕ) := {H : E ≃ₜ E // ∀ i < N n, (mark i : E) ∈ H '' A}
  have advance (n : ℕ) (V : Stage n) : ∃ W : Stage (n+1),
      (∀ i < N n, W.val (V.val.symm (mark i : E)) = (mark i : E)) ∧
      (∀ x, dist (V.val x) (W.val x) ≤ b n) ∧
      ∀ y, y ∉ thickening (b n / 3) fixedWordBoundary → W.val.symm y = V.val.symm y := by
    obtain ⟨k, hfix, him, hcost, _, hsupp⟩ := refinePrefix n V.val (N n) (N (n+1))
      V.property (hnet n)
    refine ⟨⟨V.val.trans k, him⟩, ?_, ?_, ?_⟩
    · intro i hi
      simpa only [Homeomorph.trans_apply, Homeomorph.apply_symm_apply] using hfix i hi
    · intro x
      change dist (V.val x) (k (V.val x)) ≤ b n
      rw [dist_comm]
      calc
        dist (k (V.val x)) (V.val x) ≤ 3 * (b n / 3) := hcost _
        _ = b n := by ring
    · intro y hy
      change V.val.symm (k.symm y) = V.val.symm y
      have hky : k y = y := hsupp hy
      exact congrArg V.val.symm (k.injective ((k.apply_symm_apply y).trans hky.symm))
  let D : (n : ℕ) → Stage n :=
    Nat.rec (motive := Stage) ⟨H₀, hseed⟩ (fun n V => (advance n V).choose)
  let H (n : ℕ) : E ≃ₜ E := (D n).val
  have step (n : ℕ) := (advance n (D n)).choose_spec
  have hfor (n : ℕ) (x : E) : dist (H n x) (H (n+1) x) ≤ b n := (step n).2.1 x
  have hij (i n : ℕ) (hi : i < N n) :
      (H (n+1)).symm (mark i : E) = (H n).symm (mark i : E) :=
    (H (n+1)).injective (((H (n+1)).apply_symm_apply _).trans ((step n).1 i hi).symm)
  have hiN (i : ℕ) : i < N (i+1) := (Nat.lt_succ_self i).trans_le (hN.id_le _)
  let x (i : ℕ) : E := (H (i+1)).symm (mark i : E)
  have hxA (i : ℕ) : x i ∈ A := by
    obtain ⟨z, hz, h⟩ := (D (i+1)).property i (hiN i)
    change (H (i+1)).symm (mark i : E) ∈ A
    change H (i+1) z = (mark i : E) at h
    rwa [← h, Homeomorph.symm_apply_apply]
  let source (i : ℕ) : ↥A := ⟨x i, hxA i⟩
  have hiInv (i n : ℕ) (hn : i+1 ≤ n) : (H n).symm (mark i : E) = x i := by
    induction n, hn using Nat.le_induction with
    | base => rfl
    | succ n hn ih => exact (hij i n (lt_of_lt_of_le (hiN i) (hN.monotone hn))).trans ih
  have hiFor (i n : ℕ) (hn : i < n) : H n (source i : E) = (mark i : E) := by
    change H n (x i) = (mark i : E)
    rw [← hiInv i n hn, Homeomorph.apply_symm_apply]
  obtain ⟨f, hlim, htail⟩ := BingAmbientLimit.exists_uniformLimit_of_summable_dist
    (fun n => (H n : E → E)) b hs hfor
  have hfc : Continuous f := hlim.continuous (Eventually.of_forall (fun n => (H n).continuous)).frequently
  have hfmark (i : ℕ) : f (source i : E) = (mark i : E) := by
    have heq := (eventually_gt_atTop i).mono (fun n hn => (hiFor i n hn).symm)
    exact tendsto_nhds_unique (hlim.tendsto_at (source i : E)) (tendsto_const_nhds.congr' heq)
  have hsinj : Function.Injective source := by
    intro i j hij'
    exact coe_mark_injective ((hfmark i).symm.trans
      ((congrArg (fun u : ↥A => f (u : E)) hij').trans (hfmark j)))
  refine ⟨H, f, source, rfl, hfor, fun n => (step n).2.2, hlim, htail,
    hfc, hsinj, hiFor, hiInv, hfmark, ?_⟩
  rw [fixedWordBoundary_eq_closure_range_mark]
  apply closure_minimal _ ((isCompact_sphere (0 : E) 1).image hfc).isClosed
  rintro _ ⟨i, rfl⟩
  exact ⟨(source i : E), (source i).property, hfmark i⟩

/-- Unconditional specialization to the original n4 boundary. -/
theorem exists_fixed_word_forward_marked_limit (b : ℕ → ℝ)
    (hb : ∀ n, 0 < b n) (hs : Summable b) :
    ∃ (H : ℕ → E ≃ₜ E) (f : E → E) (source : ℕ → ↥A), ForwardMarkedLimit b H f source := by
  obtain ⟨N, hN⟩ := exists_forward_marked_limit_from_seed b hb hs
  obtain ⟨_, G, _, _, _, _, hh, _, _⟩ :=
    BingExactDenseInterpolation.exists_fixed_word_exact_dense_interpolation
  obtain ⟨H,f,s,_,h⟩ := hN (G N) (fun i hi => ⟨sphereParameter i,
    (sphereParameter i).property, hh N i hi⟩)
  exact ⟨H,f,s,h⟩

end RauzyN4.BingForwardMarkedIteration

