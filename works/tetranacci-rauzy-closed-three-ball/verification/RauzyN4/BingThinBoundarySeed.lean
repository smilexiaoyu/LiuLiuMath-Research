import RauzyN4.BingNowhereDenseBoundarySource
import RauzyN4.BingParametrizedDenseApproximants
import RauzyN4.BingForwardOffBoundary
import RauzyN4.BingForwardLimitFibers
import RauzyN4.BingCoherentMarkedStages

/-! Choosing the first sphere at a prescribed geometric precision keeps every
later sphere in that same tube of the original projected-prefix boundary. -/
noncomputable section
open Set Metric Filter Topology
namespace RauzyN4.BingThinBoundarySeed
open BingOriginalDenseMarks BingActualFixedWordThreeColor BingForwardMarkedIteration
open BingCompatibleBoundaryRefinement

set_option autoImplicit false
set_option Elab.async false

/-- For a single forward chain, every point of the original boundary is
uniformly close to the whole stage image at every sufficiently late stage. -/
theorem eventually_boundary_covered {b : ℕ → ℝ} {H : ℕ → E ≃ₜ E} {f : E → E}
    {s : ℕ → ↥A} (F : ForwardMarkedLimit b H f s) (η : ℝ) (hη : 0 < η) :
    ∀ᶠ n : ℕ in atTop, fixedWordBoundary ⊆ thickening η (H n '' A) := by
  obtain ⟨N, hN⟩ := exists_prefix_net η hη
  filter_upwards [eventually_ge_atTop N] with n hn y hy
  obtain ⟨i, hi, hd⟩ := hN y hy
  exact mem_thickening_iff.mpr ⟨(mark i : E), ⟨s i, (s i).property,
    F.exact i n (hi.trans_le hn)⟩, hd⟩

private theorem all_images_in_seed_tube {b : ℕ → ℝ} {H : ℕ → E ≃ₜ E} {f : E → E}
    {s : ℕ → ↥A} (F : ForwardMarkedLimit b H f s) {r : ℝ}
    (hb : ∀ n, b n / 3 ≤ r) (hseed : H 0 '' A ⊆ thickening r fixedWordBoundary) :
    (∀ n, H n '' A ⊆ thickening r fixedWordBoundary) ∧
    f '' A ⊆ cthickening r fixedWordBoundary := by
  have hr (n : ℕ) : H n '' A ⊆ thickening r fixedWordBoundary := by
    induction n with
    | zero => exact hseed
    | succ n ih =>
      rintro _ ⟨x, hx, rfl⟩
      by_contra h
      have he := F.away_step n (H (n+1) x)
        (fun hmem => h (thickening_mono (hb n) fixedWordBoundary hmem))
      rw [Homeomorph.symm_apply_apply] at he
      have he' : H n x = H (n+1) x :=
        (congrArg (H n) he).trans ((H n).apply_symm_apply _)
      exact h (he' ▸ ih (mem_image_of_mem _ hx))
  refine ⟨hr, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  apply isClosed_cthickening.mem_of_tendsto (F.uniform.tendsto_at x)
  exact Eventually.of_forall fun n => thickening_subset_cthickening _ _ (hr n (mem_image_of_mem _ hx))

/-- An arbitrarily thin tube can be prescribed before the seed. The same
chosen chain has a dense source complement and interpolates every dense mark. -/
theorem exists_thin_supported_forward_limit (a : E) (ha : a ∈ fixedWordBoundaryᶜ)
    (κ : ℝ) (hκ : 0 < κ) (b : ℕ → ℝ) (hb : ∀ n, 0 < b n) (hs : Summable b)
    (hbκ : ∀ n, b n / 3 ≤ κ / 2) :
    ∃ (H : ℕ → E ≃ₜ E) (f : E → E) (s : ℕ → ↥A),
      ForwardMarkedLimit b H f s ∧ Dense (f ⁻¹' fixedWordBoundaryᶜ) ∧
      (∀ n, H n '' A ⊆ thickening (κ/2) fixedWordBoundary) ∧
      (∀ η > 0, ∀ᶠ n : ℕ in atTop, fixedWordBoundary ⊆ thickening η (H n '' A)) ∧
      fixedWordBoundary ⊆ f '' A ∧ f '' A ⊆ thickening κ fixedWordBoundary ∧
      hausdorffDist (f '' A) fixedWordBoundary < κ := by
  obtain ⟨N, run⟩ := BingNowhereDenseBoundarySource.exists_guarded_forward_limit_from_seed b hb hs
  obtain ⟨H₀, h₀⟩ := BingParametrizedDenseApproximants.exists_fixed_word_parametrized_stage
    a ha N (κ/2) (half_pos hκ)
  obtain ⟨H,f,s,hstart,F,hdense⟩ := run H₀ (fun i hi =>
    ⟨(sphereParameter i : E), (sphereParameter i).property, h₀.forward_mark i hi.le⟩)
  obtain ⟨hall, hlim⟩ := all_images_in_seed_tube F hbκ (hstart.symm ▸ h₀.sphere_subset)
  have hsmall := hlim.trans (cthickening_subset_thickening' hκ (half_lt_self hκ) fixedWordBoundary)
  let r := (κ/2 + κ) / 2
  have hmid : κ/2 < r := by dsimp [r]; linarith
  have hr : 0 < r := (half_pos hκ).trans hmid
  have hrκ : r < κ := by dsimp [r]; linarith
  have hdist : hausdorffDist (f '' A) fixedWordBoundary ≤ r := by
    apply hausdorffDist_le_of_mem_dist hr.le
    · intro x hx
      obtain ⟨y, hy, hxy⟩ := mem_thickening_iff.mp
        (cthickening_subset_thickening' hr hmid _ (hlim hx))
      exact ⟨y, hy, hxy.le⟩
    · intro y hy
      exact ⟨y, F.covers_boundary hy, by simpa only [dist_self] using hr.le⟩
  exact ⟨H,f,s,F,hdense,hall,eventually_boundary_covered F,F.covers_boundary,hsmall,hdist.trans_lt hrκ⟩

/-- At any given positive precision the genuine boundary has a forward
approximation supported near it, with singleton fibers away from the
boundary and a closed nowhere dense preimage of the boundary. -/
theorem exists_fixed_word_thin_forward_limit (κ : ℝ) (hκ : 0 < κ) :
    ∃ (H : ℕ → E ≃ₜ E) (f : E → E) (s : ℕ → ↥A),
      ForwardMarkedLimit (BingCoherentMarkedStages.budget κ) H f s ∧
      IsProperMap f ∧ Function.Surjective f ∧ Dense (f ⁻¹' fixedWordBoundaryᶜ) ∧
      (∀ n, H n '' A ⊆ thickening (κ/2) fixedWordBoundary) ∧
      (∀ η > 0, ∀ᶠ n : ℕ in atTop, fixedWordBoundary ⊆ thickening η (H n '' A)) ∧
      fixedWordBoundary ⊆ f '' A ∧ hausdorffDist (f '' A) fixedWordBoundary < κ ∧
      (∀ y ∉ fixedWordBoundary, ∃! x, f x = y) ∧
      ∀ y, BingForwardLimitFibers.CellularFiberBasis H f y := by
  obtain ⟨a, ha⟩ := Set.nonempty_compl.mpr fixedWordBoundary_isCompact.ne_univ
  let b := BingCoherentMarkedStages.budget κ
  have hb := BingCoherentMarkedStages.budget_summable κ
  obtain ⟨H,f,s,F,hdense,hall,htail,hcovers,_,hdist⟩ :=
    exists_thin_supported_forward_limit a ha κ hκ b
      (BingCoherentMarkedStages.budget_pos hκ) hb
      (fun n => by dsimp [b]; linarith [BingCoherentMarkedStages.budget_le hκ.le n])
  obtain ⟨hp, hsurj⟩ := BingForwardLimitFibers.proper_surjective_of_forward_limit H f F.uniform
  have hρ : Tendsto (fun n => b n / 3) atTop (𝓝 0) := by
    simpa only [zero_div] using hb.tendsto_atTop_zero.div_const (3 : ℝ)
  refine ⟨H,f,s,F,hp,hsurj,hdense,hall,htail,hcovers,hdist,?_,
    BingForwardLimitFibers.cellularFiberBasis_of_forward_limit H f F.uniform⟩
  intro y hy
  exact BingBoundarySupportedInverse.existsUnique_fiber_off_boundary
    fixedWordBoundary_isCompact.isClosed H hρ F.away_step F.uniform hy

end RauzyN4.BingThinBoundarySeed

