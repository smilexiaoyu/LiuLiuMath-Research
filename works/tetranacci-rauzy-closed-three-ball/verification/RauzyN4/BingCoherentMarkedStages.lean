import Mathlib

/-! Selection of marked ambient stages around one fixed coarse approximation. -/

open Set Filter Metric
open scoped Topology

namespace RauzyN4.BingCoherentMarkedStages

/-- `W n j q Y` retains the witnesses from the geometric construction at
reference index `j`, for the actual correction `q` and actual moved set `Y`. -/
structure CoherentStages {X : Type*} [MetricSpace X]
    (base : X ≃ₜ X) (A B : Set X) (κ c : ℝ) (s : ℕ → ℝ)
    (W : ℕ → ℕ → (X ≃ₜ X) → Set X → Prop)
    (j : ℕ → ℕ) (q H : ℕ → (X ≃ₜ X)) : Prop where
  strictMono : StrictMono j
  assembled : ∀ n, H n = base.trans (q n)
  image_eq : ∀ n, (H n) '' A = (q n) '' (base '' A)
  witnesses : ∀ n, W n (j n) (q n) ((H n) '' A)
  forward_from_base : ∀ n x, dist (base x) (H n x) ≤ s n
  inverse_from_base : ∀ n x, dist (base.symm x) ((H n).symm x) ≤ s n
  forward_step : ∀ n x, dist (H n x) (H (n + 1) x) ≤ s n + s (n + 1)
  inverse_step : ∀ n x, dist ((H n).symm x) ((H (n + 1)).symm x) ≤ s n + s (n + 1)
  image_near : ∀ n, (H n) '' A ⊆ thickening (κ + c) B
  boundary_near : ∀ n, B ⊆ thickening (κ + c) ((H n) '' A)

private theorem adjacent_bound {X : Type*} [MetricSpace X] (a : X) (f : ℕ → X)
    (s : ℕ → ℝ) (h : ∀ n, dist a (f n) ≤ s n) (n : ℕ) :
    dist (f n) (f (n + 1)) ≤ s n + s (n + 1) := by
  have hback : dist (f n) a ≤ s n := by
    rw [dist_comm (f n) a]
    exact h n
  exact (dist_triangle (f n) a (f (n + 1))).trans (add_le_add hback (h (n + 1)))

/-- Extract a strictly increasing sequence of reference indices while keeping
the same local witnesses, and form one sequence of actual ambient maps. -/
theorem exists_coherent_stages_of_eventual_moves
    {X : Type*} [MetricSpace X] (base : X ≃ₜ X) (A B : Set X) (κ c : ℝ)
    (s : ℕ → ℝ) (W : ℕ → ℕ → (X ≃ₜ X) → Set X → Prop)
    (hAB : base '' A ⊆ thickening κ B) (hBA : B ⊆ thickening κ (base '' A))
    (hs : ∀ n, s n ≤ c)
    (produce : ∀ n : ℕ, ∀ᶠ j : ℕ in atTop, ∃ q : X ≃ₜ X,
      (∀ x, dist (base x) ((base.trans q) x) ≤ s n) ∧
      (∀ x, dist (base.symm x) ((base.trans q).symm x) ≤ s n) ∧
      W n j q (q '' (base '' A))) :
    ∃ (j : ℕ → ℕ) (q H : ℕ → (X ≃ₜ X)), CoherentStages base A B κ c s W j q H := by
  classical
  obtain ⟨j, hj, selected⟩ := Filter.extraction_forall_of_eventually produce
  choose q hq hqinv hw using selected
  let H : ℕ → X ≃ₜ X := fun n => base.trans (q n)
  have hI (n : ℕ) : (H n) '' A = (q n) '' (base '' A) :=
    (Set.image_image (q n) base A).symm
  have hf (n : ℕ) (x : X) : dist (base x) (H n x) ≤ s n := hq n x
  have hg (n : ℕ) (x : X) : dist (base.symm x) ((H n).symm x) ≤ s n := hqinv n x
  refine ⟨j, q, H, ?_⟩
  refine {
    strictMono := hj
    assembled := fun _ => rfl
    image_eq := hI
    witnesses := fun n => (hI n).symm ▸ hw n
    forward_from_base := hf
    inverse_from_base := hg
    forward_step := fun n x => adjacent_bound (base x) (fun k => H k x) s (fun k => hf k x) n
    inverse_step := fun n x =>
      adjacent_bound (base.symm x) (fun k => (H k).symm x) s (fun k => hg k x) n
    image_near := ?_
    boundary_near := ?_ }
  · rintro n _ ⟨x, hx, rfl⟩
    obtain ⟨b, hb, hxb⟩ := mem_thickening_iff.mp (hAB (mem_image_of_mem base hx))
    refine mem_thickening_iff.mpr ⟨b, hb, ?_⟩
    calc
      dist (H n x) b ≤ dist (H n x) (base x) + dist (base x) b := dist_triangle _ _ _
      _ < κ + c := by rw [dist_comm (H n x) (base x)]; linarith [hf n x, hs n]
  · intro n b hb
    obtain ⟨_, ⟨x, hx, rfl⟩, hbx⟩ := mem_thickening_iff.mp (hBA hb)
    refine mem_thickening_iff.mpr ⟨H n x, mem_image_of_mem (H n) hx, ?_⟩
    calc
      dist b (H n x) ≤ dist b (base x) + dist (base x) (H n x) := dist_triangle _ _ _
      _ < κ + c := by linarith [hf n x, hs n]

/-- At fixed coarse precision, shrinking corrections converge uniformly to the
given coarse ambient map in both directions. -/
theorem CoherentStages.uniformly_from_base
    {X : Type*} [MetricSpace X] {base : X ≃ₜ X} {A B : Set X} {κ c : ℝ}
    {s : ℕ → ℝ} {W : ℕ → ℕ → (X ≃ₜ X) → Set X → Prop}
    {j : ℕ → ℕ} {q H : ℕ → (X ≃ₜ X)} (data : CoherentStages base A B κ c s W j q H)
    (hs : Tendsto s atTop (𝓝 0)) :
    TendstoUniformly (fun n => (H n : X → X)) base atTop ∧
      TendstoUniformly (fun n => ((H n).symm : X → X)) base.symm atTop := by
  constructor
  · apply Metric.tendstoUniformly_iff.mpr
    intro ε hε
    exact (hs.eventually_lt_const hε).mono fun n hn x => (data.forward_from_base n x).trans_lt hn
  · apply Metric.tendstoUniformly_iff.mpr
    intro ε hε
    exact (hs.eventually_lt_const hε).mono fun n hn x => (data.inverse_from_base n x).trans_lt hn

/-- The correction allowed at stage `n`. -/
noncomputable def budget (c : ℝ) (n : ℕ) : ℝ := c * (1 / 2 : ℝ) ^ n

theorem budget_pos {c : ℝ} (hc : 0 < c) (n : ℕ) : 0 < budget c n := by
  unfold budget
  positivity

theorem budget_le {c : ℝ} (hc : 0 ≤ c) (n : ℕ) : budget c n ≤ c := by
  have hpow : (1 / 2 : ℝ) ^ n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  simpa only [budget, mul_one] using mul_le_mul_of_nonneg_left hpow hc

theorem budget_summable (c : ℝ) : Summable (budget c) :=
  Summable.mul_left c summable_geometric_two

theorem budget_tendsto (c : ℝ) : Tendsto (budget c) atTop (𝓝 0) :=
  (budget_summable c).tendsto_atTop_zero

theorem step_budget_summable (c : ℝ) :
    Summable (fun n => budget c n + budget c (n + 1)) :=
  (budget_summable c).add ((budget_summable c).comp_injective Nat.succ_injective)

/-- Invoke the geometric producer with a dyadic budget. The same witnesses
certify the marked geometry, the coarse approximation, and the summable bounds. -/
theorem exists_coherent_stages_with_dyadic_budget
    {X : Type*} [MetricSpace X] (base : X ≃ₜ X) (A B : Set X) (κ c : ℝ)
    (W : ℝ → ℕ → (X ≃ₜ X) → Set X → Prop)
    (hAB : base '' A ⊆ thickening κ B) (hBA : B ⊆ thickening κ (base '' A))
    (hc : 0 < c)
    (produce : ∀ σ : ℝ, 0 < σ → ∀ᶠ j : ℕ in atTop, ∃ q : X ≃ₜ X,
      (∀ x, dist (base x) ((base.trans q) x) ≤ σ) ∧
      (∀ x, dist (base.symm x) ((base.trans q).symm x) ≤ σ) ∧
      W σ j q (q '' (base '' A))) :
    ∃ (j : ℕ → ℕ) (q H : ℕ → (X ≃ₜ X)),
      CoherentStages base A B κ c (budget c) (fun n => W (budget c n)) j q H ∧
      Summable (fun n => budget c n + budget c (n + 1)) ∧
      TendstoUniformly (fun n => (H n : X → X)) base atTop ∧
      TendstoUniformly (fun n => ((H n).symm : X → X)) base.symm atTop := by
  obtain ⟨j, q, H, data⟩ := exists_coherent_stages_of_eventual_moves base A B κ c
    (budget c) (fun n => W (budget c n)) hAB hBA (budget_le hc.le)
    (fun n => produce (budget c n) (budget_pos hc n))
  exact ⟨j, q, H, data, step_budget_summable c, data.uniformly_from_base (budget_tendsto c)⟩

end RauzyN4.BingCoherentMarkedStages
