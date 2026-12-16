import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Topology.UniformSpace.UniformApproximation

/-! Inverse stabilization off a closed set, for uniformly convergent
homeomorphisms whose inverse increments are supported on shrinking tubes. -/

open Set Filter Topology Metric

namespace RauzyN4.BingBoundarySupportedInverse

set_option autoImplicit false
set_option Elab.async false

abbrev E := EuclideanSpace ℝ (Fin 3)

/-- Every compact set disjoint from the boundary eventually misses all the
support tubes. The inverse maps agree on it from that stage onwards. -/
theorem eventually_inverse_eqOn_compact
    {B K : Set E} (hB : IsClosed B) (hK : IsCompact K) (hKB : Disjoint K B)
    (H : ℕ → E ≃ₜ E) {ρ : ℕ → ℝ} (hρ : Tendsto ρ atTop (𝓝 0))
    (inverse_step : ∀ n y, y ∉ thickening (ρ n) B →
      (H (n + 1)).symm y = (H n).symm y) :
    ∃ N, ∀ n, N ≤ n → EqOn (H n).symm (H N).symm K := by
  obtain ⟨δ, hδ, hsep⟩ := hKB.exists_thickenings hK hB
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (hρ.eventually_lt_const hδ)
  have hfree (n : ℕ) (hn : N ≤ n) (y : E) (hy : y ∈ K) :
      y ∉ thickening (ρ n) B := by
    intro hmem
    exact Set.disjoint_left.mp hsep (self_subset_thickening hδ K hy)
      (thickening_mono (hN n hn).le B hmem)
  refine ⟨N, ?_⟩
  intro n hn
  induction n, hn using Nat.le_induction with
  | base => intro y hy; rfl
  | succ n hn ih =>
      intro y hy
      exact (inverse_step n y (hfree n hn y hy)).trans (ih hy)

/-- Near any boundary-exterior point, one stage inverse agrees with all later
inverses and gives the entire fiber of the forward limit. -/
theorem exists_local_limit_inverse
    {B : Set E} (hB : IsClosed B) (H : ℕ → E ≃ₜ E)
    {ρ : ℕ → ℝ} (hρ : Tendsto ρ atTop (𝓝 0))
    (inverse_step : ∀ n y, y ∉ thickening (ρ n) B →
      (H (n + 1)).symm y = (H n).symm y)
    {f : E → E} (hu : TendstoUniformly (fun n => (H n : E → E)) f atTop)
    {y : E} (hy : y ∈ Bᶜ) :
    ∃ (U : Set E) (N : ℕ), IsOpen U ∧ y ∈ U ∧ U ⊆ Bᶜ ∧
      (∀ n, N ≤ n → EqOn (H n).symm (H N).symm U) ∧
      ∀ z ∈ U, ∀ x : E, f x = z ↔ x = (H N).symm z := by
  obtain ⟨r, hr, hrsub⟩ := Metric.mem_nhds_iff.mp (hB.isOpen_compl.mem_nhds hy)
  let K := closedBall y (r / 2)
  let U := ball y (r / 2)
  have hKB : K ⊆ Bᶜ := (closedBall_subset_ball (half_lt_self hr)).trans hrsub
  have hdisj : Disjoint K B := Set.disjoint_left.mpr hKB
  obtain ⟨N, hN⟩ := eventually_inverse_eqOn_compact hB
    (isCompact_closedBall y (r / 2)) hdisj H hρ inverse_step
  have hUK : U ⊆ K := ball_subset_closedBall
  have hU : IsOpen U := isOpen_ball
  have hstable (n : ℕ) (hn : N ≤ n) : EqOn (H n).symm (H N).symm U :=
    (hN n hn).mono hUK
  refine ⟨U, N, hU, mem_ball_self (half_pos hr), hUK.trans hKB, hstable, ?_⟩
  intro z hz x
  constructor
  · intro hfx
    have ht : Tendsto (fun n : ℕ => H n x) atTop (𝓝 z) := by
      rw [← hfx]
      exact hu.tendsto_at x
    have hinside : ∀ᶠ n : ℕ in atTop, H n x ∈ U :=
      ht.eventually_mem (hU.mem_nhds hz)
    have heq : (fun _ : ℕ => H N x) =ᶠ[atTop] (fun n => H n x) :=
      ((eventually_ge_atTop N).and hinside).mono fun n hn => by
        have hinv : (H n).symm (H n x) = (H N).symm (H n x) := hstable n hn.1 hn.2
        have hx : x = (H N).symm (H n x) := ((H n).symm_apply_apply x).symm.trans hinv
        calc
          H N x = H N ((H N).symm (H n x)) := congrArg (H N) hx
          _ = H n x := (H N).apply_symm_apply _
    have hzN : z = H N x := tendsto_nhds_unique ht (tendsto_const_nhds.congr' heq)
    rw [hzN, Homeomorph.symm_apply_apply]
  · rintro rfl
    have heq : (fun _ : ℕ => z) =ᶠ[atTop] (fun n => H n ((H N).symm z)) :=
      (eventually_ge_atTop N).mono fun n hn => by
        calc
          z = H n ((H n).symm z) := ((H n).apply_symm_apply z).symm
          _ = H n ((H N).symm z) := congrArg (H n) (hstable n hn hz)
    exact tendsto_nhds_unique (hu.tendsto_at ((H N).symm z))
      (tendsto_const_nhds.congr' heq)

/-- All fibers over the complement of the boundary are singletons. -/
theorem existsUnique_fiber_off_boundary
    {B : Set E} (hB : IsClosed B) (H : ℕ → E ≃ₜ E)
    {ρ : ℕ → ℝ} (hρ : Tendsto ρ atTop (𝓝 0))
    (inverse_step : ∀ n y, y ∉ thickening (ρ n) B →
      (H (n + 1)).symm y = (H n).symm y)
    {f : E → E} (hu : TendstoUniformly (fun n => (H n : E → E)) f atTop)
    {y : E} (hy : y ∈ Bᶜ) :
    ∃! x : E, f x = y := by
  obtain ⟨U, N, _, hyU, _, _, hfiber⟩ := exists_local_limit_inverse hB H hρ inverse_step hu hy
  exact ⟨(H N).symm y, (hfiber y hyU _).mpr rfl, fun x hx => (hfiber y hyU x).mp hx⟩

/-- The forward limit restricts to a homeomorphism over the complement of the
boundary, with inverse locally given by one of the stage inverses. -/
theorem exists_homeomorph_off_boundary
    {B : Set E} (hB : IsClosed B) (H : ℕ → E ≃ₜ E)
    {ρ : ℕ → ℝ} (hρ : Tendsto ρ atTop (𝓝 0))
    (inverse_step : ∀ n y, y ∉ thickening (ρ n) B →
      (H (n + 1)).symm y = (H n).symm y)
    {f : E → E} (hu : TendstoUniformly (fun n => (H n : E → E)) f atTop) :
    ∃ h : ↥(f ⁻¹' Bᶜ) ≃ₜ ↥(Bᶜ), ∀ x, (h x : E) = f (x : E) := by
  classical
  have fiber (y : ↥(Bᶜ)) : ∃! x : E, f x = (y : E) :=
    existsUnique_fiber_off_boundary hB H hρ inverse_step hu y.property
  let g (y : ↥(Bᶜ)) : E := (fiber y).exists.choose
  have hfg (y : ↥(Bᶜ)) : f (g y) = (y : E) := (fiber y).exists.choose_spec
  have hg : Continuous g := by
    apply continuous_iff_continuousAt.mpr
    intro y
    obtain ⟨U, N, hU, hyU, _, _, hfiber⟩ :=
      exists_local_limit_inverse hB H hρ inverse_step hu y.property
    have hc : Continuous (Subtype.val : ↥(Bᶜ) → E) := continuous_subtype_val
    have hchart : Continuous (fun z : ↥(Bᶜ) => (H N).symm (z : E)) :=
      (H N).symm.continuous.comp hc
    have hnear : ∀ᶠ z : ↥(Bᶜ) in 𝓝 y, (z : E) ∈ U :=
      hc.continuousAt.preimage_mem_nhds (hU.mem_nhds hyU)
    exact hchart.continuousAt.congr (hnear.mono fun z hz =>
      ((hfiber (z : E) hz (g z)).mp (hfg z)).symm)
  have hf : Continuous f :=
    hu.continuous (Eventually.of_forall (fun n => (H n).continuous)).frequently
  have hfsub : Continuous (fun x : ↥(f ⁻¹' Bᶜ) => f (x : E)) :=
    hf.comp continuous_subtype_val
  have hgsub (y : ↥(Bᶜ)) : g y ∈ f ⁻¹' Bᶜ := by
    change f (g y) ∈ Bᶜ
    rw [hfg]
    exact y.property
  let fsub (x : ↥(f ⁻¹' Bᶜ)) : ↥(Bᶜ) := ⟨f (x : E), x.property⟩
  let h : ↥(f ⁻¹' Bᶜ) ≃ₜ ↥(Bᶜ) := {
    toFun := fsub
    invFun := fun y => ⟨g y, hgsub y⟩
    left_inv := by
      intro x
      apply Subtype.ext
      change g (fsub x) = (x : E)
      obtain ⟨z, _, huniq⟩ := fiber (fsub x)
      exact (huniq _ (hfg (fsub x))).trans (huniq (x : E) rfl).symm
    right_inv := fun y => Subtype.ext (hfg y)
    continuous_toFun := hfsub.subtype_mk fun x => x.property
    continuous_invFun := hg.subtype_mk hgsub }
  exact ⟨h, fun _ => rfl⟩

end RauzyN4.BingBoundarySupportedInverse
