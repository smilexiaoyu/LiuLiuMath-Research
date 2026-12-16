import RauzyN4.BingMarkedReferenceSphere
import RauzyN4.BingOriginalDenseMarks
import RauzyN4.BingSphereReparameterization
import RauzyN4.BingRadialSphereExtension

/-! Ambient sphere approximants that interpolate growing prefixes of the
original boundary parameterization in both directions. -/

open Set Metric Filter Topology

namespace RauzyN4.BingParametrizedDenseApproximants

open BingOriginalDenseMarks BingActualFixedWordThreeColor

private abbrev E := EuclideanSpace ℝ (Fin 3)
private abbrev A : Set E := sphere (0 : E) 1

/-- Reassign finitely many distinct source labels on a given ambient sphere.
The full sphere image, including every local surface germ, is preserved. -/
theorem exists_reparametrized_ambient_sphere (h₀ : E ≃ₜ E) {k : ℕ}
    (x : Fin k → ↥A) (p : Fin k → E) (hx : Function.Injective x) (hp : Function.Injective p)
    (hmem : ∀ i, p i ∈ h₀ '' A) :
    ∃ H : E ≃ₜ E, H '' A = h₀ '' A ∧ (∀ i, H (x i : E) = p i) ∧
      ∀ i, H.symm (p i) = (x i : E) := by
  let y (i : Fin k) : ↥A := ⟨h₀.symm (p i), by
    obtain ⟨z, hz, he⟩ := hmem i
    rw [← he, h₀.symm_apply_apply]
    exact hz⟩
  have hy : Function.Injective y := by
    intro i j hij
    exact hp (h₀.symm.injective (congrArg (fun z : ↥A => (z : E)) hij))
  obtain ⟨φ, hφ⟩ := BingSphereReparameterization.exists_sphere_finite_reparameterization
    x y hx hy
  obtain ⟨Φ, hΦ, hA⟩ := BingRadialSphereExtension.exists_radial_extension φ
  let H := Φ.trans h₀
  have hlabel (i : Fin k) : H (x i : E) = p i := by
    change h₀ (Φ (x i : E)) = p i
    rw [hΦ (x i), hφ i]
    exact h₀.apply_symm_apply (p i)
  refine ⟨H, ?_, hlabel, ?_⟩
  · calc
      H '' A = h₀ '' (Φ '' A) := (Set.image_image h₀ Φ A).symm
      _ = h₀ '' A := congrArg (Set.image h₀) hA
  · intro i
    rw [← hlabel i, H.symm_apply_apply]

/-- At stage `n`, the map sends the original parameters `0` through `n` to their
boundary marks. Its sphere image has a planar germ at each of those marks. -/
structure ParametrizedStage (n : ℕ) (η : ℝ) (H : E ≃ₜ E) : Prop where
  sphere_subset : H '' A ⊆ thickening η fixedWordBoundary
  boundary_subset : fixedWordBoundary ⊆ thickening η (H '' A)
  hausdorff_lt : hausdorffDist (H '' A) fixedWordBoundary < η
  forward_mark : ∀ i ≤ n, H (sphereParameter i : E) = (mark i : E)
  inverse_mark : ∀ i ≤ n, H.symm (mark i : E) = (sphereParameter i : E)
  flat_germ : ∀ i ≤ n, ∃ V : Submodule ℝ E, Module.finrank ℝ V = 2 ∧
    ∃ U ∈ 𝓝 (mark i : E), ∀ z ∈ U, z ∈ H '' A ↔ z - (mark i : E) ∈ V

private theorem hausdorff_le_of_tubes {S T : Set E} {r : ℝ} (hr : 0 ≤ r)
    (hST : S ⊆ thickening r T) (hTS : T ⊆ thickening r S) : hausdorffDist S T ≤ r := by
  apply hausdorffDist_le_of_mem_dist hr
  · intro x hx
    obtain ⟨y, hy, hd⟩ := mem_thickening_iff.mp (hST hx)
    exact ⟨y, hy, hd.le⟩
  · intro x hx
    obtain ⟨y, hy, hd⟩ := mem_thickening_iff.mp (hTS hx)
    exact ⟨y, hy, hd.le⟩

theorem exists_fixed_word_parametrized_stage (a : E) (ha : a ∈ fixedWordBoundaryᶜ)
    (n : ℕ) (η : ℝ) (hη : 0 < η) : ∃ H : E ≃ₜ E, ParametrizedStage n η H := by
  obtain ⟨h₀, hST, hTS, hflat⟩ :=
    BingMarkedReferenceSphere.exists_fixed_word_marked_reference_sphere a ha
      (markPrefix (n + 1)) (markPrefix_injective (n + 1)) (half_pos hη)
  let x (i : Fin (n + 1)) : ↥A := sphereParameter i.val
  let p (i : Fin (n + 1)) : E := (mark i.val : E)
  have hx : Function.Injective x := sphereParameter_injective.comp Fin.val_injective
  have hp : Function.Injective p := coe_mark_injective.comp Fin.val_injective
  have hmem (i : Fin (n + 1)) : p i ∈ h₀ '' A := by
    obtain ⟨V, _, U, hU, hplane⟩ := hflat i
    exact (hplane _ (mem_of_mem_nhds hU)).mpr (by simp)
  obtain ⟨H, hsame, hforward, hinverse⟩ :=
    exists_reparametrized_ambient_sphere h₀ x p hx hp hmem
  have hhalf := half_lt_self hη
  refine ⟨H, ?_⟩
  constructor
  · rw [hsame]
    exact hST.trans (thickening_mono hhalf.le _)
  · rw [hsame]
    exact hTS.trans (thickening_mono hhalf.le _)
  · rw [hsame]
    exact (hausdorff_le_of_tubes (half_pos hη).le hST hTS).trans_lt hhalf
  · intro i hi
    exact hforward ⟨i, Nat.lt_succ_of_le hi⟩
  · intro i hi
    exact hinverse ⟨i, Nat.lt_succ_of_le hi⟩
  · rw [hsame]
    intro i hi
    exact hflat ⟨i, Nat.lt_succ_of_le hi⟩

/-- At every prescribed positive precision there is a stage with all of the
specified initial labels. Their images converge in Hausdorff distance. -/
theorem exists_fixed_word_parametrized_dense_approximants
    (a : E) (ha : a ∈ fixedWordBoundaryᶜ) (η : ℕ → ℝ) (hηpos : ∀ n, 0 < η n)
    (hη0 : Tendsto η atTop (𝓝 0)) :
    ∃ H : ℕ → (E ≃ₜ E), (∀ n, ParametrizedStage n (η n) (H n)) ∧
      Tendsto (fun n => hausdorffDist ((H n) '' A) fixedWordBoundary) atTop (𝓝 0) := by
  choose H hH using fun n => exists_fixed_word_parametrized_stage a ha n (η n) (hηpos n)
  exact ⟨H, hH, squeeze_zero (fun _ => hausdorffDist_nonneg)
    (fun n => (hH n).hausdorff_lt.le) hη0⟩

theorem eventually_exact_mark {H : ℕ → (E ≃ₜ E)} {η : ℕ → ℝ}
    (hH : ∀ n, ParametrizedStage n (η n) (H n)) (i : ℕ) :
    ∀ᶠ n : ℕ in atTop, H n (sphereParameter i : E) = (mark i : E) ∧
      (H n).symm (mark i : E) = (sphereParameter i : E) :=
  (eventually_ge_atTop i).mono fun n hn => ⟨(hH n).forward_mark i hn, (hH n).inverse_mark i hn⟩

end RauzyN4.BingParametrizedDenseApproximants
