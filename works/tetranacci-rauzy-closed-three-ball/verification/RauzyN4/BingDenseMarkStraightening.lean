import RauzyN4.BingDenseMarkLimit
import RauzyN4.BingSphereImageRigidity
import RauzyN4.BingAmbientLimit

/-! A straightening criterion for an embedded two-sphere in Euclidean
three-space, using summable ambient increments and recurrent hits on dense marks. -/

noncomputable section
open Set Filter Metric Topology
open scoped ContinuousMap

namespace RauzyN4.BingDenseMarkStraightening

set_option autoImplicit false
set_option Elab.async false

private abbrev E := EuclideanSpace ℝ (Fin 3)
private abbrev S2 := ↥(sphere (0 : E) 1)

/-- Dense recurrent hits put the embedded sphere inside the limiting ambient
sphere. Invariance of domain gives equality and the inverse gives the straightening. -/
theorem exists_straightening_of_frequent_dense_mark_hits
    (e : C(S2,E)) (he : IsEmbedding e) (H : ℕ → E ≃ₜ E) (d : ℕ → ℝ) (hd : Summable d)
    (forward : ∀ n x, dist (H n x) (H (n+1) x) ≤ d n)
    (inverse : ∀ n x, dist ((H n).symm x) ((H (n+1)).symm x) ≤ d n)
    (G : Set E) (hBG : range e ⊆ closure G)
    (hhits : ∀ p ∈ G, ∀ ε : ℝ, 0 < ε → ∃ᶠ n : ℕ in atTop,
      ∃ x ∈ sphere (0 : E) 1, dist (H n x) p < ε) :
    ∃ Φ : E ≃ₜ E, Φ '' range e = sphere (0 : E) 1 := by
  obtain ⟨h, hlim, _, _⟩ :=
    BingAmbientLimit.exists_homeomorph_of_summable_control H d hd forward inverse
  have hsub : range e ⊆ h '' sphere (0 : E) 1 :=
    BingDenseMarkLimit.subset_image_of_dense_marks h (fun n => (H n : E → E))
      (isCompact_sphere (0 : E) 1) hlim hBG hhits
  have heq := sphere_image_eq_of_isEmbedding_of_subset he h hsub
  refine ⟨h.symm, ?_⟩
  rw [heq, h.image_symm, h.injective.preimage_image]

/-- For every specified dense subset of the embedded sphere, the existence
of controlled stages recurrently hitting all its marks characterizes ambient
straightenability. Each mark and neighborhood may use its own unbounded set
of stage indices. -/
theorem exists_straightening_iff_frequent_dense_mark_hits
    (e : C(S2,E)) (he : IsEmbedding e) (G : Set E)
    (hGB : G ⊆ range e) (hBG : range e ⊆ closure G) :
    (∃ Φ : E ≃ₜ E, Φ '' range e = sphere (0 : E) 1) ↔
      ∃ (H : ℕ → E ≃ₜ E) (d : ℕ → ℝ), Summable d ∧
        (∀ n x, dist (H n x) (H (n+1) x) ≤ d n) ∧
        (∀ n x, dist ((H n).symm x) ((H (n+1)).symm x) ≤ d n) ∧
        ∀ p ∈ G, ∀ ε : ℝ, 0 < ε → ∃ᶠ n : ℕ in atTop,
          ∃ x ∈ sphere (0 : E) 1, dist (H n x) p < ε := by
  constructor
  · rintro ⟨Φ, hΦ⟩
    refine ⟨fun _ => Φ.symm, fun _ => 0, summable_zero, ?_, ?_, ?_⟩
    · intro n x
      simp
    · intro n x
      simp
    · intro p hp ε hε
      have hpoint : Φ p ∈ sphere (0 : E) 1 := hΦ.le (mem_image_of_mem Φ (hGB hp))
      apply Filter.Eventually.frequently
      apply Filter.Eventually.of_forall
      intro n
      exact ⟨Φ p, hpoint, by simpa only [Φ.symm_apply_apply, dist_self] using hε⟩
  · rintro ⟨H, d, hd, hf, hi, hhits⟩
    exact exists_straightening_of_frequent_dense_mark_hits e he H d hd hf hi G hBG hhits

end RauzyN4.BingDenseMarkStraightening
