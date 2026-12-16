import RauzyN4.BingActualPairedStage
import RauzyN4.BingOriginalLimitPair

noncomputable section
open Set Metric Topology Filter
namespace RauzyN4.BingPairedStageLimit
open BingOriginalSphereRetraction BingActualPairedStage R148ActualEuclideanBoundarySphere
open R148ActualSphereCompactification TetranacciFixedWord

set_option autoImplicit false
set_option Elab.async false

/-- Every original parameter can attain arbitrarily small error on the same chain. -/
def CofinalParameters {C W : Set E} (seq : ℕ → Stage C W) : Prop :=
  ∀ p : S2, ∀ η > (0:ℝ), ∃ n : ℕ, dist ((seq n).chart p.val) (e p) < η

/-- Existence of a single choice achieving cofinal error at all the original
parameters, with genuine paid transitions. This is the open selection statement. -/
def CofinalPaidChoice (C W Ω : Set E) : Prop :=
  ∃ (seq : ℕ → Stage C W) (α β : ℕ → ℝ),
    (∀ n, 0 < α n) ∧ (∀ n, 0 < β n) ∧ Summable α ∧ Summable β ∧
    (∀ n, Advance Ω (seq n) (seq (n+1)) (α n) (β n)) ∧ CofinalParameters seq

/-- Every paid sequence has an ambient homeomorphic limit. On that very sequence
cofinality at each individual parameter is equivalent to the exact original labelling. -/
theorem limit_and_exact_criterion {C W Ω : Set E} (seq : ℕ → Stage C W) (α β : ℕ → ℝ)
    (hα : ∀ n, 0 < α n) (hβ : ∀ n, 0 < β n) (sα : Summable α) (sβ : Summable β)
    (step : ∀ n, Advance Ω (seq n) (seq (n+1)) (α n) (β n)) :
    ∃ H : E ≃ₜ E, TendstoUniformly (fun n => (seq n).chart) H atTop ∧
      TendstoUniformly (fun n => (seq n).chart.symm) H.symm atTop ∧
      (CofinalParameters seq ↔ ∀ p : S2, H p.val = e p) := by
  obtain ⟨H,hF,hI,_⟩ := BingAmbientLimit.exists_homeomorph_of_summable_control
    (fun n => (seq n).chart) (fun n => α n + β n) (sα.add sβ)
    (fun n x => (dist_comm _ _).trans_le (((step n).2.1 x).le.trans (le_add_of_nonneg_right (hβ n).le)))
    (fun n x => (dist_comm _ _).trans_le (((step n).2.2.1 x).le.trans (le_add_of_nonneg_left (hα n).le)))
  refine ⟨H,hF,hI,?_,?_⟩
  · intro hco p
    by_contra hne
    have hp : 0 < dist (H p.val) (e p) := dist_pos.mpr hne
    obtain ⟨n,hn⟩ := hco p _ (half_pos hp)
    have anti : Antitone (fun m : ℕ => dist ((seq m).chart p.val) (e p)) := by
      apply antitone_nat_of_succ_le
      intro m
      obtain ⟨b,hb,h⟩ := (step m).2.2.2.1
      linarith [h p]
    have hlim := (hF.tendsto_at p.val).dist (tendsto_const_nhds (x := e p))
    have hu : dist (H p.val) (e p) ≤ dist (H p.val) (e p)/2 :=
      le_of_tendsto hlim (eventually_atTop.mpr ⟨n,fun m hm => (anti hm).trans hn.le⟩)
    linarith
  · intro h p η hη
    have hp := hF.tendsto_at p.val
    rw [h p] at hp
    exact (Metric.tendsto_nhds.mp hp η hη).exists

/-- Conditional assembly on the original tile. The same map realizes its four
sets in the projected-prefix coordinates. -/
theorem original_four_images_of_cofinal_choice {C W Ω : Set E} (hchoice : CofinalPaidChoice C W Ω) :
    ∃ H : E ≃ₜ E, (∀ p : S2, H p.val = e p) ∧
      let Φ := planeEuclideanHomeomorph.trans H.symm
      Φ '' closure (range projectedPrefix) = closedBall (0:E) 1 ∧
      Φ '' frontier (closure (range projectedPrefix)) = sphere (0:E) 1 ∧
      Φ '' interior (closure (range projectedPrefix)) = ball (0:E) 1 ∧
      Φ '' (closure (range projectedPrefix))ᶜ = (closedBall (0:E) 1)ᶜ := by
  obtain ⟨seq,α,β,hα,hβ,sα,sβ,step,cof⟩ := hchoice
  obtain ⟨H,_,_,he⟩ := limit_and_exact_criterion seq α β hα hβ sα sβ step
  have hlab := he.mp cof
  have himage : H '' sphere (0:E) 1 = range e := by
    ext y
    constructor
    · rintro ⟨x,hx,rfl⟩
      exact ⟨⟨x,hx⟩,(hlab ⟨x,hx⟩).symm⟩
    · rintro ⟨p,rfl⟩
      exact ⟨p.val,p.property,hlab p⟩
  have hrev : H.symm '' range e = sphere (0:E) 1 := by
    rw [← himage,H.image_symm,H.preimage_image]
  let Φ := planeEuclideanHomeomorph.trans H.symm
  have fr : Φ '' frontier (planeTranslate 0) = sphere (0:E) 1 := by
    change (H.symm ∘ planeEuclideanHomeomorph) '' frontier (planeTranslate 0) = _
    rw [Set.image_comp]
    rw [boundaryEmbedding_range] at hrev
    exact hrev
  refine ⟨H,hlab,?_⟩
  rw [closure_projectedPrefixes_eq_planeTile]
  exact ⟨OriginalBallSide.same_map_original_body Φ fr,fr,OriginalBallSide.same_map_original_interior Φ fr,
    OriginalBallSide.same_map_original_exterior Φ fr⟩

end RauzyN4.BingPairedStageLimit
