import RauzyN4.R148PhysicalNormalizedLimits
import RauzyN4.BingMeshContactLimit
import RauzyN4.BingLocalizedClosedBall

/-! Convert correspondence of actual stage cells to full-space uniform
control and exact closed images under their common limit. -/

noncomputable section
open Set Filter Metric Topology

namespace RauzyN4.R148PhysicalStageLimits

open BingPhysicalColouredTileTransport R148NormalizedMacroRecursion R148PhysicalNormalizedLimits
open BingMeshContactLimit LocalizedTerminal

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

/-- For every frozen depth and ambient point, a single integer address
controls all later stages at that point. The later relative depths may
depend on the stage, address and point. -/
theorem uniform_cauchy_and_move_of_physical_stages (f : ℕ → E3 ≃ₜ E3)
    (initial : ∀ x, f 0 x = x) (depth : ℕ → ℕ) (cofinal : Tendsto depth atTop atTop)
    (stage : ∀ a x, ∃ s : MacroAddress, ∀ n ≥ a, ∃ d : ℕ,
      f n x ∈ physicalNormalized s d (depth a)) :
    UniformCauchySeqOn (fun n x => f n x) atTop univ ∧ ∀ n, BoundedMove (f n) := by
  obtain ⟨C,_,bound⟩ := physical_normalized_anchor_bound
  let rad (a : ℕ) := coordinateBound * C * (1/9 : ℝ)^(depth a/16)
  have flo : Tendsto (fun a : ℕ => depth a/16) atTop atTop := by
    apply Filter.tendsto_atTop.mpr
    intro k
    filter_upwards [cofinal.eventually (eventually_ge_atTop (16*k))] with a ha
    omega
  have power : Tendsto (fun a : ℕ => (1/9 : ℝ)^(depth a/16)) atTop (𝓝 0) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/9)
      (by norm_num : (1/9:ℝ) < 1)).comp flo
  have small : Tendsto rad atTop (𝓝 0) := by
    simpa only [mul_zero] using power.const_mul (coordinateBound*C)
  have anchors (a : ℕ) (x : E3) : ∃ k : E3, ∀ n ≥ a, dist (f n x) k ≤ rad a := by
    obtain ⟨s,hs⟩ := stage a x
    refine ⟨physicalAnchor s (depth a),?_⟩
    intro n hn
    obtain ⟨d,hd⟩ := hs n hn
    exact bound s (depth a) d _ hd
  refine ⟨uniform_cauchy_of_anchors (fun n x => f n x) rad small anchors,?_⟩
  have moved := displacement_of_zero_anchors (fun n x => f n x) initial (rad 0)
    (fun x => (anchors 0 x).imp (fun _ h n => h n (Nat.zero_le n)))
  exact fun n => ⟨rad 0+rad 0,moved n⟩

theorem physical_stages_converge (f : ℕ → E3 ≃ₜ E3)
    (initial : ∀ x, f 0 x = x) (depth : ℕ → ℕ) (cofinal : Tendsto depth atTop atTop)
    (stage : ∀ a x, ∃ s : MacroAddress, ∀ n ≥ a, ∃ d : ℕ,
      f n x ∈ physicalNormalized s d (depth a)) :
    TendstoUniformly (fun n x => f n x) (ambientLimit f) atTop ∧ ∀ n, BoundedMove (f n) := by
  obtain ⟨hc,hm⟩ := uniform_cauchy_and_move_of_physical_stages f initial depth cofinal stage
  exact ⟨uniform_ambientLimit f hc,hm⟩

/-- All subsequent exact finite images of a single old closed cell may be
taken only on a cofinal tail of stages. This identifies the *entire* old
cell image with the literal translated, scaled coloured tile. -/
theorem physical_closed_cell_image {X : Type*} [TopologicalSpace X]
    (C : Set X) (hC : IsCompact C) (s : MacroAddress) (j : ℕ)
    (f : ℕ → X → E3) (F : X → E3) (hF : Continuous F)
    (unif : TendstoUniformly f F atTop) (relativeDepth : ℕ → ℕ)
    (deep : Tendsto relativeDepth atTop atTop)
    (images : ∀ᶠ n : ℕ in atTop, f n '' C = physicalNormalized s (relativeDepth n) j) :
    F '' C = physicalTarget s j := by
  apply compact_image_eq_limit C (physicalTarget s j) hC (physicalTarget_compact s j).isClosed
    f F hF unif
  intro ε hε
  obtain ⟨N,hn⟩ := physical_uniform_all_levels ε hε
  filter_upwards [deep.eventually (eventually_ge_atTop N),images] with n hd heq
  obtain ⟨forward,backward⟩ := hn (relativeDepth n) hd s j
  constructor
  · intro x hx
    exact forward (f n x) (heq.subset ⟨x,hx,rfl⟩)
  · intro y hy
    obtain ⟨z,hz,near⟩ := backward y hy
    obtain ⟨x,hx,eq⟩ := heq.symm.subset hz
    exact ⟨x,hx,eq.symm ▸ near⟩

end RauzyN4.R148PhysicalStageLimits
