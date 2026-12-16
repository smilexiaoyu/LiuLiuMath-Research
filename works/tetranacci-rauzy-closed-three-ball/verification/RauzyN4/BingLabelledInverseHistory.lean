import RauzyN4.BingEssentialStageLabels
import RauzyN4.BingThinBoundarySeed

/-! A single sequence of labelled ambient spheres responds to all of its own
earlier inverse coordinate systems. The quantifier on the earlier index is strict. -/
noncomputable section
open Set Metric Topology Filter DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear
namespace RauzyN4.BingLabelledInverseHistory
open BingSphereLabelBarrier (E S2)
open BingActualFixedWordThreeColor BingActualGlobalSphereLabels BingEssentialStageLabels
open R148ActualEuclideanBoundarySphere BingOriginalDenseMarks
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 3200000
local notation "B" => fixedWordBoundary

/-- Thin a labelled family after choosing its ambient parametrizations.
The index map pays for all earlier inverse charts of that same family. -/
theorem extract_inverse_history (T : ℕ → Set E) (H : ℕ → E ≃ₜ E) (L : ∀ n, C(T n,S2))
    (d b : ℕ → ℝ) (hdz : Tendsto d atTop (𝓝 0)) (hb : ∀ n, 0 < b n)
    (bound : ∀ n (x : T n), dist (x : E) (boundaryEmbedding (L n x)) < d n) :
    ∃ k : ℕ → ℕ, StrictMono k ∧ (∀ n, d (k n) < b n) ∧
      ∀ n (x : T (k n)) i, i < n →
        dist ((H (k i)).symm x) ((H (k i)).symm (boundaryEmbedding (L (k n) x))) < b n := by
  have eventual (i j : ℕ) : ∃ N : ℕ, ∀ m ≥ N, ∀ x : T m,
      dist ((H i).symm x) ((H i).symm (boundaryEmbedding (L m x))) < b j := by
    obtain ⟨δ,hδ,hmod⟩ := Metric.mem_uniformity_dist.mp
      (fixedWordBoundary_isCompact.uniformContinuousAt_of_continuousAt (H i).symm
        (fun _ _ => (H i).symm.continuous.continuousAt) (Metric.dist_mem_uniformity (hb j)))
    obtain ⟨N,hN⟩ := eventually_atTop.mp (hdz.eventually_lt_const hδ)
    refine ⟨N,?_⟩
    intro m hm x
    have hy : boundaryEmbedding (L m x) ∈ B := fixedWordBoundary_eq_embedding_range.symm ▸ mem_range_self _
    rw [dist_comm]
    exact hmod ((dist_comm _ _).trans_lt ((bound m x).trans (hN m hm))) hy
  choose I hI using eventual
  choose N hN using fun j => eventually_atTop.mp (hdz.eventually_lt_const (hb j))
  let next (j k : ℕ) := max (k+1) (max (N j) ((Finset.range (k+1)).sup (fun i => I i j)))
  let k : ℕ → ℕ := Nat.rec (N 0) (fun j m => next (j+1) m)
  have ks (n : ℕ) : k (n+1) = next (n+1) (k n) := rfl
  have hk : StrictMono k := strictMono_nat_of_lt_succ fun n =>
    (Nat.lt_succ_self _).trans_le (le_max_left _ _)
  have nk (n : ℕ) : N n ≤ k n := by
    cases n with
    | zero => exact le_rfl
    | succ j => exact (le_max_left _ _).trans (le_max_right _ _)
  refine ⟨k,hk,fun n => hN n _ (nk n),?_⟩
  intro n x i hi
  cases n with
  | zero => omega
  | succ j =>
    have him : k i ∈ Finset.range (k j+1) := Finset.mem_range.mpr
      (Nat.lt_succ_of_le (hk.monotone (Nat.le_of_lt_succ hi)))
    apply hI (k i) (j+1) (k (j+1)) _ x
    exact (Finset.le_sup (f := fun u => I u (j+1)) him).trans
      ((le_max_right _ _).trans (le_max_right _ _))

/-- The label on each stage is the restriction of a single retraction in
boundary coordinates. Equal labels match across all stages. -/
theorem exists_fixed_word_labelled_inverse_history (a : E) (ha : a ∈ Bᶜ)
    (b : ℕ → ℝ) (hb : ∀ n, 0 < b n) :
    ∃ (W : Set E) (_ : IsOpen W) (hBW : B ⊆ W) (R : C(W,S2))
      (T : ℕ → Set E) (H : ℕ → E ≃ₜ E) (hT : ∀ n, T n ⊆ W)
      (v : ∀ n, C(S2,T n)),
      (∀ p, R ⟨boundaryEmbedding p,hBW (fixedWordBoundary_eq_embedding_range.symm ▸
        mem_range_self p)⟩ = p) ∧
      Pairwise (fun i j => Disjoint (T i) (T j)) ∧
      (∀ n, H n '' sphere (0 : E) 1 = T n) ∧
      (∀ n, IsPLSphere 2 (T n) ∧ T n ⊆ connectedComponentIn Bᶜ a) ∧
      (∀ n, (ContinuousMap.id S2).Homotopic ((restrictedLabel R (hT n)).comp (v n))) ∧
      (∀ n, Function.Surjective (restrictedLabel R (hT n))) ∧
      ∀ n (x : T n), let p := boundaryEmbedding (restrictedLabel R (hT n) x)
        dist (x : E) p < b n ∧ ∀ i < n, dist ((H i).symm x) ((H i).symm p) < b n := by
  let d := BingCoherentMarkedStages.budget 1
  have hd : ∀ n, 0 < d n := BingCoherentMarkedStages.budget_pos (by norm_num)
  have hdz : Tendsto d atTop (𝓝 0) := (BingCoherentMarkedStages.budget_summable 1).tendsto_atTop_zero
  obtain ⟨W,ho,hBW,R,T,H,F,hT,hR,dis,himg,hpl,sep,cW,_,closeT,hits⟩ :=
    exists_fixed_word_spheres_with_global_labels a ha (fun _ => Homeomorph.refl E) d hd
  let L (n : ℕ) := restrictedLabel R (hT n)
  have hitsL (j : ℕ) : Function.Surjective (L j) := by
    intro p
    obtain ⟨_,_,x,_,hx⟩ := hits j p
    exact ⟨x,hx⟩
  have sec (j : ℕ) : ∃ v : C(S2,T j), (ContinuousMap.id S2).Homotopic ((L j).comp v) :=
    actual_stage_homotopy_section (F j) R (hT j) (cW j) hBW hR (himg j) (sep j)
  choose v hv using sec
  have bound (j : ℕ) (x : T j) : dist (x : E) (boundaryEmbedding (L j x)) < d j :=
    (closeT j x).1
  obtain ⟨k,hk,hsmall,hprev⟩ := extract_inverse_history T H L d b hdz hb bound
  refine ⟨W,ho,hBW,R,T ∘ k,H ∘ k,fun n => hT (k n),fun n => v (k n),hR,
    fun _ _ h => dis (hk.injective.ne h),fun n => himg (k n),fun n => hpl (k n),fun n => hv (k n),
    fun n => hitsL (k n),fun n x => ⟨(bound (k n) x).trans (hsmall n),hprev n x⟩⟩

/-- Exact label matches compose through any intermediate stage. -/
theorem compose_equal_labels {X Y Z P : Type*} (l : X → P) (m : Y → P) (r : Z → P)
    (hm : Function.Surjective m) (x : X) (z : Z) :
    l x = r z ↔ ∃ y, l x = m y ∧ m y = r z := by
  constructor
  · intro h
    obtain ⟨y,hy⟩ := hm (l x)
    exact ⟨y,hy.symm,hy.trans h⟩
  · rintro ⟨_,hx,hz⟩
    exact hx.trans hz
end RauzyN4.BingLabelledInverseHistory
