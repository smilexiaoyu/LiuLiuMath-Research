import RauzyN4.BingActualFixedWordThreeColor
import DifferentialGeometry.Topology.FundamentalGroup.Sphere
import Mathlib.Logic.Denumerable
import Mathlib.Topology.Separation.Connected

/-! A single injective sequence of marked points on the projected-prefix frontier.
Its parameter sequence on the standard sphere is retained, and its finite initial
segments give nested nets for every prescribed sequence of positive radii. -/

noncomputable section

open Set Metric Topology
open DifferentialGeometry.Topology

namespace RauzyN4.BingOriginalDenseMarks

open BingActualFixedWordThreeColor R148ActualEuclideanBoundarySphere

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4000000

private abbrev E := EuclideanSpace ℝ (Fin 3)

private theorem exists_injective_dense_sphere_parameter :
    ∃ u : ℕ → StandardSphere, Function.Injective u ∧ DenseRange u := by
  classical
  let unit (i : Fin 3) : StandardSphere :=
    ⟨EuclideanSpace.single i 1, mem_sphere_zero_iff_norm.mpr (by simp)⟩
  let _ : Nontrivial StandardSphere := by
    refine nontrivial_iff.mpr ⟨unit 0, unit 1, ?_⟩
    intro h
    have hv := congrArg (fun p : StandardSphere => (p : E) (0 : Fin 3)) h
    change (EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) 0 =
      (EuclideanSpace.single (1 : Fin 3) (1 : ℝ)) 0 at hv
    norm_num [PiLp.single_apply] at hv
  let _ : SimplyConnectedSpace StandardSphere := sphereTwoSimplyConnectedSpace
  let _ : Infinite StandardSphere := PreconnectedSpace.infinite
  obtain ⟨D, hcount, hdense⟩ := TopologicalSpace.exists_countable_dense StandardSphere
  have hD : D.Infinite := by
    intro hfin
    have hDu : D = univ := hfin.isClosed.closure_eq.symm.trans hdense.closure_eq
    exact Set.infinite_univ (hDu ▸ hfin)
  let _ : Countable D := hcount.to_subtype
  let _ : Infinite D := hD.to_subtype
  let b : ℕ ≃ D := Classical.choice inferInstance
  exact ⟨(Subtype.val : D → StandardSphere) ∘ b,
    Subtype.val_injective.comp b.injective,
    hdense.denseRange_val.comp b.surjective.denseRange continuous_subtype_val⟩

/-- Sphere parameters, with no repetition, indexed once for all finite stages. -/
def sphereParameter : ℕ → StandardSphere :=
  Classical.choose exists_injective_dense_sphere_parameter

theorem sphereParameter_injective : Function.Injective sphereParameter :=
  (Classical.choose_spec exists_injective_dense_sphere_parameter).1

theorem denseRange_sphereParameter : DenseRange sphereParameter :=
  (Classical.choose_spec exists_injective_dense_sphere_parameter).2

private def sphereToBoundary (q : StandardSphere) : fixedWordBoundary :=
  ⟨boundaryEmbedding q, by
    rw [fixedWordBoundary_eq_embedding_range]
    exact mem_range_self q⟩

private theorem sphereToBoundary_surjective : Function.Surjective sphereToBoundary := by
  rintro ⟨x, hx⟩
  rw [fixedWordBoundary_eq_embedding_range] at hx
  obtain ⟨q, rfl⟩ := hx
  exact ⟨q, rfl⟩

/-- The marks lie on the frontier of the actual fixed word's projected prefixes. -/
def mark (i : ℕ) : fixedWordBoundary := sphereToBoundary (sphereParameter i)

@[simp] theorem mark_val_eq (i : ℕ) : (mark i : E) = boundaryEmbedding (sphereParameter i) := rfl

theorem mark_injective : Function.Injective mark := by
  intro i j h
  exact sphereParameter_injective (boundaryEmbedding_injective (congrArg Subtype.val h))

theorem coe_mark_injective : Function.Injective (fun i : ℕ => (mark i : E)) :=
  fun _ _ h => mark_injective (Subtype.ext h)

theorem denseRange_mark : DenseRange mark :=
  sphereToBoundary_surjective.denseRange.comp denseRange_sphereParameter
    (boundaryEmbedding.continuous.subtype_mk (fun q => (sphereToBoundary q).property))

theorem fixedWordBoundary_isCompact : IsCompact fixedWordBoundary := by
  rw [fixedWordBoundary_eq_embedding_range]
  exact isCompact_range boundaryEmbedding.continuous

theorem fixedWordBoundary_eq_closure_range_mark :
    fixedWordBoundary = closure (range fun i : ℕ => (mark i : E)) := by
  apply Subset.antisymm
  · intro x hx
    apply Metric.mem_closure_range_iff.mpr
    exact Metric.denseRange_iff.mp denseRange_mark (⟨x, hx⟩ : fixedWordBoundary)
  · apply closure_minimal _ fixedWordBoundary_isCompact.isClosed
    rintro _ ⟨i, rfl⟩
    exact (mark i).property

/-- The first `N` marks used as the finite indexed family in a marked stage. -/
def markPrefix (N : ℕ) : Fin N → fixedWordBoundary := fun i => mark i.val

theorem markPrefix_injective (N : ℕ) : Function.Injective (markPrefix N) :=
  mark_injective.comp Fin.val_injective

/-- The same finite family as a set of actual ambient points. -/
def prefixMarks (N : ℕ) : Finset E :=
  (Finset.range N).map ⟨fun i : ℕ => (mark i : E), coe_mark_injective⟩

theorem mem_prefixMarks {x : E} {N : ℕ} :
    x ∈ prefixMarks N ↔ ∃ i < N, (mark i : E) = x := by
  simp only [prefixMarks, Finset.mem_map, Finset.mem_range, Function.Embedding.coeFn_mk]

theorem prefixMarks_mono : Monotone prefixMarks :=
  fun _ _ h => Finset.map_subset_map.mpr (Finset.range_mono h)

@[simp] theorem card_prefixMarks (N : ℕ) : (prefixMarks N).card = N := by
  simp [prefixMarks]

/-- Compactness gives one uniform index for all points on the original boundary. -/
theorem exists_prefix_net (ε : ℝ) (hε : 0 < ε) :
    ∃ N : ℕ, ∀ x ∈ fixedWordBoundary, ∃ i < N, dist x (mark i : E) < ε := by
  classical
  have hcover : fixedWordBoundary ⊆ ⋃ i : ℕ, ball (mark i : E) ε := by
    intro x hx
    obtain ⟨i, hi⟩ :=
      Metric.denseRange_iff.mp denseRange_mark (⟨x, hx⟩ : fixedWordBoundary) ε hε
    exact mem_iUnion.mpr ⟨i, hi⟩
  obtain ⟨t, ht⟩ := fixedWordBoundary_isCompact.elim_finite_subcover
    (fun i : ℕ => ball (mark i : E) ε) (fun _ => isOpen_ball) hcover
  refine ⟨t.sup id + 1, ?_⟩
  intro x hx
  obtain ⟨i, hi⟩ := mem_iUnion.mp (ht hx)
  obtain ⟨hit, hxi⟩ := mem_iUnion.mp hi
  exact ⟨i, Nat.lt_succ_of_le (Finset.le_sup (f := id) hit), hxi⟩

/-- Simultaneous, strictly growing cutoffs for any prescribed positive stage radii. -/
theorem exists_strictMono_prefix_nets (ε : ℕ → ℝ) (hε : ∀ n, 0 < ε n) :
    ∃ N : ℕ → ℕ, StrictMono N ∧
      ∀ n, ∀ x ∈ fixedWordBoundary, ∃ i < N n, dist x (mark i : E) < ε n := by
  classical
  choose need hneed using fun n => exists_prefix_net (ε n) (hε n)
  let N : ℕ → ℕ := Nat.rec (need 0) (fun n previous => max (previous + 1) (need (n+1)))
  have hstep (n : ℕ) : N n < N (n+1) :=
    (Nat.lt_succ_self (N n)).trans_le (le_max_left _ _)
  have hdom (n : ℕ) : need n ≤ N n := by
    cases n with
    | zero => exact le_rfl
    | succ n => exact le_max_right _ _
  refine ⟨N, strictMono_nat_of_lt_succ hstep, ?_⟩
  intro n x hx
  obtain ⟨i, hi, hdist⟩ := hneed n x hx
  exact ⟨i, hi.trans_le (hdom n), hdist⟩

end RauzyN4.BingOriginalDenseMarks
