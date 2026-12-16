import RauzyNonball.ModelConvergence
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Topology.Algebra.InfiniteSum.Module

/-! Closed legal address spaces, compact cylinders, and approximation by finite prefixes. -/

noncomputable section
namespace RauzyNonball
open Set Filter
open scoped BigOperators Topology

theorem isClosed_legal (n : ℕ) : IsClosed {a : ℕ → Bool | Legal n a} := by
  have e : {a : ℕ → Bool | Legal n a} =
      ⋂ k : ℕ, ⋃ i : Fin n, {a : ℕ → Bool | a (k+i.val) = false} := by
    ext a; simp [Legal]
  rw [e]; apply isClosed_iInter; intro k; apply isClosed_iUnion_of_finite; intro i
  exact isClosed_eq (continuous_apply _) continuous_const

theorem isClosed_hasPrefix (w : List Bool) : IsClosed {a | HasPrefix w a} := by
  have e : {a | HasPrefix w a} = ⋂ i : Fin w.length, {a : ℕ → Bool | a i.val = w[i.val]} := by
    ext a; simp [HasPrefix]
  rw [e]; exact isClosed_iInter fun i => isClosed_eq (continuous_apply _) continuous_const

theorem continuous_address {n : ℕ} (hn : 0 < n) : Continuous (address n) := by
  apply continuous_tsum (u := fun j : ℕ => ‖(H n ^ j) (digitPoint n)‖)
  · intro j
    exact (continuous_of_discreteTopology (f := fun b : Bool =>
      if b then (H n ^ j) (digitPoint n) else 0)).comp (continuous_apply j)
  · exact summable_norm_orbit hn _
  · exact fun j a => norm_digitTerm_le n a j

theorem isCompact_fullTile {n : ℕ} (hn : 0 < n) : IsCompact (fullTile n) :=
  (isClosed_legal n).isCompact.image (continuous_address hn)

theorem isClosed_fullTile {n : ℕ} (hn : 0 < n) : IsClosed (fullTile n) :=
  (isCompact_fullTile hn).isClosed

theorem isCompact_cylinder {n : ℕ} (hn : 0 < n) (w : List Bool) : IsCompact (cylinder n w) :=
  ((isClosed_legal n).inter (isClosed_hasPrefix w)).isCompact.image (continuous_address hn)

theorem isClosed_cylinder {n : ℕ} (hn : 0 < n) (w : List Bool) : IsClosed (cylinder n w) :=
  (isCompact_cylinder hn w).isClosed

def truncateStream (a : ℕ → Bool) (h j : ℕ) : Bool := if j < h then a j else false

theorem Legal.truncate {n : ℕ} {a : ℕ → Bool} (ha : Legal n a) (h : ℕ) :
    Legal n (truncateStream a h) := by
  intro k
  obtain ⟨i,hi⟩ := ha k
  exact ⟨i, by simp [truncateStream, hi]⟩

theorem Legal.shift {n : ℕ} {a : ℕ → Bool} (ha : Legal n a) (h : ℕ) :
    Legal n (fun j => a (h+j)) := by
  intro k; simpa [Nat.add_assoc] using ha (h+k)

theorem address_truncate (n : ℕ) (a : ℕ → Bool) (h : ℕ) :
    address n (truncateStream a h) = ∑ j ∈ Finset.range h, digitTerm n a j := by
  unfold address
  rw [tsum_eq_sum (s := Finset.range h) (fun j hj => by
    have he : ¬ j < h := fun hl => hj (Finset.mem_range.mpr hl)
    simp [digitTerm, truncateStream, he])]
  apply Finset.sum_congr rfl; intro j hj
  simp [digitTerm, truncateStream, Finset.mem_range.mp hj]

/-- All finite legal digit sums in the original increasing-power order. -/
def finiteValues (n : ℕ) : Set (Plane n) :=
  {x | ∃ (a : ℕ → Bool) (h : ℕ), Legal n a ∧ (∑ j ∈ Finset.range h, digitTerm n a j) = x}

theorem fullTile_eq_closure_finiteValues {n : ℕ} (hn : 0 < n) :
    fullTile n = closure (finiteValues n) := by
  apply Set.Subset.antisymm
  · rintro _ ⟨a,ha,rfl⟩
    apply mem_closure_of_tendsto (hasSum_address hn a).tendsto_sum_nat
    exact Filter.Eventually.of_forall fun h => ⟨a,h,ha,rfl⟩
  · apply (isClosed_fullTile hn).closure_subset_iff.mpr
    rintro _ ⟨a,h,ha,rfl⟩
    exact ⟨truncateStream a h, ha.truncate h, address_truncate n a h⟩

theorem address_split {n : ℕ} (hn : 0 < n) (a : ℕ → Bool) (h : ℕ) :
    address n a = (∑ j ∈ Finset.range h, digitTerm n a j) +
      (H n ^ h) (address n (fun j => a (h+j))) := by
  rw [address, ← (hasSum_address hn a).summable.sum_add_tsum_nat_add h]
  congr 1
  rw [address, ContinuousLinearMap.map_tsum _ (hasSum_address hn _).summable]
  apply tsum_congr; intro k
  rw [Nat.add_comm k h]
  cases he : a (h+k) <;> simp [digitTerm, he, pow_add]

theorem norm_address_le {n : ℕ} (hn : 0 < n) (a : ℕ → Bool) :
    ‖address n a‖ ≤ ∑' k : ℕ, ‖(H n ^ k) (digitPoint n)‖ :=
  (norm_tsum_le_tsum_norm (summable_norm_digitTerm hn a)).trans
    ((summable_norm_digitTerm hn a).tsum_le_tsum (norm_digitTerm_le n a) (summable_norm_orbit hn _))

/-- The truncation error bound is independent of the stream, including across cylinder boundaries. -/
theorem address_tail_bound {n : ℕ} (hn : 0 < n) (a : ℕ → Bool) (h : ℕ) :
    ‖address n a - ∑ j ∈ Finset.range h, digitTerm n a j‖ ≤
      ‖H n ^ h‖ * ∑' k : ℕ, ‖(H n ^ k) (digitPoint n)‖ := by
  rw [address_split hn a h, add_sub_cancel_left]
  exact ((H n ^ h).le_opNorm _).trans
    (mul_le_mul_of_nonneg_left (norm_address_le hn _) (H n ^ h).opNorm_nonneg)

theorem fullTile_eq_iUnion_cylinder (n h : ℕ) :
    fullTile n = ⋃ w : Fin h → Bool, cylinder n (List.ofFn w) := by
  apply Set.Subset.antisymm
  · rintro _ ⟨a,ha,rfl⟩
    apply Set.mem_iUnion.mpr
    refine ⟨fun i => a i.val, a, ⟨ha, ?_⟩, rfl⟩
    intro i; simp
  · exact Set.iUnion_subset fun w => cylinder_subset_fullTile _ _

#print axioms continuous_address
#print axioms isCompact_fullTile
#print axioms isClosed_cylinder
#print axioms fullTile_eq_closure_finiteValues
#print axioms address_split
#print axioms address_tail_bound
end RauzyNonball
