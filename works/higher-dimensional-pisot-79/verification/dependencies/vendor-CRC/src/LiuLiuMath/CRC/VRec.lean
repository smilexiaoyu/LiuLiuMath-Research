import LiuLiuMath.CRC.VRecStabilization

/-! # Recognizability in physical charts

At a stabilized scale, equality after one more inflation forces each supertile
from the first tiling to be read at the same position in the second.
-/
noncomputable section
set_option autoImplicit false
namespace LiuLiuMath.CRC.RealSubstitution
open Filter Set
variable {A Y : Type} {S : RealSubstitution A}

namespace Charts
variable [MetricSpace Y] (T : S.Charts Y)

/-- Descend one level by placing the start of a supertile in an expanded pair.
Stabilization keeps its offset when the last inflation is removed. -/
lemma vrec_descent (covers : ∀ x t, ∃ u a, T.occ x u a ∧ u ≤ t ∧ t < u + S.ℓ a)
    {j n : ℕ} (large : ∀ a c, S.ℓ a < S.ρ ^ j * S.ℓ c)
    (stable : ∀ a b c, T.vrecOffsets j n a b c = ⋃ m, T.vrecOffsets j m a b c)
    {x y : Y} (eq : T.inflate (n + 1) x = T.inflate (n + 1 + j) y)
    {u : ℝ} {a : A} (ha : T.occ x u a) :
    S.Reads T.occ (T.inflate (n + j) y) (S.ρ ^ n * u) (blockWord S.σ n a) := by
  obtain ⟨v, b, hb, hl, hr⟩ := T.vrec_cover covers y j u
  obtain ⟨c, hc⟩ := T.next hb
  let r := u - S.ρ ^ j * v
  have he : S.ρ ^ j * v + r = u := by unfold r; ring
  have hm : r ∈ T.vrecOffsets j n a b c := by
    rw [stable a b c]
    apply mem_iUnion.mpr
    refine ⟨n + 1, sub_nonneg.mpr hl, by unfold r; linarith, y, v, hb, hc, ?_⟩
    rw [he, ← eq]
    exact T.expand ha (n + 1)
  have h := T.vrec_read_of_mem large hm hb hc
  rwa [he] at h

/-- Recognizability needs only the successor law for inflation. The topology
enters through the chart API, with no compactness or continuity assumption. -/
theorem vrec_injective [Finite A] (hρ : 1 < S.ρ) (proper : ProperEnds S.σ)
    (positive : ∀ a b, b ∈ S.σ a) (onto : ∀ n, Function.Surjective (T.inflate n))
    (seq : ∀ n x, T.inflate (n + 1) x = T.inflate 1 (T.inflate n x))
    (covers : ∀ x t, ∃ u a, T.occ x u a ∧ u ≤ t ∧ t < u + S.ℓ a)
    (ext : ∀ x y, (∀ t a, T.occ x t a → T.occ y t a) → x = y)
    (aper : ∀ p : ℝ, 0 < p → ¬ (∀ x u a, T.occ x u a → T.occ x (u+p) a)) :
    Function.Injective (T.inflate 1) := by
  obtain ⟨j, large⟩ := vrec_scale hρ
  obtain ⟨n, stable⟩ := (T.vrec_stabilization hρ proper positive onto seq covers aper large).exists
  intro x y hxy
  obtain ⟨z, rfl⟩ := onto n x
  obtain ⟨w, rfl⟩ := onto (n + j) y
  have eq : T.inflate (n + 1) z = T.inflate (n + 1 + j) w := by
    rw [Nat.add_right_comm n 1 j, seq n z, seq (n + j) w]
    exact hxy
  apply ext
  intro t i hi
  obtain ⟨u, a, ha, hl, hr⟩ := T.vrec_cover covers z n t
  have hy := T.vrec_descent covers large stable eq ha
  exact T.vrec_copy (T.expand ha n) hy hi hl (by rw [physical_block]; exact hr) rfl

/-- With the identity and composition laws, every inflation is injective. -/
theorem vrec_injective_all [Finite A] (hρ : 1 < S.ρ) (proper : ProperEnds S.σ)
    (positive : ∀ a b, b ∈ S.σ a) (onto : ∀ n, Function.Surjective (T.inflate n))
    (comp : ∀ n m x, T.inflate (n + m) x = T.inflate n (T.inflate m x))
    (zero : ∀ x, T.inflate 0 x = x)
    (covers : ∀ x t, ∃ u a, T.occ x u a ∧ u ≤ t ∧ t < u + S.ℓ a)
    (ext : ∀ x y, (∀ t a, T.occ x t a → T.occ y t a) → x = y)
    (aper : ∀ p : ℝ, 0 < p → ¬ (∀ x u a, T.occ x u a → T.occ x (u+p) a)) :
    ∀ n, Function.Injective (T.inflate n) := by
  have seq (n : ℕ) (x : Y) : T.inflate (n + 1) x = T.inflate 1 (T.inflate n x) := by
    rw [Nat.add_comm, comp]
  have inj := T.vrec_injective hρ proper positive onto seq covers ext aper
  intro n
  induction n with
  | zero =>
    intro x y h
    rwa [zero, zero] at h
  | succ n ih =>
    intro x y h
    rw [seq n x, seq n y] at h
    exact ih (inj h)

end Charts
end LiuLiuMath.CRC.RealSubstitution
