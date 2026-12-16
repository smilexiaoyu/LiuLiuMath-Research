import RauzyNonball.Arithmetic

/-! Left Perron heights of integer corners, and the parent on the half-open strip. -/

namespace RauzyNonball.Geometry

open Finset
open scoped BigOperators

/-- The first `m` positive reciprocal powers. -/
def partialWeight (r : ℝ) (m : ℕ) : ℝ := ∑ j ∈ range m, r ^ (j+1)

theorem partialWeight_succ (r : ℝ) (m : ℕ) :
    partialWeight r (m+1) = r * (1 + partialWeight r m) := by
  induction m with
  | zero => simp [partialWeight]
  | succ m ih =>
    change partialWeight r (m+1+1) = r * (1 + partialWeight r (m+1))
    have h (k : ℕ) : partialWeight r (k+1) = partialWeight r k + r^(k+1) :=
      Finset.sum_range_succ _ _
    calc partialWeight r (m+1+1) = partialWeight r (m+1) + r^(m+1+1) := h _
         _ = r*(1+partialWeight r m) + r^(m+1)*r := by rw [ih, pow_succ r (m+1)]
         _ = r*(1+partialWeight r (m+1)) := by rw [h m]; ring

theorem partialWeight_mono {r : ℝ} (hr : 0 ≤ r) : Monotone (partialWeight r) :=
  monotone_nat_of_le_succ fun m => by simp [partialWeight, sum_range_succ, pow_nonneg hr]

def weight (r : ℝ) {n : ℕ} (i : Fin n) : ℝ := partialWeight r (n-i.val)

def height {n : ℕ} (r : ℝ) (x : Fin n → ℝ) : ℝ := ∑ i, weight r i * x i

def cornerHeight {n : ℕ} (r : ℝ) (z : Fin n → ℤ) : ℝ := height r (fun i => z i)

def InStrip {n : ℕ} (r : ℝ) (z : Fin n → ℤ) : Prop :=
  0 ≤ cornerHeight r z ∧ cornerHeight r z < 1

theorem weight_pos {n : ℕ} {r : ℝ} (hr : 0 < r) (i : Fin n) : 0 < weight r i := by
  have h : 1 ≤ n-i.val := by have := i.isLt; omega
  exact lt_of_lt_of_le (by simpa [partialWeight] using hr : 0 < partialWeight r 1)
    (partialWeight_mono hr.le h)

theorem weight_le_one {n : ℕ} {r : ℝ} (hr : 0 ≤ r) (hroot : partialWeight r n = 1)
    (i : Fin n) : weight r i ≤ 1 :=
  (partialWeight_mono hr (Nat.sub_le n i.val)).trans_eq hroot

@[simp] theorem weight_zero {p : ℕ} {r : ℝ} (hroot : partialWeight r (p+1) = 1) :
    weight r (0 : Fin (p+1)) = 1 := by simpa [weight] using hroot

theorem weight_castSucc {p : ℕ} (r : ℝ) (i : Fin p) :
    weight r i.castSucc = r * (1 + weight r i.succ) := by
  unfold weight
  have h : p+1-i.castSucc.val = (p+1-i.succ.val)+1 := by
    simp only [Fin.val_castSucc, Fin.val_succ]; have := i.isLt; omega
  rw [h, partialWeight_succ]

@[simp] theorem weight_last (r : ℝ) (p : ℕ) : weight r (Fin.last p) = r := by
  simp [weight, partialWeight]

/-- The height eigenrow, including the normalization at the zeroth coordinate. -/
theorem height_companion {p : ℕ} {r : ℝ} (hroot : partialWeight r (p+1) = 1)
    (x : Fin (p+1) → ℝ) : r * height r (companion x) = height r x := by
  unfold height
  rw [Fin.sum_univ_succ (fun i => weight r i * companion x i), weight_zero hroot,
    companion_zero, one_mul, mul_add, Finset.mul_sum, Finset.mul_sum,
    Fin.sum_univ_castSucc (fun i => r*x i), Fin.sum_univ_castSucc (fun i => weight r i*x i)]
  simp only [companion_succ, weight_last, weight_castSucc]
  rw [add_right_comm, ← Finset.sum_add_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem cornerHeight_companion {p : ℕ} {r : ℝ} (hroot : partialWeight r (p+1) = 1)
    (z : Fin (p+1) → ℤ) : r * cornerHeight r (companion z) = cornerHeight r z := by
  have h : (fun i => ((companion z i : ℤ) : ℝ)) = companion (fun i => (z i : ℝ)) := by
    funext i
    refine Fin.cases ?_ (fun j => ?_) i <;> simp
  unfold cornerHeight
  rw [h, height_companion hroot]

theorem weight_deficit_lt_one {p : ℕ} (hp : 0 < p) {r : ℝ}
    (hr : 1/2 < r) (hroot : partialWeight r (p+1) = 1) :
    (∑ i : Fin (p+1), (1 - weight r i)) < 1 := by
  let W := ∑ i : Fin (p+1), weight r i
  have h := height_companion hroot (fun _ => 1)
  have hW : height r (fun _ : Fin (p+1) => 1) = W := by simp [height, W]
  have hM : height r (companion (fun _ : Fin (p+1) => (1:ℝ))) = p + W := by
    simp [height, W, Fin.sum_univ_succ, weight_zero hroot]
    ring
  rw [hW, hM] at h
  have hpos : (0:ℝ) < p := by exact_mod_cast hp
  have hWp : (p:ℝ) < W := by
    by_contra! hle
    have hwpos : 0 < W := by
      unfold W
      exact Finset.sum_pos (fun i _ => weight_pos (by linarith : 0 < r) i) univ_nonempty
    nlinarith [mul_pos (show 0 < r-1/2 by linarith) (show 0 < (p:ℝ)+W by linarith)]
  simpa [sum_sub_distrib, W] using (show (p : ℝ)+1-W < 1 by linarith)

noncomputable def parentDigit {n : ℕ} (r : ℝ) (z : Fin n → ℤ) : ℤ :=
  ⌊cornerHeight r z / r⌋

noncomputable def parent {n : ℕ} (r : ℝ) (z : Fin n → ℤ) : Fin n → ℤ :=
  companion z - parentDigit r z • unitVec

theorem parentDigit_bounds {n : ℕ} {r : ℝ} (hr : 1/2 < r) {z : Fin n → ℤ}
    (hz : InStrip r z) : 0 ≤ parentDigit r z ∧ parentDigit r z ≤ 1 := by
  have hr0 : 0 < r := by linarith
  refine ⟨Int.floor_nonneg.mpr (div_nonneg hz.1 hr0.le), ?_⟩
  have h := Int.floor_lt.mpr ((div_lt_iff₀ hr0).mpr
    (by have := hz.2; push_cast; linarith : cornerHeight r z < (2:ℤ)*r))
  change ⌊cornerHeight r z / r⌋ ≤ 1
  omega

theorem parent_carry {n : ℕ} (r : ℝ) (z : Fin n → ℤ) :
    carryStep (parent r z) (parentDigit r z) = z := by
  simp [carryStep, parent]

@[simp] theorem parent_first {p : ℕ} (r : ℝ) (z : Fin (p+1) → ℤ) :
    parent r z 0 = (∑ i, z i) - parentDigit r z := by simp [parent]

@[simp] theorem parent_shift {p : ℕ} (r : ℝ) (z : Fin (p+1) → ℤ) (i : Fin p) :
    parent r z i.succ = z i.castSucc := by simp [parent]

theorem height_parent {p : ℕ} {r : ℝ} (hr : r ≠ 0) (hroot : partialWeight r (p+1) = 1)
    (z : Fin (p+1) → ℤ) :
    cornerHeight r (parent r z) = cornerHeight r z / r - parentDigit r z := by
  have hm := cornerHeight_companion hroot z
  have h : cornerHeight r (parent r z) = cornerHeight r (companion z) - parentDigit r z := by
    simp [cornerHeight, height, Fin.sum_univ_succ, weight_zero hroot]
    ring
  rw [h, ← hm]
  field_simp

theorem parent_mem_strip {p : ℕ} {r : ℝ} (hr : r ≠ 0) (hroot : partialWeight r (p+1) = 1)
    (z : Fin (p+1) → ℤ) : InStrip r (parent r z) := by
  rw [InStrip, height_parent hr hroot]
  exact ⟨sub_nonneg.mpr (Int.floor_le _), sub_lt_iff_lt_add'.mpr (Int.lt_floor_add_one _)⟩

/-- Bounded boxes are forward invariant on the actual half-open integer strip. -/
theorem parent_preserves_box {p : ℕ} (hp : 0 < p) {r : ℝ} (hr : 1/2 < r)
    (hroot : partialWeight r (p+1) = 1) {z : Fin (p+1) → ℤ}
    (hz : InStrip r z) {B : ℤ} (hB : 0 < B) (hb : ∀ i, |z i| ≤ B) :
    ∀ i, |parent r z i| ≤ B := by
  have hr0 : 0 ≤ r := by linarith
  have hcoef (i : Fin (p+1)) : 0 ≤ 1 - weight r i := sub_nonneg.mpr (weight_le_one hr0 hroot i)
  have hsplit : (∑ i, (z i : ℝ)) =
      cornerHeight r z + ∑ i, (1-weight r i)*(z i : ℝ) := by
    unfold cornerHeight height
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    ring
  have hsum : |∑ i, (1-weight r i)*(z i : ℝ)| < (B:ℝ) := calc
    _ ≤ ∑ i, |(1-weight r i)*(z i : ℝ)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i, (1-weight r i)*(B:ℝ) := by
      apply sum_le_sum
      intro i _
      rw [abs_mul, abs_of_nonneg (hcoef i)]
      exact mul_le_mul_of_nonneg_left (by exact_mod_cast hb i) (hcoef i)
    _ = (∑ i, (1-weight r i))*(B:ℝ) := by rw [sum_mul]
    _ < B := by simpa using (mul_lt_mul_of_pos_right (weight_deficit_lt_one hp hr hroot)
                              (by exact_mod_cast hB : 0 < (B:ℝ)))
  obtain ⟨hlo,hhi⟩ := abs_lt.mp hsum
  obtain ⟨hzlo,hzhi⟩ := hz
  have hlo' : -B < ∑ i, z i := by exact_mod_cast (show -(B:ℝ) < ∑ i, (z i:ℝ) by linarith)
  have hhi' : (∑ i, z i) < B+1 := by exact_mod_cast (show (∑ i, (z i:ℝ)) < (B:ℝ)+1 by linarith)
  obtain ⟨hd0,hd1⟩ := parentDigit_bounds hr ⟨hzlo,hzhi⟩
  intro i
  refine Fin.cases ?_ (fun j => by simpa using hb j.castSucc) i
  rw [parent_first, abs_le]
  omega

#print axioms height_companion
#print axioms weight_deficit_lt_one
#print axioms parent_mem_strip
#print axioms parent_preserves_box
end RauzyNonball.Geometry
