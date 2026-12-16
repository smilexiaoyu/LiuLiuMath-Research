import RauzyNonball.GeometryParent
import RauzyNonball.ModelDynamics

/-! The strip dynamics accepts exactly the full legal binary language. -/

namespace RauzyNonball.Geometry
open Function Finset
open scoped BigOperators

variable {n p : ℕ}

theorem partialWeight_eq_rootSum (n : ℕ) (r : ℝ) : partialWeight r n = rootSum n r := by
  exact Finset.sum_range (fun j => r^(j+1))

theorem half_lt_rho {n : ℕ} (hn : 0 < n) : 1/2 < rho n := by
  exact RauzyNonball.half_lt_rho hn

theorem standard_root {n : ℕ} (hn : 0 < n) : partialWeight (rho n) n = 1 := by
  rw [partialWeight_eq_rootSum, (rho_spec hn).2]

def bitInt (b : Bool) : ℤ := if b then 1 else 0

def pathState (z : Fin n → ℤ) (a : ℕ → Bool) : ℕ → Fin n → ℤ
  | 0 => z
  | t+1 => carryStep (pathState z a t) (bitInt (a t))

def AdmissibleFrom (r : ℝ) (z : Fin n → ℤ) (a : ℕ → Bool) : Prop :=
  ∀ t, InStrip r (pathState z a t)

theorem height_carryStep {r : ℝ} (hroot : partialWeight r (p+1) = 1)
    (z : Fin (p+1) → ℤ) (a : ℤ) :
    cornerHeight r (carryStep z a) = r * (cornerHeight r z + a) := by
  rw [← cornerHeight_companion hroot _, companion_carryStep]
  congr 1
  simp [cornerHeight, height, Fin.sum_univ_succ, weight_zero hroot]
  ring

theorem parent_child {r : ℝ} (hr : 0 < r) (hroot : partialWeight r (p+1) = 1)
    {z : Fin (p+1) → ℤ} (hz : InStrip r z) (a : ℤ) :
    parent r (carryStep z a) = z ∧ parentDigit r (carryStep z a) = a := by
  have h : parentDigit r (carryStep z a) = a := by
    unfold parentDigit
    rw [height_carryStep hroot, mul_div_cancel_left₀ _ hr.ne', Int.floor_add_intCast,
      Int.floor_eq_zero_iff.mpr hz, zero_add]
  exact ⟨by simp [parent,h],h⟩

theorem inversePath_step {r : ℝ} (hr : 0 < r) (hroot : partialWeight r (p+1) = 1)
    {z : Fin (p+1) → ℤ} {a : ℕ → Bool} (ha : AdmissibleFrom r z a) (t : ℕ) :
    parent r (pathState z a (t+1)) = pathState z a t :=
  (parent_child hr hroot (ha t) _).1

/-- Paths specified directly by integer states and the deterministic parent. -/
def IsInversePath (r : ℝ) (z : Fin n → ℤ) (s : ℕ → Fin n → ℤ) : Prop :=
  s 0 = z ∧ (∀ t, InStrip r (s t)) ∧ ∀ t, parent r (s (t+1)) = s t

noncomputable def inversePathDigits (r : ℝ) (s : ℕ → Fin n → ℤ) (t : ℕ) : Bool :=
  decide (parentDigit r (s (t+1)) = 1)

theorem pathState_of_inversePath {r : ℝ} (hr : 1/2 < r) {z : Fin n → ℤ} {s : ℕ → Fin n → ℤ}
    (hs : IsInversePath r z s) (t : ℕ) : pathState z (inversePathDigits r s) t = s t := by
  induction t with
  | zero => exact hs.1.symm
  | succ t ih =>
    have hb := parentDigit_bounds hr (hs.2.1 (t+1))
    have hd : bitInt (inversePathDigits r s t) = parentDigit r (s (t+1)) := by
      by_cases h : parentDigit r (s (t+1)) = 1 <;> simp [inversePathDigits,bitInt,h] <;> omega
    rw [pathState,ih,hd,← hs.2.2 t,parent_carry]

/-- All infinite integer inverse paths correspond bijectively to the streams
used in the full endpoint tile. -/
noncomputable def inversePathEquiv (p : ℕ) (z : Fin (p+1) → ℤ) :
    {a // AdmissibleFrom (rho (p+1)) z a} ≃ {s // IsInversePath (rho (p+1)) z s} where
  toFun a := ⟨pathState z a.val,rfl,a.property,
    inversePath_step (rho_spec (Nat.succ_pos p)).1 (standard_root (Nat.succ_pos p)) a.property⟩
  invFun s := ⟨inversePathDigits (rho (p+1)) s.val,fun t => by
    rw [pathState_of_inversePath (half_lt_rho (Nat.succ_pos p)) s.property]
    exact s.property.2.1 t⟩
  left_inv a := by
    apply Subtype.ext
    funext t
    change decide (parentDigit (rho (p+1)) (carryStep (pathState z a.val t) (bitInt (a.val t))) = 1) = a.val t
    rw [(parent_child (rho_spec (Nat.succ_pos p)).1 (standard_root (Nat.succ_pos p)) (a.property t) _).2]
    cases a.val t <;> rfl
  right_inv s := Subtype.ext (funext (pathState_of_inversePath (half_lt_rho (Nat.succ_pos p)) s.property))

/-- Number of immediately preceding consecutive ones at a time cut. -/
def trailingRun (a : ℕ → Bool) : ℕ → ℕ
  | 0 => 0
  | t+1 => if a t then trailingRun a t + 1 else 0

theorem trailingRun_le (a : ℕ → Bool) (t : ℕ) : trailingRun a t ≤ t := by
  induction t with
  | zero => rfl
  | succ t ih => cases h : a t <;> simp [trailingRun,h] <;> omega

theorem trailingRun_true {a : ℕ → Bool} {t k : ℕ} (hk : k ≤ trailingRun a t)
    (j : ℕ) (hj : j < k) : a (t-k+j) = true := by
  induction t generalizing k j with
  | zero => simp [trailingRun] at hk; omega
  | succ t ih =>
    cases hat : a t with
    | false => simp [trailingRun,hat] at hk; omega
    | true =>
      cases k with
      | zero => omega
      | succ k =>
        simp [trailingRun,hat] at hk
        have ht := trailingRun_le a t
        by_cases h : j < k
        · simpa using ih hk j h
        · convert hat using 1; congr 1; omega

theorem trailingRun_lt_of_legal {n : ℕ} {a : ℕ → Bool} (ha : Legal n a) (t : ℕ) :
    trailingRun a t < n := by
  by_contra! h
  obtain ⟨j,hj⟩ := ha (t-n)
  rw [trailingRun_true h j.val j.isLt] at hj
  contradiction

/-- After k successive ones the strip height gains the exact finite Perron sum. -/
theorem height_after_ones {r : ℝ} (hroot : partialWeight r (p+1) = 1)
    (z : Fin (p+1) → ℤ) (a : ℕ → Bool) (t k : ℕ) (h : ∀ i < k, a (t+i) = true) :
    cornerHeight r (pathState z a (t+k)) =
      r^k * cornerHeight r (pathState z a t) + partialWeight r k := by
  induction k with
  | zero => simp [partialWeight]
  | succ k ih =>
    change cornerHeight r (carryStep (pathState z a (t+k)) (bitInt (a (t+k)))) = _
    rw [height_carryStep hroot, h k (by omega), ih (fun i hi => h i (by omega)),
      partialWeight_succ, pow_succ]
    simp [bitInt]
    ring

theorem legal_of_admissible {r : ℝ} (hr : 0 < r) (hroot : partialWeight r (p+1) = 1)
    {z : Fin (p+1) → ℤ} {a : ℕ → Bool} (ha : AdmissibleFrom r z a) : Legal (p+1) a := by
  intro t
  by_contra! no
  have h (i : ℕ) (hi : i < p+1) : a (t+i) = true := by
    simpa using no (⟨i,hi⟩ : Fin (p+1))
  have hval := height_after_ones hroot z a t (p+1) h
  rw [hroot] at hval
  have hh := (ha (t+(p+1))).2
  linarith [mul_nonneg (pow_nonneg hr.le (p+1)) (ha t).1]

theorem admissible_zero_of_legal {r : ℝ} (hr : 0 < r) (hroot : partialWeight r (p+1) = 1)
    {a : ℕ → Bool} (ha : Legal (p+1) a) : AdmissibleFrom r (0 : Fin (p+1) → ℤ) a := by
  let z t := pathState (0 : Fin (p+1) → ℤ) a t
  have all_le (t : ℕ) : partialWeight r (trailingRun a t + 1) ≤ 1 :=
    (partialWeight_mono hr.le (trailingRun_lt_of_legal ha t)).trans_eq hroot
  have bound (t : ℕ) : 0 ≤ cornerHeight r (z t) ∧
      cornerHeight r (z t) < partialWeight r (trailingRun a t + 1) := by
    induction t with
    | zero => simpa [z,pathState,cornerHeight,height,trailingRun,partialWeight] using hr
    | succ t ih =>
      change 0 ≤ cornerHeight r (carryStep (z t) (bitInt (a t))) ∧ _
      have hv : cornerHeight r (z (t+1)) = r*(cornerHeight r (z t) + bitInt (a t)) :=
        height_carryStep hroot _ _
      rw [height_carryStep hroot,hv]
      cases ht : a t with
      | false =>
        simp [trailingRun,ht,bitInt,partialWeight]
        exact ⟨mul_nonneg hr.le ih.1,by have h := ih.2.trans_le (all_le t); nlinarith⟩
      | true =>
        simp only [trailingRun,ht,if_true,bitInt,Int.cast_one]
        rw [partialWeight_succ]
        exact ⟨mul_nonneg hr.le (by linarith [ih.1]), mul_lt_mul_of_pos_left (by linarith [ih.2]) hr⟩
  exact fun t => ⟨(bound t).1,(bound t).2.trans_le (all_le t)⟩

theorem admissible_standard_iff_legal (p : ℕ) (a : ℕ → Bool) :
    AdmissibleFrom (rho (p+1)) (0 : Fin (p+1) → ℤ) a ↔ Legal (p+1) a :=
  ⟨legal_of_admissible (rho_spec (Nat.succ_pos p)).1 (standard_root (Nat.succ_pos p)),
   admissible_zero_of_legal (rho_spec (Nat.succ_pos p)).1 (standard_root (Nat.succ_pos p))⟩

theorem standard_parent_terminates (hp : 0 < p) {z : Fin (p+1) → ℤ}
    (hz : InStrip (rho (p+1)) z) : ∃ k, (parent (rho (p+1)))^[k] z = 0 :=
  parent_terminates hp (half_lt_rho (Nat.succ_pos p)) (standard_root (Nat.succ_pos p)) _ hz

/-- The full inverse-path tile, in the same sum-zero plane and using the same
infinite-series address as the original standard tile. -/
noncomputable def pathTile (n : ℕ) (z : Fin n → ℤ) : Set (Plane n) :=
  (fun a => project n (fun i => (z i:ℝ)) + address n a) '' {a | AdmissibleFrom (rho n) z a}

@[simp] theorem pathTile_zero (p : ℕ) : pathTile (p+1) 0 = fullTile (p+1) := by
  have hz : project (p+1) (fun _ : Fin (p+1) => (0:ℝ)) = 0 := map_zero _
  ext y
  simp [pathTile,fullTile,admissible_standard_iff_legal,hz]

theorem mem_pathTile_iff_integer_path (p : ℕ) (z : Fin (p+1) → ℤ) (y : Plane (p+1)) :
    y ∈ pathTile (p+1) z ↔ ∃ s : ℕ → Fin (p+1) → ℤ, IsInversePath (rho (p+1)) z s ∧
      project (p+1) (fun i => (z i:ℝ)) + address (p+1) (inversePathDigits (rho (p+1)) s) = y := by
  let e := inversePathEquiv p z
  constructor
  · rintro ⟨a,ha,he⟩
    let s := e ⟨a,ha⟩
    have hd : inversePathDigits (rho (p+1)) s.val = a :=
      congrArg Subtype.val (e.symm_apply_apply ⟨a,ha⟩)
    exact ⟨s.val,s.property,by rw [hd]; exact he⟩
  · rintro ⟨s,hs,he⟩
    exact ⟨_,(e.symm ⟨s,hs⟩).property,he⟩

#print axioms half_lt_rho
#print axioms standard_parent_terminates
#print axioms inversePath_step
#print axioms inversePathEquiv
#print axioms mem_pathTile_iff_integer_path
#print axioms admissible_standard_iff_legal
#print axioms pathTile_zero
end RauzyNonball.Geometry
