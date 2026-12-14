import S3Rule
import LiuLiuMath.CRC.Blocks

/-! # Exact invertible counting operators for the actual proper Fibonacci rule

Authors: Chunqing Liu, Chuyu Liu.
-/

set_option autoImplicit false
noncomputable section

namespace Pisot79.CechBridge.FibonacciCounting

open Pisot79.Rule Pisot79.Rule.Letter LiuLiuMath.CRC

def count (n : ℕ) (w : Letter → ℚ) (a : Letter) : ℚ :=
  ((blockWord word n a).map w).sum

theorem flatMap_singletons {A : Type*} (l : List A) :
    l.flatMap (fun a => [a]) = l := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [List.flatMap_cons, ih]

@[simp] theorem count_zero (w : Letter → ℚ) : count 0 w = w := by
  funext a
  change w a + 0 = w a
  exact add_zero _

theorem count_one_apply (w : Letter → ℚ) (a : Letter) :
    count 1 w a = ((word a).map w).sum := by
  change (((word a).flatMap (fun i => [i])).map w).sum = _
  rw [flatMap_singletons]

theorem count_one_A (w : Letter → ℚ) : count 1 w A = 13 * w A + 8 * w B := by
  rw [count_one_apply, word_A_exact]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  ring

theorem count_one_B (w : Letter → ℚ) : count 1 w B = 8 * w A + 5 * w B := by
  rw [count_one_apply, word_B_exact]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  ring

def inverseWeight (F : Letter → ℚ) : Letter → ℚ
  | A => 5 * F A - 8 * F B
  | B => 13 * F B - 8 * F A

theorem count_one_inverse (F : Letter → ℚ) : count 1 (inverseWeight F) = F := by
  funext a
  cases a with
  | A => rw [count_one_A]; simp only [inverseWeight]; ring
  | B => rw [count_one_B]; simp only [inverseWeight]; ring

theorem count_one_injective : Function.Injective (count 1) := by
  intro w v h
  have ha := congrFun h A
  have hb := congrFun h B
  rw [count_one_A, count_one_A] at ha
  rw [count_one_B, count_one_B] at hb
  funext a
  cases a <;> linarith

theorem sum_map_flatMap {A B : Type*} (l : List A) (f : A → List B) (w : B → ℚ) :
    ((l.flatMap f).map w).sum = (l.map (fun a => ((f a).map w).sum)).sum := by
  induction l with
  | nil => rfl
  | cons a l ih => simpa only [List.flatMap_cons, List.map_append, List.sum_append,
      List.map_cons, List.sum_cons] using congrArg (((f a).map w).sum + ·) ih

theorem count_succ (n : ℕ) (w : Letter → ℚ) : count (n + 1) w = count 1 (count n w) := by
  funext a
  change (((word a).flatMap (blockWord word n)).map w).sum = _
  rw [sum_map_flatMap]
  rw [count_one_apply]
  rfl

theorem count_surjective (n : ℕ) : Function.Surjective (count n) := by
  induction n with
  | zero => intro F; exact ⟨F, count_zero F⟩
  | succ n ih =>
      intro F
      obtain ⟨w, hw⟩ := ih (inverseWeight F)
      exact ⟨w, by rw [count_succ n, hw, count_one_inverse]⟩

theorem count_injective (n : ℕ) : Function.Injective (count n) := by
  induction n with
  | zero => intro w v h; simpa only [count_zero] using h
  | succ n ih =>
      intro w v h
      simp only [count_succ n] at h
      exact ih (count_one_injective h)

theorem actual_counts_surjective (n : ℕ) (F : Letter → ℚ) :
    ∃ w : Letter → ℚ, ∀ a, ((blockWord word n a).map w).sum = F a := by
  obtain ⟨w, hw⟩ := count_surjective n F
  exact ⟨w, fun a => congrFun hw a⟩

theorem actual_counts_zero (n : ℕ) (w : Letter → ℚ)
    (h : ∀ a, ((blockWord word n a).map w).sum = 0) : w = 0 := by
  apply count_injective n
  funext a
  change ((blockWord word n a).map w).sum = ((blockWord word n a).map (0 : Letter → ℚ)).sum
  rw [h]
  symm
  generalize blockWord word n a = l
  induction l with
  | nil => rfl
  | cons a l ih =>
      change (0 : ℚ) + (l.map (0 : Letter → ℚ)).sum = 0
      rw [zero_add, ih]

end Pisot79.CechBridge.FibonacciCounting

#print axioms Pisot79.CechBridge.FibonacciCounting.actual_counts_surjective
#print axioms Pisot79.CechBridge.FibonacciCounting.actual_counts_zero
