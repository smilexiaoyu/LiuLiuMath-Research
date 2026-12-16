import Mathlib.Data.Int.ConditionallyCompleteOrder
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Finite integer certificates for bounded companion residuals. A row is a
polynomial in forward time shifts, in ascending order. Every elimination is
an identity of integers on arbitrary two-sided sequences. -/
namespace RauzyNonball.LowSources

abbrev Row := List ℤ

def eval : Row → (ℤ → ℤ) → ℤ → ℤ
  | [], _, _ => 0
  | a :: p, z, t => a*z t + eval p z (t+1)

def plus : Row → Row → Row
  | [], q => q
  | a::p, [] => a::p
  | a::p, b::q => (a+b) :: plus p q

def conv : Row → Row → Row
  | [], _ => []
  | a::p, q => plus (q.map (a*·)) (0 :: conv p q)

def mono : ℕ → ℤ → Row
  | 0, a => [a]
  | b+1, a => 0 :: mono b a

def l1 : Row → ℤ
  | [] => 0
  | a::p => |a| + l1 p

def posMass : Row → ℤ
  | [] => 0
  | a::p => max a 0 + posMass p

def negMass : Row → ℤ
  | [] => 0
  | a::p => min a 0 + negMass p

def remainder (g q f : Row) : Row := plus g ((conv q f).map ((-1:ℤ)*·))

theorem eval_plus (p q : Row) (z : ℤ → ℤ) (t : ℤ) :
    eval (plus p q) z t = eval p z t + eval q z t := by
  induction p generalizing q t with
  | nil => simp [plus,eval]
  | cons a p ih => cases q <;> simp [plus,eval,ih] <;> ring

theorem eval_scale (a : ℤ) (p : Row) (z : ℤ → ℤ) (t : ℤ) :
    eval (p.map (a*·)) z t = a*eval p z t := by
  induction p generalizing t with
  | nil => simp [eval]
  | cons b p ih => simp [eval,ih]; ring

theorem eval_conv (p q : Row) (z : ℤ → ℤ) (t : ℤ) :
    eval (conv p q) z t = eval p (eval q z) t := by
  induction p generalizing t with
  | nil => rfl
  | cons a p ih => simp [conv,eval_plus,eval_scale,eval,ih]

theorem eval_remainder (g q f : Row) (z : ℤ → ℤ) (t : ℤ) :
    eval (remainder g q f) z t = eval g z t - eval q (eval f z) t := by
  rw [remainder,eval_plus,eval_scale,eval_conv]
  ring

theorem eval_mono (b : ℕ) (a : ℤ) (z : ℤ → ℤ) (t : ℤ) :
    eval (mono b a) z t = a * z (t+b) := by
  induction b generalizing t with
  | zero => simp [mono,eval]
  | succ b ih => simp only [mono,eval,zero_mul,zero_add,ih,Nat.cast_succ]; congr 2; omega

theorem abs_eval_le (p : Row) (z : ℤ → ℤ) {B : ℤ} (h : ∀ s, |z s| ≤ B) (t : ℤ) :
    |eval p z t| ≤ l1 p * B := by
  induction p generalizing t with
  | nil => simp [eval,l1]
  | cons a p ih =>
    calc |eval (a::p) z t| ≤ |a*z t|+|eval p z (t+1)| := abs_add_le ..
         _ ≤ |a| * B+l1 p*B := add_le_add (by rw [abs_mul]; exact mul_le_mul_of_nonneg_left (h _) (abs_nonneg _)) (ih _)
         _ = _ := by simp [l1,add_mul]

theorem range_eval_from (p : Row) (z : ℤ → ℤ) (D t : ℤ) (h : ∀ s ≥ t, 0 ≤ z s ∧ z s ≤ D) :
    negMass p * D ≤ eval p z t ∧ eval p z t ≤ posMass p * D := by
  induction p generalizing t with
  | nil => simp [negMass,posMass,eval]
  | cons a p ih =>
    have H := ih (t+1) (fun s hs => h s (by omega))
    have h₀ := h t le_rfl
    have one : min a 0 * D ≤ a*z t ∧ a*z t ≤ max a 0 * D := by
      rcases le_total 0 a with ha | ha
      · rw [min_eq_right ha, max_eq_left ha,zero_mul]
        exact ⟨mul_nonneg ha h₀.1, mul_le_mul_of_nonneg_left h₀.2 ha⟩
      · rw [min_eq_left ha, max_eq_right ha,zero_mul]
        exact ⟨mul_le_mul_of_nonpos_left h₀.2 ha, mul_nonpos_of_nonpos_of_nonneg ha h₀.1⟩
    simp only [negMass,posMass,eval,add_mul]
    exact ⟨add_le_add one.1 H.1,add_le_add one.2 H.2⟩

/-- Bounding one time shift by a finite forcing filter with strict residual
contraction turns qualitative boundedness into a concrete uniform integer bound. -/
theorem uniform_bound (z : ℤ → ℤ) (f q : Row) (a : ℤ) (b : ℕ) (H C : ℤ)
    (bounded : BddAbove (Set.range fun t => |z t|)) (forced : ∀ t, |eval f z t| ≤ H)
    (gap : 0 < a - l1 (remainder (mono b a) q f)) (apos : 0 ≤ a)
    (safety : l1 q * H ≤ (a - l1 (remainder (mono b a) q f))*C) :
    ∀ t, |z t| ≤ C := by
  obtain ⟨k,hk⟩ := Int.csSup_mem (Set.range_nonempty fun t => |z t|) bounded
  have top (s : ℤ) : |z s| ≤ |z k| := (le_csSup bounded (Set.mem_range_self s)).trans_eq hk.symm
  let t := k - (b:ℤ)
  have eh := abs_eval_le (remainder (mono b a) q f) z top t
  have fh := abs_eval_le q (eval f z) forced t
  have id : a*z k = eval (remainder (mono b a) q f) z t + eval q (eval f z) t := by
    rw [eval_remainder,eval_mono,sub_add_cancel]; dsimp [t]; rw [sub_add_cancel]
  have hi : a*|z k| ≤ l1 (remainder (mono b a) q f)*|z k| + l1 q * H := by
    calc a*|z k| = |a*z k| := by rw [abs_mul,abs_of_nonneg apos]
         _ ≤ _ := by rw [id]; exact (abs_add_le ..).trans (add_le_add eh fh)
  have hc : (a-l1 (remainder (mono b a) q f))*|z k| ≤ (a-l1 (remainder (mono b a) q f))*C := by
    nlinarith
  exact fun s => (top s).trans (le_of_mul_le_mul_left hc gap)

/-- For bits of size D, finite forward filters certify each necessary signed
support bound. Bounds and coefficients are rational integers. -/
theorem support_interval (z : ℤ → ℤ) (g q f : Row) (D B t : ℤ)
    (bounded : ∀ s, |z s| ≤ B) (forced : ∀ s ≥ t, 0 ≤ eval f z s ∧ eval f z s ≤ D) :
    negMass q * D - l1 (remainder g q f)*B ≤ eval g z t ∧
    eval g z t ≤ posMass q * D + l1 (remainder g q f)*B := by
  have eh := abs_le.mp (abs_eval_le (remainder g q f) z bounded t)
  rw [eval_remainder] at eh
  have hh := range_eval_from q (eval f z) D t forced
  omega

#print axioms uniform_bound
#print axioms support_interval
end RauzyNonball.LowSources

