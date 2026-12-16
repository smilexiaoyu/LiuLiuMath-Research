import RauzyNonball.LowSourcesFIR

namespace RauzyNonball.LowSources

def window (z : ℤ → ℤ) (t : ℤ) : ℕ → Row
  | 0 => []
  | n+1 => z t :: window z (t+1) n

def dot : Row → Row → ℤ
  | a::p, b::q => a*b + dot p q
  | _, _ => 0

def maxAbs : Row → ℤ
  | [] => 0
  | a::p => max |a| (maxAbs p)

theorem maxAbs_nonneg (p : Row) : 0≤maxAbs p := by
  cases p with
  | nil => rfl
  | cons a p => exact (abs_nonneg _).trans (le_max_left ..)

theorem abs_le_maxAbs_of_mem {p : Row} {a : ℤ} (h : a∈p) : |a| ≤ maxAbs p := by
  induction p with
  | nil => simp at h
  | cons b p ih =>
    rcases List.mem_cons.mp h with rfl | h
    · exact le_max_left ..
    · exact (ih h).trans (le_max_right ..)

theorem window_length (z : ℤ → ℤ) (t : ℤ) (n : ℕ) : (window z t n).length=n := by
  induction n generalizing t with
  | zero => rfl
  | succ n ih => simp [window,ih]

theorem window_mem (z : ℤ → ℤ) (t : ℤ) (n i : ℕ) (hi : i<n) : z (t+i)∈window z t n := by
  induction n generalizing t i with
  | zero => omega
  | succ n ih => cases i with
    | zero => simp [window]
    | succ i => apply List.mem_cons_of_mem; convert ih (t+1) i (by omega) using 2 <;> push_cast <;> omega

theorem window_right (z : ℤ → ℤ) (t : ℤ) (n : ℕ) :
    window z t (n+1)=window z t n ++ [z (t+n)] := by
  induction n generalizing t with
  | zero => simp [window]
  | succ n ih =>
    change z t :: window z (t+1) (n+1) = z t :: (window z (t+1) n ++ [z (t+(n+1 : ℕ))])
    have e : t+((n+1 : ℕ):ℤ)=t+1+n := by push_cast; omega
    rw [ih,e]

theorem dot_window (z : ℤ → ℤ) (t : ℤ) (g : Row) :
    dot g (window z t g.length)=eval g z t := by
  induction g generalizing t with
  | nil => rfl
  | cons a g ih => simp [dot,window,eval,ih]

theorem eval_ones (z : ℤ → ℤ) (t : ℤ) (n : ℕ) :
    eval (List.replicate n 1) z t=(window z t n).sum := by
  induction n generalizing t with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ,window,eval,ih]

theorem eval_mask (n : ℕ) (z : ℤ → ℤ) (t : ℤ) :
    eval (mask n) z t = z t - (window z (t+1) n).sum := by
  rw [mask,eval,eval_scale,eval_ones]; ring

theorem abs_window_sum (z : ℤ → ℤ) (t : ℤ) (n : ℕ) (B : ℤ)
    (h : ∀ k, t≤k → k<t+n → |z k|≤B) : |(window z t n).sum| ≤ n*B := by
  induction n generalizing t with
  | zero => simp [window]
  | succ n ih =>
    have a := h t le_rfl (by push_cast; omega)
    have r := ih (t+1) (fun s hs hu => h s (by omega) (by push_cast at *; omega))
    simp only [window,List.sum_cons,Nat.cast_succ,add_mul,one_mul]
    exact (abs_add_le ..).trans (by omega)

/-- A bounded scalar lifting of a one-sided binary stream. The zero past only
pads the initial rational numerator to a two-sided forcing sequence. -/
structure ScalarStream (n : ℕ) (D : ℤ) (seed : Row) (w : ℕ → Bool) (z : ℤ → ℤ) : Prop where
  bounded : BddAbove (Set.range fun t => |z t|)
  past : ∀ t<0, z t=0
  initial : window z 0 n=seed
  forcing : ∀ t : ℕ, eval (mask n) z t = if w t then D else 0

def inputBound (n : ℕ) (D : ℤ) (seed : Row) : ℤ := max D (n*maxAbs seed)

theorem ScalarStream.forcing_le {n D seed w z} (h : ScalarStream n D seed w z) (hD : 0≤D) (t : ℤ) :
    |eval (mask n) z t| ≤ inputBound n D seed := by
  by_cases ht : 0≤t
  · obtain ⟨k,rfl⟩ := Int.eq_ofNat_of_zero_le ht
    rw [h.forcing]; cases w k <;> simp [inputBound,abs_of_nonneg hD,hD,max_def] <;> omega
  · have neg : t<0 := by omega
    have low (k : ℤ) (hu : k<n) : |z k| ≤ maxAbs seed := by
      by_cases hk : k<0
      · rw [h.past _ hk,abs_zero]; exact maxAbs_nonneg _
      · obtain ⟨k,rfl⟩ := Int.eq_ofNat_of_zero_le (by omega : 0≤k)
        apply abs_le_maxAbs_of_mem
        rw [←h.initial]
        simpa using window_mem z 0 n k (by exact_mod_cast hu)
    rw [eval_mask, h.past _ neg,zero_sub,abs_neg]
    exact (abs_window_sum z (t+1) n (maxAbs seed) (fun k _ hu => low k (by omega))).trans (le_max_right ..)

theorem ScalarStream.digit_range {n D seed w z} (h : ScalarStream n D seed w z) (hD : 0≤D) :
    ∀ s≥(0:ℤ), 0≤eval (mask n) z s ∧ eval (mask n) z s ≤ D := by
  intro s hs
  obtain ⟨k,rfl⟩ := Int.eq_ofNat_of_zero_le hs
  rw [h.forcing]; cases w k <;> simp [hD]

#print axioms ScalarStream.forcing_le
end RauzyNonball.LowSources
