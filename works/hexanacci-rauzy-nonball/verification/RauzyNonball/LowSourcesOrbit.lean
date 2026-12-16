import RauzyNonball.LowSourcesCertificates
import RauzyNonball.LowSourcesModel

namespace RauzyNonball.LowSources
open Sources

/-- The run counter is exactly the length of the final one-run in the prefix. -/
theorem run_le_time (w : ℕ→Bool) (t : ℕ) : run w t≤t := by
  induction t with
  | zero => rfl
  | succ t ih => cases h : w t <;> simp [run,h] <;> omega

theorem ones_in_run (w : ℕ→Bool) (t i : ℕ) (hi : i < t) (hl : t - run w t ≤ i) : w i=true := by
  induction t generalizing i with
  | zero => omega
  | succ t ih =>
    cases hb : w t with
    | false => simp [run,hb] at hl; omega
    | true =>
      by_cases he : i=t
      · simpa [he] using hb
      · apply ih i (by omega)
        simpa [run,hb] using hl

theorem legal_run {n : ℕ} {w : ℕ→Bool} (hl : Legal n w) (t : ℕ) : run w t<n := by
  by_contra! h
  have l := run_le_time w t
  obtain ⟨i,hi⟩ := hl (t-n)
  have h' := ones_in_run w t (t-n+i.val) (by omega) (by omega)
  rw [hi] at h'; contradiction

theorem legal_of_run {n : ℕ} {w : ℕ→Bool} (bounds : ∀ t,run w t<n) : Legal n w := by
  intro k; by_contra! hall
  have H (j : ℕ) (hj : j≤n) : j≤run w (k+j) := by
    induction j with
    | zero => omega
    | succ j ih =>
      have h := ih (by omega)
      have bit : w (k+j)=true := by specialize hall (⟨j,by omega⟩ : Fin n); simpa using hall
      simpa [Nat.add_assoc,run,bit] using Nat.succ_le_succ h
  exact (Nat.not_le_of_lt (bounds (k+n))) (H n le_rfl)

def padded (s : ℕ → ℤ) (t : ℤ) : ℤ := if t<0 then 0 else s t.toNat

@[simp] theorem padded_nat (s : ℕ→ℤ) (t : ℕ) : padded s t=s t := by simp [padded]

theorem window_ofFn (z : ℤ→ℤ) (t : ℤ) (n : ℕ) :
    window z t n = List.ofFn (fun i : Fin n => z (t+i.val)) := by
  induction n generalizing t with
  | zero => simp [window]
  | succ n ih =>
    rw [window,List.ofFn_succ,ih]
    simp only [Fin.val_zero,Nat.cast_zero,add_zero,List.cons.injEq,true_and]
    congr 1; funext i; congr 1; simp; ring

theorem orbit_window {p : ℕ} (v : ℕ→Fin (p+1)→ℤ) (δ : ℕ→ℤ)
    (step : ∀t, v (t+1)=carryStep (v t) (δ t)) (t : ℕ) :
    window (padded fun k => v k 0) t (p+1) = List.ofFn (v t) := by
  rw [window_ofFn]; congr 1; funext i
  rw [← Nat.cast_add,padded_nat]
  exact (future_head v δ step t i.val i.isLt).symm

/-- Every uniformly bounded inverse-companion numerator orbit is the scalar
stream required by the exact rejection theorem. -/
theorem scalar_of_orbit {p : ℕ} (D : ℤ) (w : ℕ→Bool) (v : ℕ→Fin (p+1)→ℤ)
    (step : ∀t, v (t+1)=carryStep (v t) (-(if w t then D else 0)))
    (bounded : ∃C:ℤ, 0≤C ∧ ∀t, |v t 0|≤C) :
    ScalarStream (p+1) D (List.ofFn (v 0)) w (padded fun k => v k 0) := by
  obtain ⟨C,hC,hv⟩ := bounded
  refine ⟨⟨C,?_⟩,fun t ht => by simp [padded,ht],orbit_window v _ step 0,?_⟩
  · rintro _ ⟨t,rfl⟩
    by_cases ht : t<0
    · simpa [padded,ht] using hC
    · simpa [padded,ht] using hv t.toNat
  · intro t
    rw [eval_mask]
    have htime : (t : ℤ) + 1 = ((t+1 : ℕ) : ℤ) := by simp
    rw [htime,orbit_window v _ step,padded_nat,List.sum_ofFn,step t,sum_carryStep]
    ring

#print axioms scalar_of_orbit
#print axioms legal_run
end RauzyNonball.LowSources
