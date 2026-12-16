import RauzyNonball.LowSourcesWindow

/-! A five-term integer filter bounds the entire infinite future, not a
finite sample.  Only the order-five seed is used. -/
namespace RauzyNonball.LowSources
set_option maxHeartbeats 1600000

private theorem peak {z : ℤ → ℤ} (h : BddAbove (Set.range fun s => |z s|)) (t : ℤ) :
    ∃ k : ℤ, t ≤ k ∧ ∀ s ≥ t, |z s| ≤ |z k| := by
  let f : Set.Ici t → ℤ := fun s => |z s.val|
  have : Nonempty (Set.Ici t) := ⟨⟨t, Set.mem_Ici.mpr le_rfl⟩⟩
  have b : BddAbove (Set.range f) := h.mono (by
    rintro _ ⟨s, rfl⟩
    exact ⟨s.val,rfl⟩)
  obtain ⟨k,hk⟩ := Int.csSup_mem (Set.range_nonempty f) b
  refine ⟨k.val,Set.mem_Ici.mp k.property,fun s hs => ?_⟩
  exact (le_csSup b (Set.mem_range_self (⟨s,Set.mem_Ici.mpr hs⟩ : Set.Ici t))).trans_eq hk.symm

private theorem envelope {w z} (h : ScalarStream 5 2 [21211,10789,5487,2791,1421] w z)
    {k M B : ℤ} (hk : 4 ≤ k) (past : |z (k-4)| ≤ M)
    (future : ∀ s ≥ k, |z s| ≤ B) :
    14 * |z k| ≤ 16 + M + 11 * B := by
  have g := range_eval_from [-1,-1,-2,-4,6] (eval (mask 5) z) 2 (k-4)
    (fun s hs => h.digit_range (by decide) s (by omega))
  have id : conv [-1,-1,-2,-4,6] (mask 5) = [-1,0,0,0,14,2,1,0,-2,-6] := by
    decide +kernel
  rw [← eval_conv, id] at g
  change (-8 : ℤ) * 2 ≤ eval [-1,0,0,0,14,2,1,0,-2,-6] z (k-4) ∧
    eval [-1,0,0,0,14,2,1,0,-2,-6] z (k-4) ≤ 6 * 2 at g
  have key : k-4+1+1+1+1 = k := by omega
  simp only [eval,key] at g
  have b0 := abs_le.mp past
  have b1 := abs_le.mp (future (k+1) (by omega))
  have b2 := abs_le.mp (future (k+1+1) (by omega))
  have b4 := abs_le.mp (future (k+1+1+1+1) (by omega))
  have b5 := abs_le.mp (future (k+1+1+1+1+1) (by omega))
  rw [show 14 * |z k| = |14 * z k| by rw [abs_mul]; rfl]
  exact abs_le.mpr (by constructor <;> omega)

/-- The signed residual after time 36 is at most nine in absolute value,
uniformly over every infinite bounded stream with the given seed. -/
theorem pentanacci_tail_bound {w z} (h : ScalarStream 5 2 [21211,10789,5487,2791,1421] w z) :
    ∀ t ≥ 36, |z t| ≤ 9 := by
  have init : ∀ t ≥ 0, |z t| ≤ 21211 := by
    obtain ⟨k,hk,p⟩ := peak h.bounded 0
    intro t ht
    apply (p t ht).trans
    by_cases h4 : 4 ≤ k
    · have key := envelope h h4 (p (k-4) (by omega)) (fun s hs => p s (by omega))
      omega
    · have a := h.initial
      simp only [window, List.cons.injEq] at a
      have hcases : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
      rcases hcases with rfl | rfl | rfl | rfl
      · rw [a.1]; decide
      · rw [show z 1 = 10789 from a.2.1]; decide
      · rw [show z 2 = 5487 from a.2.2.1]; decide
      · rw [show z 3 = 2791 from a.2.2.2.1]; decide
  have step (t m m' : ℤ) (ht : 0 ≤ t) (hnum : 16 + m < 3 * (m'+1))
      (prev : ∀ s ≥ t, |z s| ≤ m) : ∀ s ≥ t+4, |z s| ≤ m' := by
    obtain ⟨k,hk,p⟩ := peak h.bounded (t+4)
    have key := envelope h (k := k) (by omega) (prev (k-4) (by omega))
      (fun s hs => p s (by omega))
    exact fun s hs => (p s hs).trans (by omega)
  have a := step 0 21211 7075 (by decide) (by decide) init
  have b := step 4 7075 2363 (by decide) (by decide) a
  have c := step 8 2363 793 (by decide) (by decide) b
  have d := step 12 793 269 (by decide) (by decide) c
  have e := step 16 269 95 (by decide) (by decide) d
  have f := step 20 95 37 (by decide) (by decide) e
  have g := step 24 37 17 (by decide) (by decide) f
  have i := step 28 17 11 (by decide) (by decide) g
  exact step 32 11 9 (by decide) (by decide) i

#print axioms pentanacci_tail_bound
end RauzyNonball.LowSources

