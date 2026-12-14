import LiuLiuMath.CRC.RecognizeCuts

/-! # Recognition at every level, independently of a choice of tower -/

set_option autoImplicit false
noncomputable section
namespace LiuLiuMath.CRC.Nine.Marker

open Recognize

variable {A : Type*} {σ : A → List A} {q : ℕ} (M : Marker σ q)
  {x y z : ℤ → A} {d e : ℤ}

include M

/-- Split the bottom digit off a proposed level-`n+1` decomposition.
The intermediate sequence need not be known to be legal. -/
lemma factor (n : ℕ) (h : Tiled (blockWord σ (n+1)) (q^(n+1)) x y d) :
    ∃ u : ℤ → A, Tiled σ q x u (d % q) ∧ Tiled (blockWord σ n) (q^n) u y (d / q) := by
  let u := assemble (block_length M.len n) (pow_pos M.positive_length n) (d / q) y
  have hu : Tiled (blockWord σ n) (q^n) u y (d / q) :=
    assemble_tiled (block_length M.len n) (pow_pos M.positive_length n) _ _
  have ht := assemble_tiled M.len M.positive_length (d % q) u
  have hk := ht.comp M.len hu
  have ew : (fun a => (blockWord σ n a).flatMap σ) = blockWord σ (n+1) := by
    funext a
    rw [block_add σ n 1 a, block_one]
  rw [ew, ← pow_succ', Int.emod_add_mul_ediv] at hk
  have he := hk.same_child h (block_length M.len _) (pow_pos M.positive_length _)
  exact ⟨u, by rw [← he]; exact ht, hu⟩

/-- Both the normalized phase and the entire sequence of parent labels are unique.
This applies in particular when one set of labels is obtained by projection. -/
theorem unique_level (n : ℕ)
    (h : Tiled (blockWord σ n) (q^n) x y d)
    (g : Tiled (blockWord σ n) (q^n) x z e)
    (hd : 0 ≤ d) (hd' : d < (q^n : ℕ)) (he : 0 ≤ e) (he' : e < (q^n : ℕ)) :
    d = e ∧ y = z := by
  induction n generalizing x y z d e with
  | zero =>
    simp only [pow_zero, Nat.cast_one] at hd' he'
    have heq : d = e := by omega
    rw [← heq] at g
    refine ⟨heq, h.same_parent g (block_length M.len 0) ?_⟩
    intro a b hab
    simpa [blockWord] using hab
  | succ n ih =>
    obtain ⟨u,hu,hy⟩ := M.factor n h
    obtain ⟨v,hv,hz⟩ := M.factor n g
    have hq : (0 : ℤ) < q := by exact_mod_cast M.positive_length
    obtain ⟨hr,huv⟩ := M.unique_parent hu hv (Int.emod_nonneg _ hq.ne')
      (Int.emod_lt_of_pos _ hq) (Int.emod_nonneg _ hq.ne') (Int.emod_lt_of_pos _ hq)
    rw [← huv] at hz
    rw [pow_succ, Nat.cast_mul] at hd' he'
    obtain ⟨hqeq,hyz⟩ := ih hy hz (Int.ediv_nonneg hd hq.le)
      (Int.ediv_lt_of_lt_mul hq hd') (Int.ediv_nonneg he hq.le)
      (Int.ediv_lt_of_lt_mul hq he')
    exact ⟨Int.ext_ediv_emod hqeq hr, hyz⟩

variable [TopologicalSpace A]

/-- A convenient criterion for comparing any proposed decomposition with a tower. -/
theorem align (D : Tower σ q) (a : X σ) (n : ℕ)
    (h : ∀ j : ℤ, Spells a.val (j * (q^n : ℕ) - d) (blockWord σ n (y j)))
    (hd : 0 ≤ d) (hd' : d < (q^n : ℕ)) :
    d = (Nine.pos (D.addr a) n : ℤ) ∧ y = (D.parent n a).val :=
  M.unique_level n h (D.tiles n a) hd hd' (Int.natCast_nonneg _)
    (by exact_mod_cast pos_lt (D.addr a) n)

theorem tower_align (D E : Tower σ q) (a : X σ) (n : ℕ) :
    Nine.pos (D.addr a) n = Nine.pos (E.addr a) n ∧ D.parent n a = E.parent n a := by
  obtain ⟨hp,hy⟩ := M.align E a n (y := (D.parent n a).val)
    (d := Nine.pos (D.addr a) n) (D.tiles n a) (Int.natCast_nonneg _)
    (by exact_mod_cast pos_lt (D.addr a) n)
  exact ⟨Int.ofNat_inj.mp hp, Subtype.ext hy⟩

theorem addr_eq (D E : Tower σ q) (a : X σ) : D.addr a = E.addr a :=
  funext fun i => digit_eq (M.tower_align D E a i).1 (M.tower_align D E a (i+1)).1

/-- The two data fields coincide, so the towers themselves agree. -/
theorem tower_eq (D E : Tower σ q) : D = E := by
  have ha : D.addr = E.addr := funext (M.addr_eq D E)
  have hp : D.parent = E.parent := funext fun n => funext fun a => (M.tower_align D E a n).2
  cases D
  cases E
  cases ha
  cases hp
  rfl

end LiuLiuMath.CRC.Nine.Marker

