import LiuLiuMath.CRC.RecognizeLevels
import LiuLiuMath.CRC.RecognizeParent
import LiuLiuMath.CRC.RecognizeOnto

/-! # A tower from the shared marker data

The compact coding map is one-to-one by recognition, and every point has a
preimage. Iterating the continuous inverse gives the parent maps and their
successive digits. Uniqueness at each level gives the integer shift law.
-/

set_option autoImplicit false
noncomputable section
namespace LiuLiuMath.CRC.Nine.Marker

open Recognize

variable {A : Type*} {σ : A → List A} {q : ℕ} (M : Marker σ q)

include M in
lemma large : 1 < q := by have := M.big; omega

include M in
/-- Positivity already implies finiteness of the alphabet. -/
theorem finite : Finite A := by
  rcases isEmpty_or_nonempty A with h | h
  · infer_instance
  · obtain ⟨a⟩ := h
    exact Set.finite_univ_iff.mp ((σ a).finite_toSet.subset fun b _ => M.pos a b)

lemma code_injective : Function.Injective (code M.len M.large) := by
  intro p r he
  have h := code_tiled M.len M.large p
  rw [he] at h
  obtain ⟨hd,hy⟩ := M.unique_parent h (code_tiled M.len M.large r)
    (Int.natCast_nonneg _) (by exact_mod_cast p.1.isLt)
    (Int.natCast_nonneg _) (by exact_mod_cast r.1.isLt)
  exact Prod.ext (Fin.ext (Int.ofNat_inj.mp hd)) (Subtype.ext hy)

variable [TopologicalSpace A] [DiscreteTopology A]

/-- Recover the phase and a legal parent from a point, simultaneously. -/
def decode (x : X σ) : Fin q × X σ :=
  let _ := M.finite
  (code_exists M.len M.large M.pos x).choose

lemma decode_spec (x : X σ) : code M.len M.large (M.decode x) = x.val := by
  let _ := M.finite
  exact (code_exists M.len M.large M.pos x).choose_spec

lemma decode_tiled (x : X σ) : Tiled σ q x.val (M.decode x).2.val (M.decode x).1.val := by
  have h := code_tiled M.len M.large (M.decode x)
  rwa [M.decode_spec] at h

theorem continuous_decode : Continuous M.decode := by
  let _ := M.finite
  let _ := compact_shift σ
  have emb := (continuous_code M.len M.large).isClosedEmbedding M.code_injective
  apply emb.isEmbedding.continuous_iff.mpr
  rw [show code M.len M.large ∘ M.decode = Subtype.val from funext M.decode_spec]
  exact continuous_subtype_val

/-- Iterate the one-step parent operation, retaining the point itself at level zero. -/
def parents (n : ℕ) : X σ → X σ := (fun x => (M.decode x).2)^[n]

lemma parents_succ (n : ℕ) (x : X σ) :
    M.parents (n+1) x = (M.decode (M.parents n x)).2 :=
  Function.iterate_succ_apply' _ n x

theorem continuous_parents (n : ℕ) : Continuous (M.parents n) :=
  M.continuous_decode.snd.iterate n

/-- Digits are read from successive parents, in order of increasing significance. -/
def address (x : X σ) : Addr q := fun n => (M.decode (M.parents n x)).1

theorem continuous_address : Continuous M.address :=
  continuous_pi fun n => M.continuous_decode.fst.comp (M.continuous_parents n)

theorem tiled (x : X σ) (n : ℕ) :
    Tiled (blockWord σ n) (q^n) x.val (M.parents n x).val (Nine.pos (M.address x) n) := by
  induction n with
  | zero =>
    change Tiled (blockWord σ 0) (q^0) x.val x.val (↑(0 : ℕ))
    intro j i hi
    simp only [blockWord, List.length_singleton] at hi
    obtain rfl : i = 0 := by omega
    simp [blockWord]
  | succ n ih =>
    have g : Tiled σ q (M.parents n x).val (M.parents (n+1) x).val (M.address x n).val := by
      rw [M.parents_succ]
      exact M.decode_tiled _
    rw [Nine.pos, pow_succ, Nat.cast_add, Nat.cast_mul]
    exact ih.comp (block_length M.len n) g

/-- The quotient gives the shift of the parent. The remainder gives the new
address prefix, also for negative translations. -/
theorem translate (t : ℤ) (x : X σ) (n : ℕ) :
    (Nine.pos (M.address (shift t x)) n : ℤ) =
      (Nine.pos (M.address x) n + t) % (q^n : ℕ) ∧
    M.parents n (shift t x) =
      shift ((Nine.pos (M.address x) n + t) / (q^n : ℕ)) (M.parents n x) := by
  let s := (Nine.pos (M.address x) n : ℤ) + t
  have hq : (0 : ℤ) < (q^n : ℕ) := by exact_mod_cast pow_pos M.positive_length n
  have h := (M.tiled x n).translate t (s / (q^n : ℕ))
    (e := s % (q^n : ℕ)) (Int.ediv_mul_add_emod s _).symm
  obtain ⟨hd,hy⟩ := M.unique_level n (M.tiled (shift t x) n) h
    (Int.natCast_nonneg _) (by exact_mod_cast pos_lt (M.address (shift t x)) n)
    (Int.emod_nonneg _ hq.ne') (Int.emod_lt_of_pos _ hq)
  exact ⟨hd, Subtype.ext hy⟩

theorem address_onto [Nonempty A] : Function.Surjective M.address := by
  let _ := M.finite
  obtain ⟨x⟩ := point_exists M.len M.large M.pos
  exact onto_of_step x M.address M.continuous_address (fun t y n => (M.translate t y n).1)

/-- The tower of a marked substitution on a nonempty discrete alphabet. -/
def tower [Nonempty A] : Tower σ q where
  large := M.large
  len := M.len
  addr := M.address
  cont := M.continuous_address
  onto := M.address_onto
  step t x n := (M.translate t x n).1
  parent := M.parents
  tiles n x := M.tiled x n

include M in
theorem exists_tower [Nonempty A] : Nonempty (Tower σ q) := ⟨M.tower⟩

include M in
theorem existsUnique_tower [Nonempty A] : ∃! _ : Tower σ q, True :=
  ⟨M.tower, trivial, fun D _ => M.tower_eq D M.tower⟩

end LiuLiuMath.CRC.Nine.Marker

