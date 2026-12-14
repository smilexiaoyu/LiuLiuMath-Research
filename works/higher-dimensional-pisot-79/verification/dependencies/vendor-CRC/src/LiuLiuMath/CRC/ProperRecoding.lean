import LiuLiuMath.CRC.RewrittenLengths
import LiuLiuMath.CRC.ReturnLanguage
import LiuLiuMath.CRC.Recurrence

/-! # Positive proper recoding with exact language and physical lengths -/
noncomputable section
set_option autoImplicit false
namespace LiuLiuMath.CRC.RealSubstitution
open Filter List
variable {A : Type} {S : RealSubstitution A} {a : A}
  {n : ℕ} {P : List A} {τ : S.Returns a → List (S.Returns a)}

lemma legal_image (cut : ∃ Q, blockWord S.σ n a = P ++ a :: Q)
    (eq : ∀ i, P ++ (τ i).flatMap decode = (decode i).flatMap (blockWord S.σ n) ++ P)
    {w : List (S.Returns a)} (h : Legal S.σ (w.flatMap decode ++ [a])) :
    Legal S.σ ((w.flatMap τ).flatMap decode ++ [a]) := by
  obtain ⟨Q,hQ⟩ := cut
  apply (h.expand n).subword
  refine ⟨P,Q,?_⟩
  rw [flatMap_append,flatMap_singleton,hQ,← append_assoc P,prefix_transfer eq]
  simp

theorem exact_returns [Finite A] (prim : Primitive S.σ)
    (cut : ∃ Q, blockWord S.σ n a = P ++ a :: Q)
    (eq : ∀ i, P ++ (τ i).flatMap decode = (decode i).flatMap (blockWord S.σ n) ++ P)
    (gr : Growing τ) (i : S.Returns a) (w : List (S.Returns a)) :
    Legal τ w ↔ Legal S.σ (w.flatMap decode ++ [a]) := by
  have all (m : ℕ) (j : S.Returns a) :
      Legal S.σ ((blockWord τ m j).flatMap decode ++ [a]) := by
    induction m with
    | zero =>
      rw [blockWord,flatMap_singleton]
      exact j.property.2
    | succ m ih =>
      rw [block_add,show blockWord τ 1 = τ by
        funext x
        simp [blockWord]]
      exact legal_image cut eq ih
  constructor
  · rintro ⟨m,j,l,r,e⟩
    exact (all m j).subword (decode_infix ⟨l,r,e.symm⟩)
  · intro h
    obtain ⟨N,hN⟩ := recurrence prim h
    obtain ⟨m,hm⟩ := (gr i N).exists
    have len (x : List (S.Returns a)) : x.length ≤ (x.flatMap decode).length := by
      induction x with
      | nil => simp
      | cons j x ih =>
        simp only [flatMap_cons,decode,length_append,length_cons]
        omega
    have inf := hN _ (all m i) ((hm.trans (len _)).trans (by simp))
    obtain ⟨l,r,e⟩ := parse_infix _ _ inf
    exact ⟨m,i,l,r,e.symm⟩

/-- Return substitution, without any input on the recoded alphabet.
A word of return symbols is legal exactly when its decoding with the
next marker appended is an original legal word. -/
theorem positive_proper_recoding [Finite A] (hρ : 1 < S.ρ) (prim : Primitive S.σ) (a : A) :
    Finite (S.Returns a) ∧ Nonempty (S.Returns a) ∧
    ∃ (R : RealSubstitution (S.Returns a)) (n : ℕ) (P : List A), 0 < n ∧
      R.ρ = S.ρ^n ∧ (∀ i, R.ℓ i = total S.ℓ (decode i)) ∧
      Primitive R.σ ∧ ProperEnds R.σ ∧ (∀ i j, j ∈ R.σ i) ∧
      (∃ Q, blockWord S.σ n a = P ++ a :: Q) ∧
      (∀ i, P ++ (R.σ i).flatMap decode = (decode i).flatMap (blockWord S.σ n) ++ P) ∧
      ∀ w, Legal R.σ w ↔ Legal S.σ (w.flatMap decode ++ [a]) := by
  obtain ⟨n,P,τ,hn,cut,hp,all,eq⟩ := rewrite_rule hρ prim a
  have hf := returns_finite prim a
  let R := returnSub eq
  obtain ⟨i,j,hij⟩ := hp
  have gr : Growing τ := (R.lengthAction i).growing (one_lt_pow₀ hρ hn.ne')
  refine ⟨hf,⟨i⟩,R,n,P,hn,rfl,fun _ => rfl,⟨1,?_⟩,⟨i,j,hij⟩,all,cut,eq,
    exact_returns prim cut eq gr i⟩
  intro b c
  change c ∈ blockWord τ 1 b
  simpa [blockWord] using all b c

end LiuLiuMath.CRC.RealSubstitution
