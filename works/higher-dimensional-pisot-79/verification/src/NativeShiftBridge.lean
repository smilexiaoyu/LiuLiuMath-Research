/-
Copyright (c) 2026 Chunqing Liu, Chuyu Liu. All rights reserved.
Released under Apache 2.0 license.

Comparison of two definitions of the full legal bilateral subshift.
Both spaces contain exactly the sequences whose finite words occur in an
actual substituted letter. No recognizability or spectral assumption is used.
-/
import LiuLiuMath.CRC.SuspensionWindows
import PaperLib.Dynamics.SymbolicDynamics.CompactSubstitution

noncomputable section
set_option autoImplicit false

namespace LiuLiuMath.Pisot79.NativeBridge

open LiuLiuMath.CRC
open LiuLiuMath.CRC.Suspension
open SymbolicDynamics.FullShift
open Set

variable {A : Type*} (σ : A → List A)

theorem blockWord_eq_substIter (n : ℕ) (a : A) :
    blockWord σ n a = substIter σ n a := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih =>
    calc
      blockWord σ (n + 1) a = (σ a).flatMap (blockWord σ n) := rfl
      _ = (σ a).flatMap (substIter σ n) :=
        congrArg (List.flatMap · (σ a)) (funext ih)
      _ = substIter σ (1 + n) a := by rw [substIter_add, substIter_one]
      _ = substIter σ (n + 1) a := by rw [Nat.add_comm 1 n]

theorem legal_iff_infix_iterate (w : List A) :
    Legal σ w ↔ ∃ n a, w <:+: substIter σ n a := by
  constructor
  · rintro ⟨n, a, u, v, h⟩
    refine ⟨n, a, u, v, ?_⟩
    simpa only [← blockWord_eq_substIter] using h.symm
  · rintro ⟨n, a, u, v, h⟩
    exact ⟨n, a, u, v, (blockWord_eq_substIter σ n a).trans h.symm⟩

theorem spells_biSlice (x : ℤ → A) (i : ℤ) (n : ℕ) :
    Spells x i (InfiniteWord.biSlice x i n) := by
  intro j hj
  simp only [InfiniteWord.biSlice, List.length_ofFn] at hj
  simp [InfiniteWord.biSlice]

theorem biSlice_eq_of_spells (x : ℤ → A) (i : ℤ) (w : List A)
    (h : Spells x i w) : InfiniteWord.biSlice x i w.length = w := by
  apply List.ext_getElem
  · simp [InfiniteWord.biSlice]
  · intro j hj hj'
    simpa [InfiniteWord.biSlice] using h j hj'

variable [TopologicalSpace A] [DiscreteTopology A]

theorem legal_iff_mem_substLanguage (w : List A) :
    Legal σ w ↔ w ∈ substLanguage σ := by
  rw [substLanguage_def, closure_discrete]
  exact legal_iff_infix_iterate σ w

theorem sequence_legal_iff (x : ℤ → A) :
    (∀ k w, Spells x k w → Legal σ w) ↔
      x ∈ substSubshift σ continuous_of_discreteTopology := by
  constructor
  · intro hx k n
    exact (legal_iff_mem_substLanguage σ _).mp (hx k _ (spells_biSlice x k n))
  · intro hx k w hw
    apply (legal_iff_mem_substLanguage σ w).mpr
    simpa only [biSlice_eq_of_spells x k w hw] using hx k w.length

/-- Identity on configurations, between two independent full-language models. -/
def legalSubshiftEquiv :
    CRC.Subshift σ ≃ substSubshift σ continuous_of_discreteTopology where
  toFun x := ⟨x.val, (sequence_legal_iff σ x.val).mp x.property⟩
  invFun x := ⟨x.val, (sequence_legal_iff σ x.val).mpr x.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

def legalSubshiftHomeomorph :
    CRC.Subshift σ ≃ₜ substSubshift σ continuous_of_discreteTopology where
  toEquiv := legalSubshiftEquiv σ
  continuous_toFun := continuous_induced_dom.subtype_mk _
  continuous_invFun := continuous_induced_rng.mpr continuous_subtype_val

@[simp] theorem legalSubshiftHomeomorph_val (x : CRC.Subshift σ) :
    (legalSubshiftHomeomorph σ x).val = x.val := rfl

theorem legalSubshiftHomeomorph_shift (x : CRC.Subshift σ) :
    legalSubshiftHomeomorph σ ((symbolic σ).shift x) =
      (substSubshift σ continuous_of_discreteTopology).restrictShift
        (1 : ℤ) (legalSubshiftHomeomorph σ x) := by
  apply Subtype.ext
  funext j
  change x.val (j + 1) = x.val (1 + j)
  exact congrArg x.val (add_comm j 1)

theorem primitive_of_native (h : Primitive σ) : IsPrimitiveSubstitution σ := by
  rintro U hU ⟨b, hb⟩
  obtain ⟨n, hn⟩ := h
  exact ⟨n, fun a => ⟨b, hb, by simpa only [← blockWord_eq_substIter] using hn a b⟩⟩

#print axioms legalSubshiftHomeomorph
#print axioms legalSubshiftHomeomorph_shift
#print axioms primitive_of_native

end LiuLiuMath.Pisot79.NativeBridge
