import RBWordLanguage

namespace RationalBase

def offsetOccurs {A : Type*} (x : Nat→A) {k : Nat} (h : Fin k→Nat) (t : Fin k→A) (n : Nat) : Prop :=
  ∀ i,x (n+h i)=t i

noncomputable def offsetCount {A : Type*} (x : Nat→A) {k : Nat} (h : Fin k→Nat) (t : Fin k→A)
    (X L : Nat) : Nat := by
  classical
  exact ((Finset.range L).filter (fun j=>offsetOccurs x h t (X+j))).card

noncomputable def normOffsetCount {A : Type*} (x : Nat→A) {k : Nat} (h : Fin k→Nat) (t : Fin k→A)
    (X N : Nat) : ℝ := ((N+1:Nat):ℝ)⁻¹*(offsetCount x h t X (N+1):ℝ)

def HasUniformOffsetFrequencies {A : Type*} (x : Nat→A) : Prop :=
  ∀ (k : Nat) (h : Fin k→Nat) (t : Fin k→A), ∃ f : ℝ, (∀ ε : ℝ,0<ε →
    ∃ B : Nat,∀ X N : Nat,B≤N → |normOffsetCount x h t X N-f|<ε) ∧
      ((∃ n,offsetOccurs x h t n)→0<f)

theorem HasUniformOffsetFrequencies.recurrent {A : Type*} {x : Nat→A}
    (hx : HasUniformOffsetFrequencies x) (k : Nat) (w : Fin k→A) (hw : ∃ b, occursAtNat x w b) :
    ∃ L : Nat,∀ b : Nat,∃ j<L, occursAtNat x w (b+j) := by
  classical
  obtain ⟨f,hf,hpos⟩ := hx k Fin.val w
  have hp : 0<f := hpos hw
  obtain ⟨N,hN⟩ := hf (f/2) (by linarith)
  refine ⟨N+1,fun X=>?_⟩
  have he := (abs_lt.mp (hN X N le_rfl)).1
  have h0 : 0<normOffsetCount x Fin.val w X N := by linarith only [he,hp]
  have h1 : 0<offsetCount x Fin.val w X (N+1) := by
    have h' : 0<(offsetCount x Fin.val w X (N+1):ℝ) := by
      by_contra! hle
      exact (not_le_of_gt h0) (mul_nonpos_of_nonneg_of_nonpos (by positivity) hle)
    exact_mod_cast h'
  unfold offsetCount at h1
  obtain ⟨j,hj⟩ := Finset.card_pos.mp h1
  exact ⟨j,Finset.mem_range.mp (Finset.mem_filter.mp hj).1,(Finset.mem_filter.mp hj).2⟩

#print axioms HasUniformOffsetFrequencies.recurrent
end RationalBase
