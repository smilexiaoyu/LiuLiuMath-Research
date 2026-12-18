import RBTerminalBank

namespace RationalBase
namespace Base

theorem parent_add_right (b : Base) (d e n : Nat) :
    b.parent (d+e) n=b.parent e (b.parent d n) := by
  induction d generalizing n with
  | zero => simp [parent]
  | succ d ih =>
    rw [Nat.succ_add,parent,parent]
    exact ih (b.quotient n)

theorem parent_zero_persists (b : Base) {d D n : Nat} (hd : d≤D) (h : b.parent d n=0) :
    b.parent D n=0 := by
  obtain ⟨e,rfl⟩ := Nat.exists_eq_add_of_le hd
  rw [b.parent_add_right,h]
  exact b.parent_zero_of_ge (Nat.zero_le _)

/-- One finite depth and one positive comparison constant work for the
entire fixed collection of displacements, independently of the phase. -/
theorem common_terminal_bank (b : Base) (hc : Nat.Coprime b.p b.q)
    (J : Nat) :
    ∃ C : ℝ, 0<C ∧ ∃ D : Nat, 0<D ∧ ∀ (j : Fin J) (ω : UnitPhase), ∃ v : Nat,
      b.parent D 0=0 ∧ b.parent D (j.val+1)=0 ∧
        b.parent D v=0 ∧ b.parent D (v+(j.val+1))=0 ∧
        phaseLength (ω^(b.p-b.q))≤C*phaseLength (ω^(actualDifference b (j.val+1) v)) := by
  classical
  have each (j : Fin J) := terminating_same_shift_gain b hc (j.val+1) (Nat.succ_pos _)
  choose C hC D hD h using each
  let c := (∑ j : Fin J,C j)+1
  let d := (Finset.univ.sup D)+1
  have hc0 : 0<c := by
    unfold c
    have hsum : 0≤∑ j : Fin J,C j := Finset.sum_nonneg (fun j _ => le_of_lt (hC j))
    linarith
  refine ⟨c,hc0,d,Nat.succ_pos _,fun j ω => ?_⟩
  have hcj : C j≤c := by
    unfold c
    have hle : C j≤∑ k : Fin J,C k :=
      Finset.single_le_sum (f := C) (fun k _ => le_of_lt (hC k)) (Finset.mem_univ j)
    linarith
  have hdj : D j≤d := (Finset.le_sup (f := D) (Finset.mem_univ j)).trans (Nat.le_succ _)
  obtain ⟨v,h0,hk,hv,hvk,hg⟩ := h j ω
  refine ⟨v,b.parent_zero_persists hdj h0,b.parent_zero_persists hdj hk,
      b.parent_zero_persists hdj hv,b.parent_zero_persists hdj hvk,?_⟩
  exact hg.trans (mul_le_mul_of_nonneg_right hcj (norm_nonneg _))

#print axioms common_terminal_bank
end Base

noncomputable def phaseValueHom : UnitPhase →* ℂ where
  toFun := phaseValue
  map_one' := rfl
  map_mul' _ _ := rfl

theorem phaseValue_norm_one (g : UnitPhase) : ‖phaseValue g‖=1 := g.property

theorem phaseValue_normSq_one (g : UnitPhase) : Complex.normSq (phaseValue g)=1 := by
  rw [← Complex.sq_norm, phaseValue_norm_one, one_pow]

theorem phaseValue_distance_sq (g h : UnitPhase) :
    Complex.normSq (phaseValue g-phaseValue h)=phaseLength (g/h)^2 := by
  have hh : phaseValue (g/h)*phaseValue h=phaseValue g := by
    change phaseValueHom (g/h)*phaseValueHom h=phaseValueHom g
    rw [← map_mul,div_mul_cancel g h]
  rw [← Complex.sq_norm,show phaseValue g-phaseValue h=
    (phaseValue (g/h)-1)*phaseValue h by rw [sub_mul,hh,one_mul],
    norm_mul,phaseValue_norm_one,mul_one,norm_sub_rev]
  rfl

end RationalBase
