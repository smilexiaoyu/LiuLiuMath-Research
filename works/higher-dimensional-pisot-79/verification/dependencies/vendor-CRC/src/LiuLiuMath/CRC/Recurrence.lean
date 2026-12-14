import LiuLiuMath.CRC.ReturnAlphabet

/-! # A uniform recurrence bound for every legal word -/
noncomputable section
set_option autoImplicit false
namespace LiuLiuMath.CRC.RealSubstitution
open Set Filter List
variable {A : Type} {S : RealSubstitution A}

theorem recurrence [Finite A] (prim : Primitive S.σ) {w : List A} (h : Legal S.σ w) :
    ∃ N, ∀ r, Legal S.σ r → N ≤ r.length → w <:+: r := by
  obtain ⟨k,hk⟩ := (all_long prim h).exists
  obtain ⟨M,hM⟩ := Finite.bddAbove_range (fun i => (blockWord S.σ k i).length)
  refine ⟨M+M+1,?_⟩
  intro r hr hl
  by_contra ha
  obtain ⟨n,hn,hw⟩ := ((eventually_ge_atTop k).and (all_long prim hr)).exists
  obtain ⟨p,rfl⟩ := Nat.exists_eq_add_of_le hn
  obtain ⟨_,a,_,_,_⟩ := h
  have e := hw a
  rw [add_comm,block_add] at e
  exact (Nat.not_succ_le_self (M+M)) (hl.trans (short_avoid hk
    (fun i => hM (mem_range_self i)) _ _ ha e))

end LiuLiuMath.CRC.RealSubstitution
