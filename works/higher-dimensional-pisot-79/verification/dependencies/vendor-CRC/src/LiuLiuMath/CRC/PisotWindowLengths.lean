import LiuLiuMath.CRC.Degree
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic

/-!
# Normalizing lengths in the expansion field

A real additive eigenfunctional is proportional to physical length.
Indeed, subtract it from the maximal multiple of length on letters.
The nonnegative difference vanishes on a whole primitive block.
Applying this to a linear functional over the expansion field shows
that all lengths divided by the length of the distinguished unit
belong to that field.
-/
set_option autoImplicit false
noncomputable section
namespace LiuLiuMath.CRC.Tiles
open IntermediateField Polynomial

variable {L T A : Type*} [AddCommGroup L] [AddAction L T] (S : Tiles L T A)

private lemma zero_on_word (d : L →+ ℝ) (hd : ∀ j, 0 ≤ d (S.ℓ j))
    (w : List A) (hw : d (total S.ℓ w) = 0) (j : A) (hj : j ∈ w) : d (S.ℓ j) = 0 := by
  have hn (u : List A) : 0 ≤ d (total S.ℓ u) := by
    induction u with
    | nil => simp [total]
    | cons a u ih => rw [total,map_add]; exact add_nonneg (hd a) ih
  induction w with
  | nil => simp at hj
  | cons a w ih =>
    rw [total,map_add] at hw
    rcases List.mem_cons.mp hj with rfl | h
    · exact le_antisymm (by linarith [hn w]) (hd _)
    · exact ih (by linarith [hn w, hd a]) h

variable [Finite A]

/-- Simplicity of the expansion eigenspace on real additive weights. -/
theorem length_eigen_unique (prim : Primitive S.σ) (g : L →+ ℝ)
    (hg : ∀ v, g (S.B v) = S.ρ * g v) :
    ∃ k : ℝ, ∀ v, g v = k * S.D.len v := by
  classical
  have letters : ∃ k : ℝ, ∀ i, g (S.ℓ i) = k * S.D.len (S.ℓ i) := by
    by_cases ha : Nonempty A
    · let _ := Fintype.ofFinite A
      let ratio i := g (S.ℓ i) / S.D.len (S.ℓ i)
      obtain ⟨i,_,hi⟩ := Finset.univ.exists_max_image ratio Finset.univ_nonempty
      let k := ratio i
      let d : L →+ ℝ := AddMonoidHom.mk' (fun v => k * S.D.len v - g v) (by
        intro x y
        rw [map_add,map_add,mul_add,add_sub_add_comm])
      have hd (j : A) : 0 ≤ d (S.ℓ j) :=
        sub_nonneg.mpr ((div_le_iff₀ (S.pos j)).mp (hi j (Finset.mem_univ _)))
      have hi0 : d (S.ℓ i) = 0 :=
        sub_eq_zero.mpr (div_mul_cancel₀ _ (S.pos i).ne')
      have hiter (n : ℕ) : d (itHom S.B n (S.ℓ i)) = 0 := by
        induction n with
        | zero => exact hi0
        | succ n ih =>
          have step (x : L) : d (S.B x) = S.ρ * d x := by
            change k * S.D.len (S.B x) - g (S.B x) = S.ρ * (k * S.D.len x - g x)
            rw [S.scale,hg,mul_sub,mul_left_comm k]
          rw [it_succ,step,ih,mul_zero]
      obtain ⟨n,hn⟩ := prim
      have he : total S.ℓ (blockWord S.σ n i) = itHom S.B n (S.ℓ i) :=
        (S.block n).lengths i
      refine ⟨k,fun j => Eq.symm (sub_eq_zero.mp ?_)⟩
      exact S.zero_on_word d hd _ (he.symm ▸ hiter n) j (hn i j)
    · exact ⟨0,fun i => (ha ⟨i⟩).elim⟩
  obtain ⟨k,hk⟩ := letters
  refine ⟨k,fun v => ?_⟩
  have hv : v ∈ AddSubgroup.closure (Set.range S.ℓ) := S.gen.symm ▸ AddSubgroup.mem_top _
  induction hv using AddSubgroup.closure_induction with
  | mem x hx => obtain ⟨i,rfl⟩ := hx; exact hk i
  | zero => rw [map_zero,map_zero,mul_zero]
  | add x y _ _ hx hy => rw [map_add,map_add,hx,hy,mul_add]
  | neg x _ hx => rw [map_neg,map_neg,hx,mul_neg]

/-- The absolute scale of the axis need not be algebraic. -/
theorem normalized_length_mem (prim : Primitive S.σ) (v : L) :
    S.D.len v / S.D.len S.D.unit ∈ ℚ⟮S.ρ⟯ := by
  let E := ℚ⟮S.ρ⟯
  let α : E := ⟨S.ρ, mem_adjoin_simple_self ℚ S.ρ⟩
  obtain ⟨p,hp⟩ := Module.Projective.exists_dual_eq_one E S.D.pos.ne'
  let g : L →+ ℝ := E.val.toAddMonoidHom.comp (p.toAddMonoidHom.comp S.D.len)
  have hg (x : L) : g (S.B x) = S.ρ * g x := by
    change (p (S.D.len (S.B x)) : ℝ) = S.ρ * (p (S.D.len x) : ℝ)
    rw [S.scale,show S.ρ * S.D.len x = α • S.D.len x from rfl,map_smul]
    rfl
  obtain ⟨k,hk⟩ := S.length_eigen_unique prim g hg
  have hu : k * S.D.len S.D.unit = 1 := by
    rw [← hk]
    change (p (S.D.len S.D.unit) : ℝ) = 1
    rw [hp]
    rfl
  have he : S.D.len v / S.D.len S.D.unit = g v := by
    rw [hk,div_eq_iff S.D.pos.ne',mul_right_comm,hu,one_mul]
  rw [he]
  exact (p (S.D.len v)).property

/-- Integrality follows from the integral endomorphism of the length lattice. -/
theorem expansion_integral : IsIntegral ℤ S.ρ := by
  let : LinearOrder L := LinearOrder.lift' S.D.len S.D.faithful
  let : IsOrderedAddMonoid L :=
    Function.Injective.isOrderedAddMonoid S.D.len (map_add _) (fun {_ _} => Iff.rfl)
  let : Module.Finite ℤ L := Module.Finite.of_surjective _ (length_onto S.ℓ S.gen)
  let f := S.B.toIntLinearMap
  refine ⟨f.charpoly,f.charpoly_monic,?_⟩
  have h := S.evaluate_length f.charpoly S.D.unit
  change S.D.len ((aeval f f.charpoly) S.D.unit) = _ at h
  rw [LinearMap.aeval_self_charpoly,LinearMap.zero_apply,map_zero] at h
  exact (mul_eq_zero.mp h.symm).resolve_right S.D.pos.ne'

end LiuLiuMath.CRC.Tiles
