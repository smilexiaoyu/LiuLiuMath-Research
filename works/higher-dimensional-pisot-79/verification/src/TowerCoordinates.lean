/-
Copyright (c) 2026 Chunqing Liu, Chuyu Liu. All rights reserved.
Released under Apache 2.0 license.

The phase and parent maps below are extracted from a proved homeomorphism
of the true symbolic transversal, rather than postulated as tower data.
-/
import FinitePhysicalTower
import VariableTowerCohomology

noncomputable section
set_option autoImplicit false

open LiuLiuMath.CRC LiuLiuMath.CRC.Suspension
open LiuLiuMath.CRC.RealSubstitution
open LiuLiuMath.CRC.RealSubstitution.VFlow
open Set Function Topology

namespace Pisot79.CechBridge.PhysicalTower

variable {A : Type} [TopologicalSpace A] [DiscreteTopology A] [Finite A]
  {S : RealSubstitution A} {v : Flow ℝ S.hull}
  (hv : S.Physical v) (P : S.Dilation v) (hP : Function.Bijective P.f)

def decode (n : ℕ) (x : Subshift S.σ) : Tower (S := S) n :=
  (towerHomeomorph hv P hP n).symm x

def phase (n : ℕ) (x : Subshift S.σ) : ℕ := (decode hv P hP n x).2.1.val

def parent (n : ℕ) (x : Subshift S.σ) : A := (decode hv P hP n x).1

def ancestor (n : ℕ) (x : Subshift S.σ) : Subshift S.σ :=
  (decode hv P hP n x).2.2.val

theorem ancestor_parent (n : ℕ) (x : Subshift S.σ) :
    (ancestor hv P hP n x).val 0 = parent hv P hP n x :=
  (decode hv P hP n x).2.2.property

theorem phase_lt (n : ℕ) (x : Subshift S.σ) :
    phase hv P hP n x < (blockWord S.σ n (parent hv P hP n x)).length :=
  (decode hv P hP n x).2.1.isLt

theorem decode_map (n : ℕ) (z : Tower (S := S) n) :
    decode hv P hP n (towerMap hv P n z) = z :=
  (towerHomeomorph hv P hP n).symm_apply_apply z

theorem map_decode (n : ℕ) (x : Subshift S.σ) :
    towerMap hv P n (decode hv P hP n x) = x :=
  (towerHomeomorph hv P hP n).apply_symm_apply x

theorem phase_local (n : ℕ) : IsLocallyConstant (phase hv P hP n) := by
  apply (IsLocallyConstant.iff_continuous _).mpr
  have hc : Continuous (fun z : Tower (S := S) n => z.2.1.val) := by
    apply continuous_sigma_iff.mpr
    intro a
    apply continuous_sigma_iff.mpr
    intro i
    change Continuous (fun _ : ParentCylinder (S := S) a => (i.val : ℕ))
    exact continuous_const
  exact hc.comp (towerHomeomorph hv P hP n).symm.continuous

theorem parent_local (n : ℕ) : IsLocallyConstant (parent hv P hP n) := by
  apply (IsLocallyConstant.iff_continuous _).mpr
  have hc : Continuous (fun z : Tower (S := S) n => z.1) := by
    apply continuous_sigma_iff.mpr
    intro a
    exact continuous_const
  exact hc.comp (towerHomeomorph hv P hP n).symm.continuous

theorem phase_image (n : ℕ) (x : Subshift S.σ) (i : ℕ)
    (hi : i < (blockWord S.σ n (x.val 0)).length) :
    phase hv P hP n ((symbolic S.σ).shift^[i] (symbolicInflation hv P n x)) = i := by
  exact congrArg (fun z : Tower (S := S) n => z.2.1.val)
    (decode_map hv P hP n ⟨x.val 0, ⟨i, hi⟩, ⟨x, rfl⟩⟩)

theorem parent_image (n : ℕ) (x : Subshift S.σ) (i : ℕ)
    (hi : i < (blockWord S.σ n (x.val 0)).length) :
    parent hv P hP n ((symbolic S.σ).shift^[i] (symbolicInflation hv P n x)) = x.val 0 := by
  exact congrArg (fun z : Tower (S := S) n => z.1)
    (decode_map hv P hP n ⟨x.val 0, ⟨i, hi⟩, ⟨x, rfl⟩⟩)

theorem block_length_pos (n : ℕ) (a : A) : 0 < (blockWord S.σ n a).length := by
  obtain ⟨b, w, he⟩ := List.exists_cons_of_ne_nil (block_nonempty n a)
  rw [he]
  simp

@[simp] theorem phase_inflation (n : ℕ) (x : Subshift S.σ) :
    phase hv P hP n (symbolicInflation hv P n x) = 0 :=
  phase_image hv P hP n x 0 (block_length_pos n (x.val 0))

@[simp] theorem parent_inflation (n : ℕ) (x : Subshift S.σ) :
    parent hv P hP n (symbolicInflation hv P n x) = x.val 0 :=
  parent_image hv P hP n x 0 (block_length_pos n (x.val 0))

theorem step_inside (n : ℕ) (z : Subshift S.σ)
    (hi : phase hv P hP n z + 1 < (blockWord S.σ n (parent hv P hP n z)).length) :
    phase hv P hP n ((symbolic S.σ).shift z) = phase hv P hP n z + 1 := by
  obtain ⟨x, i, hix, rfl, _⟩ := centered_desubstitution hv P hP n z
  rw [phase_image hv P hP n x i hix, parent_image hv P hP n x i hix] at hi
  rw [phase_image hv P hP n x i hix,
    ← Function.iterate_succ_apply' (symbolic S.σ).shift i (symbolicInflation hv P n x)]
  exact phase_image hv P hP n x (i + 1) hi

theorem step_end (n : ℕ) (z : Subshift S.σ)
    (hi : phase hv P hP n z + 1 = (blockWord S.σ n (parent hv P hP n z)).length) :
    phase hv P hP n ((symbolic S.σ).shift z) = 0 := by
  obtain ⟨x, i, hix, rfl, _⟩ := centered_desubstitution hv P hP n z
  rw [phase_image hv P hP n x i hix, parent_image hv P hP n x i hix] at hi
  rw [← Function.iterate_succ_apply' (symbolic S.σ).shift i (symbolicInflation hv P n x),
    Nat.succ_eq_add_one, hi, ← symbolicInflation_shift hv P n x]
  exact phase_inflation hv P hP n ((symbolic S.σ).shift x)

theorem rewind_image (n : ℕ) (x : Subshift S.σ) (i : ℕ) :
    translate ((symbolic S.σ).shift^[i] (symbolicInflation hv P n x)) (-(i : ℤ)) =
      symbolicInflation hv P n x := by
  rw [iterate_eq_translate, ← translate_add, add_neg_cancel, translate_zero]

theorem rewind_phase (n : ℕ) (z : Subshift S.σ) :
    phase hv P hP n (translate z (-(phase hv P hP n z : ℤ))) = 0 := by
  obtain ⟨x, i, hix, rfl, _⟩ := centered_desubstitution hv P hP n z
  rw [phase_image hv P hP n x i hix, rewind_image]
  exact phase_inflation hv P hP n x

theorem rewind_parent (n : ℕ) (z : Subshift S.σ) :
    parent hv P hP n (translate z (-(phase hv P hP n z : ℤ))) = parent hv P hP n z := by
  obtain ⟨x, i, hix, rfl, _⟩ := centered_desubstitution hv P hP n z
  rw [phase_image hv P hP n x i hix, parent_image hv P hP n x i hix, rewind_image]
  exact parent_inflation hv P hP n x

theorem aligned_representation (n : ℕ) (z : Subshift S.σ)
    (hz : phase hv P hP n z = 0) :
    ∃ x : Subshift S.σ, z = symbolicInflation hv P n x ∧
      parent hv P hP n z = x.val 0 := by
  obtain ⟨x, i, hix, rfl, _⟩ := centered_desubstitution hv P hP n z
  rw [phase_image hv P hP n x i hix] at hz
  subst i
  exact ⟨x, rfl, parent_inflation hv P hP n x⟩

theorem aligned_spells (n : ℕ) (z : Subshift S.σ)
    (hz : phase hv P hP n z = 0) :
    Spells z.val 0 (blockWord S.σ n (parent hv P hP n z)) := by
  obtain ⟨x, rfl, hx⟩ := aligned_representation hv P hP n z hz
  rw [hx]
  exact spells_of_reads _ _ (symbolicInflation_reads hv P n x)

theorem end_aligned (n : ℕ) (z : Subshift S.σ)
    (hz : phase hv P hP n z = 0) :
    phase hv P hP n
      (translate z ((blockWord S.σ n (parent hv P hP n z)).length : ℤ)) = 0 := by
  obtain ⟨x, rfl, hx⟩ := aligned_representation hv P hP n z hz
  rw [hx, ← iterate_eq_translate, ← symbolicInflation_shift hv P n x]
  exact phase_inflation hv P hP n ((symbolic S.σ).shift x)

theorem occurs_parent (H : S.Atlas v) (n : ℕ) (a : A) :
    ∃ z : Subshift S.σ, phase hv P hP n z = 0 ∧ parent hv P hP n z = a := by
  obtain ⟨p, x, hx, hxa⟩ := H.realizes a
  exact ⟨symbolicInflation hv P n x, phase_inflation hv P hP n x,
    (parent_inflation hv P hP n x).trans hxa⟩

#print axioms phase_local
#print axioms aligned_spells
#print axioms end_aligned

end Pisot79.CechBridge.PhysicalTower
