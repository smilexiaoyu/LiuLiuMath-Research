import VariableTowerCohomology
import LiuLiuMath.CRC.SuspensionCechEquiv

/-! # A proved standard Čech computation from proper recognizable towers

Authors: Chunqing Liu, Chuyu Liu.
-/

set_option autoImplicit false
noncomputable section

open LiuLiuMath.CRC LiuLiuMath.CRC.Suspension
open LiuLiuMath.CRC.RealSubstitution.VFlow

namespace Pisot79.CechBridge

variable {A : Type} [TopologicalSpace A] [DiscreteTopology A] [Finite A]
  {σ : A → List A}

/-- Properness supplies common boundary collars and every supertile type occurs. -/
structure ProperWordTower (σ : A → List A) extends WordTower σ where
  end_aligned : ∀ n x, phase n x = 0 →
    phase n (translate x (block n (parent n x)).length) = 0
  occurs_parent : ∀ n a, ∃ x : Subshift σ, phase n x = 0 ∧ parent n x = a
  boundary_collars : ∀ k : ℕ, ∃ n : ℕ, ∀ x y : Subshift σ,
    phase n x = 0 → phase n y = 0 →
    ∀ j : ℤ, -(k : ℤ) ≤ j → j < k → x.val j = y.val j

namespace ProperWordTower

variable (D : ProperWordTower σ)

theorem telescope (f g : Subshift σ → ℚ)
    (h : ∀ x, f x = g ((symbolic σ).shift x) - g x) (m : ℕ) (x : Subshift σ) :
    WordTower.localSum f m x = g (translate x m) - g x := by
  induction m with
  | zero => simp [WordTower.localSum_zero, translate_zero]
  | succ m ih =>
      rw [WordTower.localSum_succ, ih, h, ← translate_succ]
      simp only [Nat.cast_add, Nat.cast_one]
      abel

theorem letterClassMap_zero
    (counts_zero : ∀ n (w : A → ℚ), (∀ a, ((D.block n a).map w).sum = 0) → w = 0)
    (w : A → ℚ) (h : WordTower.letterClassMap (σ := σ) w = 0) : w = 0 := by
  have hq : (symbolic σ).differences.mkQ (WordTower.letterFunction w) = 0 := h
  obtain ⟨g, hg⟩ := (Submodule.Quotient.mk_eq_zero _).1 hq
  obtain ⟨k, hk⟩ := uniform_window (local_constant g)
  obtain ⟨n, hn⟩ := D.boundary_collars k
  apply counts_zero n w
  intro a
  obtain ⟨x, hx, hpa⟩ := D.occurs_parent n a
  have he : g.val (translate x (D.block n a).length) = g.val x := by
    apply hk
    apply hn
    · simpa only [hpa] using D.end_aligned n x hx
    · exact hx
  have hs : Spells x.val 0 (D.block n a) := by
    simpa only [hpa] using D.aligned_spells n x hx
  calc
    ((D.block n a).map w).sum =
        WordTower.localSum (fun y => w (y.val 0)) (D.block n a).length x :=
      (WordTower.letter_sum w x _ hs).symm
    _ = g.val (translate x (D.block n a).length) - g.val x :=
      telescope _ _ hg _ x
    _ = 0 := by rw [he, sub_self]

theorem letterClassMap_injective
    (counts_zero : ∀ n (w : A → ℚ), (∀ a, ((D.block n a).map w).sum = 0) → w = 0) :
    Function.Injective (WordTower.letterClassMap (σ := σ)) := by
  intro w v h
  have hz : WordTower.letterClassMap (σ := σ) (w - v) = 0 := by
    rw [map_sub, h, sub_self]
  exact sub_eq_zero.mp (D.letterClassMap_zero counts_zero (w - v) hz)

/-- No upper or lower cohomology-rank assumption is used. -/
def coinvariantsEquiv
    (counts_surjective : ∀ n (F : A → ℚ), ∃ w : A → ℚ,
      ∀ a, ((D.block n a).map w).sum = F a)
    (counts_zero : ∀ n (w : A → ℚ), (∀ a, ((D.block n a).map w).sum = 0) → w = 0) :
    (A → ℚ) ≃ₗ[ℚ] (symbolic σ).Coinvariants :=
  LinearEquiv.ofBijective WordTower.letterClassMap
    ⟨D.letterClassMap_injective counts_zero,
      D.toWordTower.letterClassMap_surjective counts_surjective⟩

/-- Standard rational open-cover Čech H¹ of the actual variable-roof suspension. -/
def cechEquiv (r : Roof (Subshift σ))
    (counts_surjective : ∀ n (F : A → ℚ), ∃ w : A → ℚ,
      ∀ a, ((D.block n a).map w).sum = F a)
    (counts_zero : ∀ n (w : A → ℚ), (∀ a, ((D.block n a).map w).sum = 0) → w = 0) :
    (A → ℚ) ≃ₗ[ℚ] Cech.H (MappingTorus r) :=
  (D.coinvariantsEquiv counts_surjective counts_zero).trans (Suspension.cechEquiv r)

end ProperWordTower
end Pisot79.CechBridge

#print axioms Pisot79.CechBridge.ProperWordTower.cechEquiv
