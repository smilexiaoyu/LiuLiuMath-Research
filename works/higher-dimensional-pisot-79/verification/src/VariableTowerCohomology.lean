import LiuLiuMath.CRC.SuspensionLocals
import LiuLiuMath.CRC.VFlowCuts
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Algebra.BigOperators.Fin

/-!
# Local rational cohomology from genuine variable-length supertile towers

Authors: Chunqing Liu, Chuyu Liu.

The tower fields below are finite-word and origin-position statements.
The conclusion that every class is represented by a letter weight is
proved here, by an explicit local transfer function.  No cohomological
conclusion occurs among the tower fields.
-/

set_option autoImplicit false
noncomputable section

open LiuLiuMath.CRC LiuLiuMath.CRC.Suspension
open LiuLiuMath.CRC.RealSubstitution.VFlow
open Set Filter Topology
open scoped BigOperators

namespace Pisot79.CechBridge

variable {A : Type} [TopologicalSpace A] [DiscreteTopology A] [Finite A]
  {σ : A → List A}

/-- A locally recognizable, variable-length, actual-word tower. -/
structure WordTower (σ : A → List A) where
  block : ℕ → A → List A
  phase : ℕ → Subshift σ → ℕ
  parent : ℕ → Subshift σ → A
  phase_local : ∀ n, IsLocallyConstant (phase n)
  phase_lt : ∀ n x, phase n x < (block n (parent n x)).length
  step_inside : ∀ n x, phase n x + 1 < (block n (parent n x)).length →
    phase n ((symbolic σ).shift x) = phase n x + 1
  step_end : ∀ n x, phase n x + 1 = (block n (parent n x)).length →
    phase n ((symbolic σ).shift x) = 0
  rewind_phase : ∀ n x, phase n (translate x (-(phase n x : ℤ))) = 0
  rewind_parent : ∀ n x, parent n (translate x (-(phase n x : ℤ))) = parent n x
  aligned_spells : ∀ n x, phase n x = 0 → Spells x.val 0 (block n (parent n x))
  collars : ∀ k : ℕ, ∃ n : ℕ, ∀ x y : Subshift σ,
    phase n x = 0 → phase n y = 0 → parent n x = parent n y →
    ∀ j : ℤ, -(k : ℤ) ≤ j → j < (block n (parent n x)).length + k → x.val j = y.val j

namespace WordTower

variable (D : WordTower σ)

def localSum (f : Subshift σ → ℚ) (m : ℕ) (x : Subshift σ) : ℚ :=
  ∑ i ∈ Finset.range m, f (translate x i)

theorem localSum_succ (f : Subshift σ → ℚ) (m : ℕ) (x : Subshift σ) :
    localSum f (m + 1) x = localSum f m x + f (translate x m) :=
  Finset.sum_range_succ _ _

theorem localSum_zero (f : Subshift σ → ℚ) (x : Subshift σ) : localSum f 0 x = 0 := by
  simp [localSum]

theorem localSum_local {f : Subshift σ → ℚ} (hf : IsLocallyConstant f) (m : ℕ) :
    IsLocallyConstant (localSum f m) := by
  induction m with
  | zero =>
      have he : localSum f 0 = Function.const (Subshift σ) 0 := funext (localSum_zero f)
      rw [he]
      exact IsLocallyConstant.const 0
  | succ m ih =>
      have he : localSum f (m + 1) = localSum f m + f ∘ (fun x => translate x m) := by
        funext x
        exact localSum_succ f m x
      rw [he]
      exact ih.add (hf.comp_continuous (continuous_translate m))

theorem return_sum_reads_letter (f : Subshift σ → ℚ) (hf : IsLocallyConstant f) :
    ∃ n : ℕ, ∃ F : A → ℚ, ∀ x : Subshift σ, D.phase n x = 0 →
      localSum f (D.block n (D.parent n x)).length x = F (D.parent n x) := by
  classical
  obtain ⟨k, hk⟩ := uniform_window hf
  obtain ⟨n, hn⟩ := D.collars k
  let P (a : A) (x : Subshift σ) := D.phase n x = 0 ∧ D.parent n x = a
  let F (a : A) := if h : ∃ x, P a x then localSum f (D.block n a).length h.choose else 0
  refine ⟨n, F, ?_⟩
  intro x hx
  have hex : ∃ y, P (D.parent n x) y := ⟨x, hx, rfl⟩
  dsimp only [F]
  rw [dif_pos hex]
  apply Finset.sum_congr rfl
  intro i hi
  have hi' := Finset.mem_range.mp hi
  apply hk
  intro j hj hj'
  change x.val (j + i) = hex.choose.val (j + i)
  exact hn x hex.choose hx hex.choose_spec.1 hex.choose_spec.2.symm
    (j + i) (by omega) (by omega)

def prefixPrimitive (f : Subshift σ → ℚ) (n : ℕ) (x : Subshift σ) : ℚ :=
  localSum f (D.phase n x) (translate x (-(D.phase n x : ℤ)))

theorem prefixPrimitive_local {f : Subshift σ → ℚ} (hf : IsLocallyConstant f) (n : ℕ) :
    IsLocallyConstant (D.prefixPrimitive f n) := by
  apply (IsLocallyConstant.iff_eventually_eq _).mpr
  intro x
  have hl := (localSum_local hf (D.phase n x)).comp_continuous
    (continuous_translate (-(D.phase n x : ℤ)))
  filter_upwards [(D.phase_local n).eventually_eq x, hl.eventually_eq x] with y hy he
  unfold prefixPrimitive
  rw [hy]
  exact he

/-- Zero sums on complete supertiles give an explicit local coboundary. -/
theorem prefixPrimitive_step {f : Subshift σ → ℚ} {n : ℕ}
    (hz : ∀ x : Subshift σ, D.phase n x = 0 →
      localSum f (D.block n (D.parent n x)).length x = 0) (x : Subshift σ) :
    f x = D.prefixPrimitive f n ((symbolic σ).shift x) - D.prefixPrimitive f n x := by
  have hshift : (symbolic σ).shift x = translate x 1 := rfl
  by_cases hi : D.phase n x + 1 < (D.block n (D.parent n x)).length
  · have hp := D.step_inside n x hi
    unfold prefixPrimitive
    rw [hp, hshift, ← translate_add]
    rw [show (1 : ℤ) + -(↑(D.phase n x + 1 : ℕ) : ℤ) = -(D.phase n x : ℤ) by omega]
    rw [localSum_succ, ← translate_add, neg_add_cancel, translate_zero, add_sub_cancel_left]
  · have hend : D.phase n x + 1 = (D.block n (D.parent n x)).length := by
      have := D.phase_lt n x
      omega
    have hp := D.step_end n x hend
    have hh := hz (translate x (-(D.phase n x : ℤ))) (D.rewind_phase n x)
    rw [D.rewind_parent, ← hend, localSum_succ, ← translate_add, neg_add_cancel,
      translate_zero] at hh
    unfold prefixPrimitive
    rw [hp, localSum_zero, zero_sub]
    linarith only [hh]

def letterFunction (w : A → ℚ) : (symbolic σ).locals :=
  ⟨fun x => w (x.val 0), mem_locals
    ((IsLocallyConstant.of_discrete w).comp_continuous (coord 0))⟩

def letterMap : (A → ℚ) →ₗ[ℚ] (symbolic σ).locals where
  toFun := letterFunction
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def letterClassMap : (A → ℚ) →ₗ[ℚ] (symbolic σ).Coinvariants :=
  (symbolic σ).differences.mkQ.comp letterMap

theorem letter_sum (w : A → ℚ) (x : Subshift σ) (l : List A)
    (h : Spells x.val 0 l) :
    localSum (fun y : Subshift σ => w (y.val 0)) l.length x = (l.map w).sum := by
  have he : l.map w = List.ofFn (fun i : Fin l.length => w (l[i.val])) := by
    simpa only [List.map_ofFn, Function.comp_def] using
      (congrArg (List.map w) (List.ofFn_getElem (xs := l))).symm
  unfold localSum
  rw [he, List.sum_ofFn, ← Fin.sum_univ_eq_sum_range]
  apply Finset.sum_congr rfl
  intro i hi
  change w (x.val (0 + (i.val : ℤ))) = w (l[i.val])
  rw [zero_add]
  exact congrArg w (by simpa using h i.val i.isLt)


/-- Surjective counting operators eliminate every local class outside the
letter span.  The counted words are the tower's actual spelled blocks. -/
theorem local_letter_coboundary
    (counts_surjective : ∀ n (F : A → ℚ), ∃ w : A → ℚ,
      ∀ a, ((D.block n a).map w).sum = F a)
    (f : (symbolic σ).locals) :
    ∃ (w : A → ℚ) (u : (symbolic σ).locals), ∀ x : Subshift σ,
      f.val x - w (x.val 0) = u.val ((symbolic σ).shift x) - u.val x := by
  obtain ⟨n, F, hF⟩ := D.return_sum_reads_letter f.val (local_constant f)
  obtain ⟨w, hw⟩ := counts_surjective n F
  let g : Subshift σ → ℚ := fun x => f.val x - w (x.val 0)
  have hg : IsLocallyConstant g :=
    (local_constant f).sub (local_constant (letterFunction w))
  have hz : ∀ x : Subshift σ, D.phase n x = 0 →
      localSum g (D.block n (D.parent n x)).length x = 0 := by
    intro x hx
    change (∑ i ∈ Finset.range _,
      (f.val (translate x i) - w ((translate x i).val 0))) = 0
    rw [Finset.sum_sub_distrib]
    change localSum f.val _ x - localSum (fun y => w (y.val 0)) _ x = 0
    rw [hF x hx, letter_sum w x _ (D.aligned_spells n x hx), hw, sub_self]
  exact ⟨w, ⟨D.prefixPrimitive g n, mem_locals (D.prefixPrimitive_local hg n)⟩,
    fun x => D.prefixPrimitive_step hz x⟩

theorem letterClassMap_surjective
    (counts_surjective : ∀ n (F : A → ℚ), ∃ w : A → ℚ,
      ∀ a, ((D.block n a).map w).sum = F a) :
    Function.Surjective (letterClassMap (σ := σ)) := by
  intro z
  obtain ⟨f, rfl⟩ := (symbolic σ).differences.mkQ_surjective z
  obtain ⟨w, u, hu⟩ := D.local_letter_coboundary counts_surjective f
  refine ⟨w, ?_⟩
  change (symbolic σ).differences.mkQ (letterFunction w) =
    (symbolic σ).differences.mkQ f
  apply eq_of_sub_eq_zero
  rw [← map_sub]
  apply (Submodule.Quotient.mk_eq_zero _).2
  refine ⟨-u, ?_⟩
  intro x
  have hh := hu x
  change w (x.val 0) - f.val x = -u.val ((symbolic σ).shift x) - -u.val x
  linarith only [hh]

end WordTower
end Pisot79.CechBridge

#print axioms Pisot79.CechBridge.WordTower.letterClassMap_surjective
