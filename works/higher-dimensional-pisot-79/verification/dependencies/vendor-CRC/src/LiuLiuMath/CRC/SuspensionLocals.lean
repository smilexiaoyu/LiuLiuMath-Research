import LiuLiuMath.CRC.SuspensionWindows
import Mathlib.Topology.ContinuousMap.Algebra
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.Localization.Integer
import Mathlib.Algebra.Module.LocalizedModule.Basic

/-!
# Continuous integer weights and their rationalization

Compactness gives a uniform two-sided window. The inclusion of integral
continuous functions into Coding.locals is localization at nonzero integers.
-/
set_option autoImplicit false
noncomputable section
namespace LiuLiuMath.CRC.Suspension
open Set
open scoped nonZeroDivisors
variable {A : Type*} [TopologicalSpace A] [DiscreteTopology A] [Finite A]
  {σ : A → List A}

theorem uniform_window {B : Type*} {f : Subshift σ → B} (hf : IsLocallyConstant f) :
    ∃ k : ℕ, ∀ x y : Subshift σ,
      (∀ j : ℤ, -(k:ℤ) ≤ j → j < k → x.val j = y.val j) → f x = f y := by
  let U (k : ℕ) : Set (Subshift σ × Subshift σ) :=
    {p | f p.1 = f p.2} ∪ ⋃ j : Set.Ico (-(k : ℤ)) k, {p | p.1.val j.val ≠ p.2.val j.val}
  have ho (k : ℕ) : IsOpen (U k) := by
    refine IsOpen.union ?_ (isOpen_iUnion fun j =>
      isOpen_ne_fun ((coord j.val).comp continuous_fst) ((coord j.val).comp continuous_snd))
    exact ((hf.comp_continuous continuous_fst).prodMk
      (hf.comp_continuous continuous_snd)) {q : B × B | q.1 = q.2}
  have cover : univ ⊆ ⋃ k, U k := by
    rintro ⟨x,y⟩ -
    apply mem_iUnion.mpr
    by_cases h : x = y
    · exact ⟨0,Or.inl (congrArg f h)⟩
    · have hn : ¬ ∀ j, x.val j = y.val j := fun e => h (Subtype.ext (funext e))
      obtain ⟨j,hj⟩ := not_forall.mp hn
      exact ⟨j.natAbs + 1, Or.inr (mem_iUnion.mpr ⟨⟨j, by constructor <;> omega⟩,hj⟩)⟩
  have mono : Monotone U := by
    intro k m h p hp
    rcases hp with he|he
    · exact Or.inl he
    obtain ⟨⟨j,hj,hj'⟩, he⟩ := mem_iUnion.mp he
    exact Or.inr (mem_iUnion.mpr ⟨⟨j, by constructor <;> omega⟩,he⟩)
  obtain ⟨k,hk⟩ := isCompact_univ.elim_directed_cover U ho cover mono.directed_le
  refine ⟨k, fun x y he => ?_⟩
  rcases hk (mem_univ (x,y)) with h|h
  · exact h
  obtain ⟨j,hj⟩ := mem_iUnion.mp h
  exact (hj (he j.val j.property.1 j.property.2)).elim

theorem mem_locals {f : Subshift σ → ℚ} (hf : IsLocallyConstant f) :
    f ∈ (symbolic σ).locals := by
  classical
  obtain ⟨k,hk⟩ := uniform_window hf
  let P (p : List A × List A) (x : Subshift σ) :=
    Spells x.val (-(p.1.length : ℤ)) (p.1 ++ p.2)
  let B (p : List A × List A) := if h : ∃ x, P p x then f h.choose else 0
  refine ⟨k,B,fun z l r p hr hp => ?_⟩
  let x := (symbolic σ).shift^[l.length] z
  have hx : P p x := cut_spells hr hp
  have hex : ∃ y, P p y := ⟨x,hx⟩
  unfold B
  rw [dite_eq_left hex]
  apply hk
  intro j hj hj'
  have hl := hp.1
  have hr' := hp.2.1
  let i := (j + p.1.length).toNat
  have hi : i < (p.1 ++ p.2).length := by unfold i; rw [List.length_append]; omega
  have he : -(p.1.length : ℤ) + i = j := by unfold i; omega
  have hh := (hx i hi).trans (hex.choose_spec i hi).symm
  rw [he] at hh
  exact hh

theorem locals_iff (f : Subshift σ → ℚ) :
    f ∈ (symbolic σ).locals ↔ IsLocallyConstant f :=
  ⟨fun h => local_constant ⟨f,h⟩, mem_locals⟩

variable (σ) in
def integralLocal : C(Subshift σ, ℤ) →ₗ[ℤ] (symbolic σ).locals :=
  AddMonoidHom.toIntLinearMap {
    toFun := fun w => ⟨fun x => (w x : ℚ), mem_locals
      (((IsLocallyConstant.iff_continuous _).mpr w.continuous).comp (Int.cast : ℤ → ℚ))⟩
    map_zero' := by
      apply Subtype.ext
      funext x
      exact Int.cast_zero
    map_add' := by
      intro w v
      apply Subtype.ext
      funext x
      exact Int.cast_add (w x) (v x) }

@[simp] theorem integralLocal_apply (w : C(Subshift σ, ℤ)) (x : Subshift σ) :
    (integralLocal σ w).val x = (w x : ℚ) := rfl

theorem clear_denominators (f : (symbolic σ).locals) :
    ∃ n : ℤ⁰, ∃ w : C(Subshift σ, ℤ), n.val • f = integralLocal σ w := by
  classical
  have hf := local_constant f
  have hfin := hf.range_finite
  obtain ⟨n,hn⟩ := IsLocalization.exist_integer_multiples_of_finset ℤ⁰ hfin.toFinset
  have h (x : Subshift σ) : ∃ z : ℤ, (z : ℚ) = n.val • f.val x := by
    obtain ⟨z,hz⟩ := hn (f.val x) (hfin.mem_toFinset.mpr ⟨x,rfl⟩)
    exact ⟨z,by simpa only [eq_intCast] using hz⟩
  choose w hw using h
  have wc : IsLocallyConstant w := by
    apply (IsLocallyConstant.iff_eventually_eq _).mpr
    intro x
    filter_upwards [hf.eventually_eq x] with y hy
    apply Int.cast_injective (α := ℚ)
    rw [hw,hw,hy]
  exact ⟨n,⟨w,wc.continuous⟩,Subtype.ext (funext fun x => (hw x).symm)⟩

instance localizedIntegral (σ : A → List A) :
    IsLocalizedModule ℤ⁰ (integralLocal σ) where
  map_units := (isLocalizedModule_id ℤ⁰ (symbolic σ).locals ℚ).map_units
  surj f := by
    obtain ⟨n,w,h⟩ := clear_denominators f
    exact ⟨(w,n),h⟩
  exists_of_eq := by
    intro w v h
    have he : w = v := by
      apply ContinuousMap.ext
      intro x
      exact Int.cast_injective (α := ℚ) (congrFun (congrArg Subtype.val h) x)
    exact ⟨1,congrArg _ he⟩

end LiuLiuMath.CRC.Suspension
