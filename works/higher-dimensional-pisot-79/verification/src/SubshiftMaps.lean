/-
Copyright (c) 2026 Chunqing Liu, Chuyu Liu. All rights reserved.
Released under Apache 2.0 license.

Pointwise maps of the full legal substitution languages.  The legality
proof uses actual iterated words; it is not an extra hypothesis on a hull.
-/
import NativeModels

noncomputable section
set_option autoImplicit false

namespace Pisot79.Native

open LiuLiuMath.CRC
open LiuLiuMath.CRC.Suspension

section WordMaps

variable {A B : Type*} {σ : A → List A} {τ : B → List B}
  (f : A → B) (h : ∀ a, (σ a).map f = τ (f a))

include h

theorem block_map (n : ℕ) (a : A) :
    (blockWord σ n a).map f = blockWord τ n (f a) := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih =>
    simp only [blockWord, List.map_flatMap]
    simp_rw [ih]
    rw [← h a]
    simp only [List.flatMap_map]

theorem legal_map {w : List A} (hw : Legal σ w) : Legal τ (w.map f) := by
  obtain ⟨n,a,l,r,he⟩ := hw
  refine ⟨n,f a,l.map f,r.map f,?_⟩
  rw [← block_map f h]
  rw [he]
  simp only [List.map_append]

def sequenceMap (x : Subshift σ) : Subshift τ :=
  ⟨fun n => f (x.val n), by
    intro k w hw
    let z : List A := List.ofFn fun i : Fin w.length => x.val (k + i.val)
    have hz : Spells x.val k z := by
      intro i hi
      simp [z]
    have he : z.map f = w := by
      apply List.ext_getElem
      · simp [z]
      · intro i hi hi'
        simp only [List.getElem_map]
        simpa [z] using hw i hi'
    rw [← he]
    exact legal_map f h (x.property k z hz)⟩

@[simp] theorem sequenceMap_val (x : Subshift σ) (n : ℤ) :
    (sequenceMap f h x).val n = f (x.val n) := rfl

theorem sequenceMap_shift (x : Subshift σ) :
    sequenceMap f h ((symbolic σ).shift x) =
      (symbolic τ).shift (sequenceMap f h x) := rfl

variable [TopologicalSpace A] [TopologicalSpace B]
  [DiscreteTopology A] [DiscreteTopology B]

theorem continuous_sequenceMap : Continuous (sequenceMap f h) := by
  apply continuous_induced_rng.mpr
  apply continuous_pi
  intro n
  exact (continuous_of_discreteTopology (f := f)).comp (coord n)

end WordMaps

section SuspensionMaps

variable {A B : Type*} [TopologicalSpace A] [TopologicalSpace B]
  [DiscreteTopology A] [DiscreteTopology B]
  {σ : A → List A} {τ : B → List B}
  (f : A → B) (h : ∀ a, (σ a).map f = τ (f a))
  (r : Roof (Subshift σ)) (s : Roof (Subshift τ))

/-- The induced map on the actual closed strip quotient. -/
def suspensionMap : C(MappingTorus r, MappingTorus s) :=
  descend (symbolic σ).shift r
    (fun p => arc (symbolic τ).shift s (sequenceMap f h p.1) p.2)
    ((continuous_arc _ _).comp
      ((continuous_sequenceMap f h).comp continuous_fst |>.prodMk continuous_snd))
    (by
      intro x
      rw [seam, sequenceMap_shift])

@[simp] theorem suspensionMap_arc (x : Subshift σ) (t : unitInterval) :
    suspensionMap f h r s (arc (symbolic σ).shift r x t) =
      arc (symbolic τ).shift s (sequenceMap f h x) t :=
  descend_arc ..

end SuspensionMaps

end Pisot79.Native
