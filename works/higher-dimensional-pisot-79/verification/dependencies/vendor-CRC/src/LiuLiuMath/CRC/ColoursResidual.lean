import LiuLiuMath.CRC.ColoursPower
import Mathlib.Topology.Baire.CompleteMetrizable

/-!
# The residual version needs no invariance hypothesis

Take the common preimage under all finite strings of lattice shifts,
inflations and inverse inflations. At the same time omit every vertex,
including the preimages of vertices in every generation.
-/
noncomputable section
set_option autoImplicit false
namespace LiuLiuMath.CRC.Geometry
open Filter
variable {L A : Type*} [AddCommGroup L] (G : Geometry L A) {c : ℕ}

def generator : L ⊕ Bool → (ℝ ≃ₜ ℝ)
  | .inl v => Homeomorph.addLeft (G.len v)
  | .inr true => Homeomorph.mulLeft₀ G.ρ G.positive.ne'
  | .inr false => (Homeomorph.mulLeft₀ G.ρ G.positive.ne').symm

def motion : List (L ⊕ Bool) → (ℝ ≃ₜ ℝ)
  | [] => Homeomorph.refl _
  | g :: w => (G.generator g).trans (motion w)

def core (s : Set ℝ) : Set ℝ := {t | ∀ w, G.motion w t ∈ s}

lemma core_subset (s : Set ℝ) : G.core s ⊆ s := fun _ h => h []

lemma core_move {s : Set ℝ} {t : ℝ} (ht : t ∈ G.core s) (g : L ⊕ Bool) :
    G.generator g t ∈ G.core s := fun w => ht (g :: w)

lemma core_dilate (s : Set ℝ) (t : ℝ) : G.ρ * t ∈ G.core s ↔ t ∈ G.core s := by
  refine ⟨fun h => ?_,fun h => G.core_move h (.inr true)⟩
  have he := G.core_move h (.inr false)
  exact (Homeomorph.mulLeft₀ G.ρ G.positive.ne').symm_apply_apply t ▸
    (show (Homeomorph.mulLeft₀ G.ρ G.positive.ne').symm
      (Homeomorph.mulLeft₀ G.ρ G.positive.ne' t) ∈ G.core s from he)

/-- Regular times do not meet a lattice vertex at any future level. -/
def Regular (t : ℝ) : Prop := ∀ (n : ℕ) (x : L), G.ρ ^ n * t ≠ G.len x

lemma regular_of_core {s : Set ℝ} (hs : ∀ t ∈ s, ∀ x, t ≠ G.len x)
    {t : ℝ} (ht : t ∈ G.core s) : G.Regular t := by
  intro n
  apply hs _ (G.core_subset s _)
  induction n with
  | zero => simpa using ht
  | succ n ih => rw [pow_succ',mul_assoc,G.core_dilate]; exact ih

variable [Finite A]

lemma core_residual {s : Set ℝ} (hs : s ∈ residual ℝ) : G.core s ∈ residual ℝ := by
  let : Countable L := Function.Surjective.countable (length_onto G.ℓ G.gen)
  change ∀ᶠ t in residual ℝ, ∀ w, G.motion w t ∈ s
  apply eventually_countable_forall.mpr
  intro w
  obtain ⟨u,hu,hg,hd⟩ := mem_residual.mp hs
  apply mem_of_superset (residual_of_dense_Gδ (hg.preimage (G.motion w).continuous)
    (hd.preimage (G.motion w).isOpenMap))
  exact Set.preimage_mono hu

/-- A residual class count automatically gives the invariant dense set
used above. No choice of a colour enumeration is required as input. -/
theorem generic_of_residual (hc : 0 < c)
    (h : ∀ᶠ t in residual ℝ, Nat.card (G.Fibre t) = c) :
    ∃ H : G.Generic c, H.good ∈ residual ℝ ∧ ∀ t ∈ H.good, G.Regular t := by
  let : Countable L := Function.Surjective.countable (length_onto G.ℓ G.gen)
  have hv : ∀ᶠ t in residual ℝ, ∀ x : L, t ≠ G.len x :=
    eventually_countable_forall.mpr (fun x =>
      residual_of_dense_open isOpen_compl_singleton (dense_compl_singleton (G.len x)))
  let s := {t | Nat.card (G.Fibre t) = c ∧ ∀ x : L, t ≠ G.len x}
  have hr : G.core s ∈ residual ℝ := G.core_residual (h.and hv)
  let H : G.Generic c := {
    good := G.core s
    dense := dense_of_mem_residual hr
    shift := fun v _ ht => G.core_move ht (.inl v)
    dilate := G.core_dilate s
    pos := hc
    count := fun _ ht => (G.core_subset s ht).1 }
  exact ⟨H,hr,fun _ ht => G.regular_of_core (s := s) (fun _ hy => hy.2) ht⟩

theorem degree_of_residual (hc : 0 < c)
    (h : ∀ᶠ t in residual ℝ, Nat.card (G.Fibre t) = c)
    (hρ : 1 < G.ρ) (prim : Primitive G.σ) (proper : ProperEnds G.σ)
    [Module.Finite ℚ (symbolic G.σ).Coinvariants]
    (dim : Module.finrank ℚ (symbolic G.σ).Coinvariants ≤ (minpoly ℤ G.ρ).natDegree) :
    ∃ k : ℕ, c ∣ absNorm G.ρ ^ k := by
  obtain ⟨H,hH,_⟩ := G.generic_of_residual hc h
  exact H.degree_of_nonmeagre (not_isMeagre_of_mem_residual hH) hρ prim proper dim

end LiuLiuMath.CRC.Geometry
