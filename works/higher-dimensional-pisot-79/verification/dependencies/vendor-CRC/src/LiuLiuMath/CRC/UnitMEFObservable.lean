import Mathlib.Topology.MetricSpace.Equicontinuity
import Mathlib.Topology.ContinuousMap.Basic
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Compactness.Compact

/-!
# Intrinsic equicontinuous equivalence

The tests are continuous real-valued functions with an equicontinuous
family of translates. Only the target needs a uniformity.
-/
set_option autoImplicit false
noncomputable section
namespace LiuLiuMath.CRC.UnitMEF
open Topology Filter Set

variable {X Y K G J : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace K]

/-- An equicontinuous family stays equicontinuous after continuous precomposition. -/
theorem equicontinuous_pullback {F : J → X → ℝ} (hF : Equicontinuous F)
    {g : Y → X} (hg : Continuous g) :
    Equicontinuous (fun j y => F j (g y)) :=
  equicontinuous_iff_continuous.mpr ((equicontinuous_iff_continuous.mp hF).comp hg)

/-- Equicontinuity can be checked on a quotient presentation, simultaneously for all indices. -/
theorem equicontinuous_quotient_iff {F : J → X → ℝ} {g : Y → X} (hg : IsQuotientMap g) :
    Equicontinuous F ↔ Equicontinuous (fun j y => F j (g y)) := by
  rw [equicontinuous_iff_continuous, equicontinuous_iff_continuous]
  exact hg.continuous_iff

/-- Move a compact parameter from the source to the index of the family.
The same neighbourhood works for every parameter and every original index. -/
theorem equicontinuous_compact_param [CompactSpace K] {F : J → X × K → ℝ}
    (hF : Equicontinuous F) :
    Equicontinuous (fun i : J × K => fun x => F i.1 (x, i.2)) := by
  intro x
  rw [Metric.equicontinuousAt_iff_right]
  intro ε hε
  let P : X → K → Prop := fun y k => ∀ j, dist (F j (x,k)) (F j (y,k)) < ε
  have aux (k : K) (_ : k ∈ (univ : Set K)) :
      ∀ᶠ p : X × K in 𝓝 (x,k), P p.1 p.2 := by
    obtain ⟨U,hU,hu⟩ := Metric.equicontinuousAt_iff_pair.mp (hF (x,k)) ε hε
    have hc : Continuous (fun p : X × K => (x,p.2)) := continuous_const.prodMk continuous_snd
    have h₀ : ∀ᶠ p : X × K in 𝓝 (x,k), (x,p.2) ∈ U := hc.tendsto (x,k) hU
    exact (h₀.and (eventually_mem_set.mpr hU)).mono fun p hp =>
      hu _ hp.1 _ hp.2
  have hall := isCompact_univ.eventually_forall_of_forall_eventually (P := P) aux
  exact hall.mono fun y hy i => hy i.2 (mem_univ _) i.1

/-- A continuous real test whose whole orbit of translates is equicontinuous. -/
def Observable (A : G → X → X) (f : C(X, ℝ)) : Prop :=
  Equicontinuous (fun g x => f (A g x))

/-- Intrinsic maximal equicontinuous equivalence for the given family of maps. -/
def MEF (A : G → X → X) (x y : X) : Prop :=
  ∀ f : C(X, ℝ), Observable A f → f x = f y

theorem mef_equivalence (A : G → X → X) : Equivalence (MEF A) where
  refl _ _ _ := rfl
  symm h f hf := (h f hf).symm
  trans h h' f hf := (h f hf).trans (h' f hf)

def mefSetoid (A : G → X → X) : Setoid X := ⟨MEF A, mef_equivalence A⟩

/-- The actual equivalence class, considered as a type. -/
abbrev Fibre (A : G → X → X) (x : X) := {y : X // MEF A x y}

theorem mef_isClosed (A : G → X → X) :
    IsClosed {p : X × X | MEF A p.1 p.2} := by
  simp only [MEF, ofPred_forall]
  exact isClosed_iInter fun f => isClosed_iInter fun _ =>
    isClosed_eq (f.continuous.comp continuous_fst) (f.continuous.comp continuous_snd)

theorem mef_map [Add G] {A : G → X → X} (hc : ∀ g, Continuous (A g))
    (ha : ∀ g h x, A (g + h) x = A g (A h x)) {x y : X} (h : MEF A x y) (g : G) :
    MEF A (A g x) (A g y) := by
  intro f hf
  apply h (f.comp ⟨A g, hc g⟩)
  change Equicontinuous (fun i z => f (A g (A i z)))
  simp only [← ha]
  exact Equicontinuous.comp hf (fun i => g + i)

end LiuLiuMath.CRC.UnitMEF
