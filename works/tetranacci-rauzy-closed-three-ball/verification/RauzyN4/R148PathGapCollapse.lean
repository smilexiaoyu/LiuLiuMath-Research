import RauzyN4.R148PathParameterErasure
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import Mathlib.Topology.Subpath

/-! Collapse the gaps of minimal retained parameters. The resulting actual
path is continuous, stays in the old image, and every repeated value occupies
one interval. No homotopy-class or separator-preservation assertion is made. -/
noncomputable section
open Set Topology Filter
namespace RauzyN4.R148PathParameterErasure
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1800000
variable {X : Type*} [MetricSpace X] {f : I → X} {K : Set I}

namespace Admissible
variable (hK : Admissible f K)

def left (_hK : Admissible f K) (t : I) : I := sSup (K ∩ Iic t)
def right (_hK : Admissible f K) (t : I) : I := sInf (K ∩ Ici t)

theorem left_mem (t : I) : hK.left t ∈ K :=
  (((hK.closed.inter isClosed_Iic).isCompact).sSup_mem ⟨0,hK.zero_mem,by exact t.property.1⟩).1

theorem right_mem (t : I) : hK.right t ∈ K :=
  (((hK.closed.inter isClosed_Ici).isCompact).sInf_mem ⟨1,hK.one_mem,by exact t.property.2⟩).1

theorem left_le (t : I) : hK.left t ≤ t := sSup_le fun _ hx => hx.2

theorem le_right (t : I) : t ≤ hK.right t := le_sInf fun _ hx => hx.2

theorem le_left {s t : I} (hs : s ∈ K) (hst : s ≤ t) : s ≤ hK.left t := le_sSup ⟨hs,hst⟩

theorem right_le {s t : I} (hs : s ∈ K) (hts : t ≤ s) : hK.right t ≤ s := sInf_le ⟨hs,hts⟩

theorem left_eq {t : I} (ht : t ∈ K) : hK.left t = t :=
  le_antisymm (hK.left_le t) (hK.le_left ht le_rfl)

theorem right_eq {t : I} (ht : t ∈ K) : hK.right t = t :=
  le_antisymm (hK.right_le ht le_rfl) (hK.le_right t)

theorem left_monotone : Monotone hK.left := by
  intro s t hst
  exact hK.le_left (hK.left_mem s) ((hK.left_le s).trans hst)

theorem no_between (t : I) {s : I} (hs : s ∈ K) :
    ¬ (hK.left t < s ∧ s < hK.right t) := by
  intro h
  rcases le_total s t with hst | hts
  · exact (not_lt_of_ge (hK.le_left hs hst)) h.1
  · exact (not_lt_of_ge (hK.right_le hs hts)) h.2

theorem gap_values (t : I) : f (hK.left t) = f (hK.right t) := by
  let a := hK.left t
  let b := hK.right t
  have ha := hK.left_mem t
  have hb := hK.right_mem t
  have hab : a ≤ b := (hK.left_le t).trans (hK.le_right t)
  have hc := hK.intervals a ha b hb
  have hsub : f '' (K ∩ Icc a b) ⊆ {f a} ∪ {f b} := by
    rintro _ ⟨s,hs,rfl⟩
    by_cases hsa : s = a
    · exact Or.inl (congrArg f hsa)
    · have hsb : s = b := le_antisymm hs.2.2
        (le_of_not_gt (fun h => hK.no_between t hs.1
          ⟨lt_of_le_of_ne hs.2.1 (Ne.symm hsa),h⟩))
      exact Or.inr (congrArg f hsb)
  obtain ⟨x,_,hxa,hxb⟩ := isPreconnected_closed_iff.mp hc {f a} {f b}
    isClosed_singleton isClosed_singleton hsub
    ⟨f a,⟨a,⟨ha,le_rfl,hab⟩,rfl⟩,rfl⟩
    ⟨f b,⟨b,⟨hb,hab,le_rfl⟩,rfl⟩,rfl⟩
  exact hxa.symm.trans hxb

def value (t : I) : X := f (hK.left t)

theorem value_right (t : I) : hK.value t = f (hK.right t) := hK.gap_values t

theorem value_eq {t : I} (ht : t ∈ K) : hK.value t = f t := by
  change f (hK.left t) = f t
  rw [hK.left_eq ht]

theorem value_in_image (t : I) : hK.value t ∈ f '' K := ⟨hK.left t,hK.left_mem t,rfl⟩

theorem value_constant_gap {t s : I}
    (hs : s ∈ Ioo (hK.left t) (hK.right t)) : hK.value s = hK.value t := by
  have hle : hK.left s ≤ hK.left t := le_of_not_gt fun h =>
    hK.no_between t (hK.left_mem s) ⟨h,(hK.left_le s).trans_lt hs.2⟩
  have hge : hK.left t ≤ hK.left s := hK.le_left (hK.left_mem t) hs.1.le
  exact congrArg f (le_antisymm hle hge)

theorem value_continuous (hf : Continuous f) : Continuous hK.value := by
  apply continuous_iff_continuousAt.mpr
  intro t
  by_cases ht : t ∈ K
  · apply Metric.continuousAt_iff.mpr
    intro ε hε
    obtain ⟨δ,hδ,hfδ⟩ := Metric.continuousAt_iff.mp (hf.continuousAt (x := t)) ε hε
    refine ⟨δ,hδ,?_⟩
    intro s hs
    rw [hK.value_eq ht]
    rcases le_total s t with hst | hts
    · rw [hK.value_right]
      apply hfδ
      have hlo := hK.le_right s
      have hhi := hK.right_le ht hst
      have hd : dist (hK.right s) t ≤ dist s t := by
        change dist (hK.right s : ℝ) (t : ℝ) ≤ dist (s : ℝ) (t : ℝ)
        rw [Real.dist_eq,Real.dist_eq,abs_of_nonpos (sub_nonpos.mpr (show (hK.right s : ℝ) ≤ (t : ℝ) from hhi)),
          abs_of_nonpos (sub_nonpos.mpr (show (s : ℝ) ≤ (t : ℝ) from hst))]
        linarith [show (s : ℝ) ≤ (hK.right s : ℝ) from hlo]
      exact hd.trans_lt hs
    · change dist (f (hK.left s)) (f t) < ε
      apply hfδ
      have hlo := hK.le_left ht hts
      have hhi := hK.left_le s
      have hd : dist (hK.left s) t ≤ dist s t := by
        change dist (hK.left s : ℝ) (t : ℝ) ≤ dist (s : ℝ) (t : ℝ)
        rw [Real.dist_eq,Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr (show (t : ℝ) ≤ (hK.left s : ℝ) from hlo)),
          abs_of_nonneg (sub_nonneg.mpr (show (t : ℝ) ≤ (s : ℝ) from hts))]
        linarith [show (hK.left s : ℝ) ≤ (s : ℝ) from hhi]
      exact hd.trans_lt hs
  · have hlt : hK.left t < t := lt_of_le_of_ne (hK.left_le t)
      (fun h => ht (h ▸ hK.left_mem t))
    have hgt : t < hK.right t := lt_of_le_of_ne (hK.le_right t)
      (fun h => ht (h.symm ▸ hK.right_mem t))
    have he : hK.value =ᶠ[𝓝 t] (fun _ => hK.value t) :=
      Filter.eventually_of_mem (isOpen_Ioo.mem_nhds ⟨hlt,hgt⟩)
        (fun _ hs => hK.value_constant_gap hs)
    exact continuousAt_const.congr_of_eventuallyEq he

theorem value_no_return
    (hmin : ∀ a ∈ K, ∀ b ∈ K, f a = f b → ∀ t ∈ K, ¬ (a < t ∧ t < b))
    {s t u : I} (hst : s ≤ t) (htu : t ≤ u) (he : hK.value s = hK.value u) :
    hK.value t = hK.value s := by
  have hst' := hK.left_monotone hst
  have htu' := hK.left_monotone htu
  by_cases hts : hK.left t = hK.left s
  · exact congrArg f hts
  · have htu : hK.left t = hK.left u := le_antisymm htu'
      (le_of_not_gt (fun h => hmin _ (hK.left_mem s) _ (hK.left_mem u) he
        _ (hK.left_mem t) ⟨lt_of_le_of_ne hst' (Ne.symm hts),h⟩))
    exact (congrArg f htu).trans he.symm

end Admissible

/-- Non-returning means that a repeated value is constant on the entire
intervening parameter interval. Pauses are still allowed at this stage. -/
def NonReturning (g : I → X) : Prop :=
  ∀ s t u : I, s ≤ t → t ≤ u → g s = g u → g t = g s

theorem exists_nonreturning_path {a b : X} (γ : Path a b) :
    ∃ η : Path a b, range η ⊆ range γ ∧ NonReturning η := by
  obtain ⟨K,hK,hmin⟩ := exists_minimal_parameters γ γ.continuous
  let η : Path a b := {
    toFun := hK.value
    continuous_toFun := hK.value_continuous γ.continuous
    source' := (hK.value_eq hK.zero_mem).trans γ.source
    target' := (hK.value_eq hK.one_mem).trans γ.target }
  refine ⟨η,?_,?_⟩
  · rintro _ ⟨t,rfl⟩
    exact ⟨hK.left t,rfl⟩
  · intro s t u hst htu he
    exact hK.value_no_return hmin hst htu he

end RauzyN4.R148PathParameterErasure
