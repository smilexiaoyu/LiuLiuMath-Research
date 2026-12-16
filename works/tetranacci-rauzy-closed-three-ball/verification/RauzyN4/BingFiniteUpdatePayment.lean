import RauzyN4.BingDisjointRetimings
import RauzyN4.BingTwoLocalUpdates
import Mathlib.Data.Finset.Max

noncomputable section
open Set Metric Bornology Topology
open DifferentialGeometry.Topology.PiecewiseLinear

namespace RauzyN4.BingFiniteUpdatePayment

open BingDisjointRetimings (E disjoint_retimings)
open BingTwoLocalUpdates (drift)

set_option autoImplicit false
set_option Elab.async false

private theorem window_of_agreement {W : Set E} {g a : E ≃ₜ E}
    (agree : EqOn g a W) (fixed : EqOn a id Wᶜ) : g '' W = W := by
  rw [agree.image_eq]
  have eq := fixed.image_eq_self
  rw [a.image_compl] at eq
  exact compl_inj_iff.mp eq

private theorem inverse_window_of_window {W : Set E} (g : E ≃ₜ E) (eq : g '' W = W) :
    g.symm '' W = W := by
  have hinv := g.preimage_image W
  rw [eq, ← g.image_symm] at hinv
  exact hinv

private theorem inverse_chart_window {W : Set E} (H g : E ≃ₜ E) (eq : g '' W = W) :
    (H.trans g).symm '' W = H.symm '' W := by
  change (H.symm ∘ g.symm) '' W = _
  rw [image_comp, inverse_window_of_window g eq]

private theorem common_bound {ι : Type*} [Fintype ι] {c : ℝ} (hc : 0 < c)
    (f : ι → ℝ) (small : ∀ i, f i < c) : ∃ d, 0 ≤ d ∧ d < c ∧ ∀ i, f i ≤ d := by
  classical
  let values : Finset ℝ := insert 0 (Finset.univ.image f)
  have ne : values.Nonempty := ⟨0, by simp [values]⟩
  refine ⟨values.max' ne, values.le_max' 0 (by simp [values]), ?_, ?_⟩
  · apply (values.max'_lt_iff ne).mpr
    intro x hx
    change x ∈ insert 0 (Finset.univ.image f) at hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact hc
    · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
      exact small i
  · intro i
    have hi : f i ∈ values := Finset.mem_insert_of_mem
      (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩)
    exact values.le_max' (f i) hi

private theorem uniform_update_bounds {ι : Type*} {U : ι → Set E} (H g : E ≃ₜ E)
    (fixed : EqOn g id (⋃ i, U i)ᶜ) (window : ∀ i, g '' U i = U i) {d : ℝ}
    (hd : 0 ≤ d) (bU : ∀ i, IsBounded (U i)) (bV : ∀ i, IsBounded (H.symm '' U i))
    (dU : ∀ i, diam (U i) ≤ d) (dV : ∀ i, diam (H.symm '' U i) ≤ d) :
    drift H (H.trans g) ≤ d ∧ drift H.symm (H.trans g).symm ≤ d := by
  have fixedInv : EqOn g.symm id (⋃ i, U i)ᶜ := by
    intro z hz
    apply g.injective
    exact (g.apply_symm_apply z).trans (fixed hz).symm
  refine ⟨ciSup_le ?_, ciSup_le ?_⟩
  · intro z
    change dist (g (H z)) (H z) ≤ d
    by_cases hz : H z ∈ ⋃ i, U i
    · obtain ⟨i, hi⟩ := mem_iUnion.mp hz
      have hgi : g (H z) ∈ U i := (window i).subset (mem_image_of_mem g hi)
      exact (dist_le_diam_of_mem (bU i) hgi hi).trans (dU i)
    · rw [fixed hz, id_eq, dist_self]
      exact hd
  · intro z
    change dist (H.symm (g.symm z)) (H.symm z) ≤ d
    by_cases hz : z ∈ ⋃ i, U i
    · obtain ⟨i, hi⟩ := mem_iUnion.mp hz
      have hgi : g.symm z ∈ U i :=
        (inverse_window_of_window g (window i)).subset (mem_image_of_mem g.symm hi)
      exact (dist_le_diam_of_mem (bV i) (mem_image_of_mem H.symm hgi)
        (mem_image_of_mem H.symm hi)).trans (dV i)
    · rw [fixedInv hz, id_eq, dist_self]
      exact hd

/-- The two ambient updates realize both local moves, preserve each payment
window, and satisfy one sum of four whole-space supremum bounds. -/
structure Payment {ι : Type*} (H h k : E ≃ₜ E) (U : ι → Set E)
    (a b : ι → E ≃ₜ E) (ε : ℝ) : Prop where
  first_pl : IsPLHomeomorphOn h univ univ
  second_pl : IsPLHomeomorphOn k univ univ
  first_on : ∀ i, EqOn h (a i) (U i)
  first_inverse_on : ∀ i, EqOn h.symm (a i).symm (U i)
  second_on : ∀ i, EqOn k (b i) (U i)
  second_inverse_on : ∀ i, EqOn k.symm (b i).symm (U i)
  first_fixed : EqOn h id (⋃ i, U i)ᶜ
  second_fixed : EqOn k id (⋃ i, U i)ᶜ
  first_window : ∀ i, h '' U i = U i
  second_window : ∀ i, k '' U i = U i
  inverse_window : ∀ i, (H.trans h).symm '' U i = H.symm '' U i
  final_inverse_window : ∀ i, ((H.trans h).trans k).symm '' U i = H.symm '' U i
  total : drift H (H.trans h) + drift H.symm (H.trans h).symm +
    drift (H.trans h) ((H.trans h).trans k) +
    drift (H.trans h).symm ((H.trans h).trans k).symm < ε

theorem Payment.composite_on {ι : Type*} {H h k : E ≃ₜ E} {U : ι → Set E}
    {a b : ι → E ≃ₜ E} {ε : ℝ} (paid : Payment H h k U a b ε) (i : ι) :
    EqOn (h.trans k) ((a i).trans (b i)) (U i) ∧
      EqOn (h.trans k).symm ((a i).trans (b i)).symm (U i) := by
  constructor
  · intro x hx
    have hxi : h x ∈ U i := (paid.first_window i).subset (mem_image_of_mem h hx)
    change k (h x) = b i (a i x)
    exact (paid.second_on i hxi).trans (congrArg (b i) (paid.first_on i hx))
  · intro x hx
    have hxi : k.symm x ∈ U i :=
      (inverse_window_of_window k (paid.second_window i)).subset (mem_image_of_mem k.symm hx)
    change h.symm (k.symm x) = (a i).symm ((b i).symm x)
    exact (paid.first_inverse_on i hxi).trans
      (congrArg (a i).symm (paid.second_inverse_on i hx))

/-- Disjoint neighborhoods share a common bound for each of the two updates.
The positive budget also permits an empty batch. -/
theorem finite_update_payment {ι : Type*} [Fintype ι] {U : ι → Set E}
    (hdisj : Pairwise (fun i j => Disjoint (U i) (U j))) (H : E ≃ₜ E) (a b : ι → E ≃ₜ E)
    (pa : ∀ i, IsPLHomeomorphOn (a i) univ univ) (pb : ∀ i, IsPLHomeomorphOn (b i) univ univ)
    (fa : ∀ i, EqOn (a i) id (U i)ᶜ) (fb : ∀ i, EqOn (b i) id (U i)ᶜ)
    {ε : ℝ} (hε : 0 < ε) (bU : ∀ i, IsBounded (U i)) (bV : ∀ i, IsBounded (H.symm '' U i))
    (dU : ∀ i, diam (U i) < ε/4) (dV : ∀ i, diam (H.symm '' U i) < ε/4) :
    ∃ h k : E ≃ₜ E, Payment H h k U a b ε := by
  obtain ⟨h, hpl, hon, hinv, hfix, _⟩ := disjoint_retimings (T := ∅) hdisj a pa fa
    (fun i => eqOn_empty (a i) id)
  obtain ⟨k, kpl, kon, kinv, kfix, _⟩ := disjoint_retimings (T := ∅) hdisj b pb fb
    (fun i => eqOn_empty (b i) id)
  have hw (i : ι) : h '' U i = U i := window_of_agreement (hon i) (fa i)
  have kw (i : ι) : k '' U i = U i := window_of_agreement (kon i) (fb i)
  have ihw (i : ι) : (H.trans h).symm '' U i = H.symm '' U i := inverse_chart_window H h (hw i)
  obtain ⟨d, hd0, hd, all⟩ := common_bound (div_pos hε (by norm_num : (0 : ℝ) < 4))
    (fun i => max (diam (U i)) (diam (H.symm '' U i))) (fun i => max_lt (dU i) (dV i))
  have boundU (i : ι) : diam (U i) ≤ d := (le_max_left _ _).trans (all i)
  have boundV (i : ι) : diam (H.symm '' U i) ≤ d := (le_max_right _ _).trans (all i)
  have bV' (i : ι) : IsBounded ((H.trans h).symm '' U i) := by
    rw [ihw i]
    exact bV i
  have boundV' (i : ι) : diam ((H.trans h).symm '' U i) ≤ d := by
    rw [ihw i]
    exact boundV i
  obtain ⟨first, firstInv⟩ := uniform_update_bounds H h hfix hw hd0 bU bV boundU boundV
  obtain ⟨second, secondInv⟩ := uniform_update_bounds (H.trans h) k kfix kw hd0 bU bV' boundU boundV'
  refine ⟨h, k, ⟨hpl, kpl, hon, hinv, kon, kinv, hfix, kfix, hw, kw, ihw, ?_, ?_⟩⟩
  · intro i
    exact (inverse_chart_window (H.trans h) k (kw i)).trans (ihw i)
  · linarith [first, firstInv, second, secondInv]

end RauzyN4.BingFiniteUpdatePayment
