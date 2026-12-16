import RauzyN4.AnnularEmbeddingStability
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import Mathlib.Topology.Order.IntermediateValue

/-!
Uniform control of actual covering homotopy lifts on a compact covering
space.  The tolerance is chosen before the homotopy.  A continuous path
cannot leave a small upstairs ball while its projection stays uniformly
close to its initial value: on the compact sphere of pairs at the chosen
radius, local injectivity gives a positive separation of projected values.

The final theorem combines this with the already proved embedding
stability lemma.  It internally produces the lift and its injectivity;
neither an embedded perturbed lift nor a closeness certificate upstairs
is supplied as an input.
-/

noncomputable section
open Set Topology Classical Metric
open scoped ContinuousMap unitInterval
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear

namespace RauzyN4.AnnularLiftControl

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1600000

/-- A locally injective map on a compact metric space has a uniform
source injectivity scale, independently of any future homotopy. -/
theorem exists_uniform_local_injectivity
    {Y X : Type*} [MetricSpace Y] [CompactSpace Y]
    {p : Y → X} (hp : IsLocallyInjective p) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ y z : Y, dist y z < κ → p y = p z → y = z := by
  choose U hU hyU hinj using hp
  obtain ⟨κ, hκ, hball⟩ := lebesgue_number_lemma_of_metric
    (s := (univ : Set Y)) isCompact_univ hU (by
      intro y hy
      exact mem_iUnion.mpr ⟨y, hyU y⟩)
  refine ⟨κ, hκ, ?_⟩
  intro y z hyz heq
  obtain ⟨i, hi⟩ := hball y (mem_univ y)
  apply hinj i (hi (mem_ball_self hκ))
    (hi (show z ∈ ball y κ from by simpa only [mem_ball, dist_comm] using hyz)) heq

/-- A single tolerance controls every lift path and every starting
point.  This uses the actual continuous path, not a selected inverse
branch or a pathwise closeness hypothesis upstairs. -/
theorem exists_uniform_projected_path_control
    {Y X : Type*} [MetricSpace Y] [CompactSpace Y] [MetricSpace X]
    {p : Y → X} (hpcont : Continuous p) (hploc : IsLocallyInjective p)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ F : C(I, Y),
      (∀ t, dist (p (F t)) (p (F 0)) < δ) →
      ∀ t, dist (F t) (F 0) < ε := by
  obtain ⟨κ, hκ, hinj⟩ := exists_uniform_local_injectivity hploc
  let r : ℝ := min (ε / 2) (κ / 2)
  have hr : 0 < r := lt_min (by positivity) (by positivity)
  have hrε : r < ε := (min_le_left _ _).trans_lt (by linarith)
  have hrκ : r < κ := (min_le_right _ _).trans_lt (by linarith)
  let T : Set (Y × Y) := {q | dist q.1 q.2 = r}
  have hT : IsCompact T :=
    (isClosed_eq (continuous_fst.dist continuous_snd) continuous_const).isCompact
  let d : Y × Y → ℝ := fun q => dist (p q.1) (p q.2)
  have hd : Continuous d :=
    (hpcont.comp continuous_fst).dist (hpcont.comp continuous_snd)
  have hdpos : ∀ q ∈ T, 0 < d q := by
    intro q hq
    apply dist_pos.mpr
    intro heq
    have hqr : dist q.1 q.2 = r := hq
    have hsame : q.1 = q.2 := hinj q.1 q.2 (hqr.trans_lt hrκ) heq
    rw [hsame, dist_self] at hqr
    linarith
  obtain ⟨m, hm, hmin⟩ : ∃ m : ℝ, 0 < m ∧ ∀ q ∈ T, m ≤ d q := by
    by_cases hne : T.Nonempty
    · obtain ⟨q, hq, hmin⟩ := hT.exists_isMinOn hne hd.continuousOn
      exact ⟨d q, hdpos q hq, fun z hz => hmin hz⟩
    · exact ⟨1, zero_lt_one, fun q hq => False.elim (hne ⟨q, hq⟩)⟩
  refine ⟨m, hm, ?_⟩
  intro F hclose t
  suffices hsmall : dist (F t) (F 0) < r from hsmall.trans hrε
  by_contra hsmall
  have hdist : Continuous (fun u : I => dist (F u) (F 0)) :=
    F.continuous.dist continuous_const
  obtain ⟨u, hu⟩ := intermediate_value_univ (0 : I) t hdist
    (show r ∈ Icc (dist (F 0) (F 0)) (dist (F t) (F 0)) from
      ⟨by simpa only [dist_self] using hr.le, not_lt.mp hsmall⟩)
  have hbound : m ≤ dist (p (F u)) (p (F 0)) := hmin (F u, F 0) hu
  exact (not_lt_of_ge hbound) (hclose u)

/-- Uniform control and exact fixed-track preservation of the canonical
covering homotopy lift.  No simple-connectivity of the source is used. -/
theorem exists_uniform_covering_homotopy_control
    {S Y X : Type*} [TopologicalSpace S]
    [MetricSpace Y] [CompactSpace Y] [MetricSpace X]
    {p : Y → X} (hp : IsCoveringMap p) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (H : C(I × S, X)) (f : C(S, Y))
      (hzero : ∀ x, H (0, x) = p (f x)),
      (∀ q, dist (H q) (p (f q.2)) < δ) →
      (∀ q, dist (hp.liftHomotopy H f hzero q) (f q.2) < ε) ∧
      (∀ x, (∀ t, H (t, x) = p (f x)) →
        ∀ t, hp.liftHomotopy H f hzero (t, x) = f x) := by
  obtain ⟨δ, hδ, hcontrol⟩ := exists_uniform_projected_path_control
    hp.isLocalHomeomorph.continuous hp.isLocalHomeomorph.isLocallyInjective hε
  refine ⟨δ, hδ, ?_⟩
  intro H f hzero hclose
  let L : C(I × S, Y) := hp.liftHomotopy H f hzero
  have hproj (q : I × S) : p (L q) = H q :=
    congrFun (hp.liftHomotopy_lifts H f hzero) q
  have hstart (x : S) : L (0, x) = f x := hp.liftHomotopy_zero H f hzero x
  constructor
  · intro q
    let F : C(I, Y) :=
      ⟨fun t => L (t, q.2), L.continuous.comp (continuous_id.prodMk continuous_const)⟩
    have hF : ∀ t, dist (p (F t)) (p (F 0)) < δ := by
      intro t
      change dist (p (L (t, q.2))) (p (L (0, q.2))) < δ
      rw [hproj, hstart]
      exact hclose (t, q.2)
    have h := hcontrol F hF q.1
    change dist (L (q.1, q.2)) (L (0, q.2)) < ε at h
    rwa [hstart] at h
  · intro x hfixed t
    have hconst : L (t, x) = L (0, x) := hp.const_of_comp
      (L.continuous.comp (continuous_id.prodMk continuous_const))
      (fun a b => (hproj (a, x)).trans
        ((hfixed a).trans ((hfixed b).symm.trans (hproj (b, x)).symm))) t 0
    exact hconst.trans (hstart x)

/-- Once the normalizer's source scale has been fixed, a downstairs
tolerance is chosen internally so that its entire actual homotopy lifts
and its endpoint remains embedded upstairs.  The ordering of the
quantifiers prevents the scale/tolerance circularity. -/
theorem exists_uniform_error_for_embedded_homotopy_lift
    {S Y X : Type*} [MetricSpace S] [CompactSpace S]
    [MetricSpace Y] [CompactSpace Y] [MetricSpace X]
    {p : Y → X} (hp : IsCoveringMap p)
    (f : C(S, Y)) (hfinj : Function.Injective f)
    {κ : ℝ} (hκ : 0 < κ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (H : C(I × S, X))
      (hzero : ∀ x, H (0, x) = p (f x)),
      (∀ q, dist (H q) (p (f q.2)) < δ) →
      UniformInjectivityScale (univ : Set S) (fun x => H (1, x)) κ →
      ∃ L : C(I × S, Y),
        (∀ q, p (L q) = H q) ∧
        (∀ x, L (0, x) = f x) ∧
        Function.Injective (fun x => L (1, x)) ∧
        (∀ x, (∀ t, H (t, x) = p (f x)) → ∀ t, L (t, x) = f x) := by
  obtain ⟨η, hη, hstable⟩ :=
    RauzyN4.AnnularEmbeddingStability.exists_uniform_error_for_lifted_embedding
      (P := (univ : Set S)) isCompact_univ f.continuous.continuousOn
      (fun _ _ _ _ heq => hfinj heq) hκ p
  obtain ⟨δ, hδ, hcontrol⟩ :=
    exists_uniform_covering_homotopy_control (S := S) hp hη
  refine ⟨δ, hδ, ?_⟩
  intro H hzero hclose hscale
  let L : C(I × S, Y) := hp.liftHomotopy H f hzero
  have hproj (q : I × S) : p (L q) = H q :=
    congrFun (hp.liftHomotopy_lifts H f hzero) q
  obtain ⟨hnear, hfixed⟩ := hcontrol H f hzero hclose
  refine ⟨L, hproj, hp.liftHomotopy_zero H f hzero, ?_, hfixed⟩
  have hlocal : UniformInjectivityScale (univ : Set S)
      (p ∘ fun x => L (1, x)) κ := by
    intro x hx z hz hdist heq
    apply hscale x hx z hz hdist
    exact (hproj (1, x)).symm.trans (heq.trans (hproj (1, z)))
  have hinj : InjOn (fun x => L (1, x)) (univ : Set S) :=
    hstable (fun x => L (1, x)) (fun x hx => hnear (1, x)) hlocal
  exact fun x z heq => hinj (mem_univ x) (mem_univ z) heq

end RauzyN4.AnnularLiftControl
