import RauzyN4.BingHereditarySchedule
import RauzyN4.BingInteriorCoreAccess

noncomputable section
open Set Metric Topology Filter TopologicalSpace

namespace RauzyN4.BingInteriorCoreSchedule
open BingOriginalSphereRetraction BingActualPairedStage BingProtectedPhysicalMoves
open BingProtectedForwardScale BingPairedRenewal BingHereditarySchedule
open BingGreedyChartChain (chart_solid)
open R148ActualEuclideanBoundarySphere

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1800000

/-- The whole-tile access scale is fixed before the actual incoming chart
and before the closed source core. The returned, fully repaired chart
coincides with the preceding chart on that entire core. -/
theorem uniform_core_renewal (a : E) {α : ℝ} (hα : 0 < α) :
    ∃ δ > 0, ∀ (s : Stage {a} univ), Gap s δ → ∃ β > 0,
      ∀ (S : Set E), IsClosed S → S ⊆ ball (0:E) 1 →
      ∀ (Q : Finset E), (Q : Set E) ⊆ range e → ∀ (L : Finset S2) (Z : Set E),
      IsClosed Z → Disjoint (Q : Set E) Z → ∀ r > 0,
      ∀ (ε : ↥Q → ℝ), (∀ i, 0 < ε i) → ∃ p : ↥Q → S2, ∀ η : ↥Q → ℝ, (∀ i, 0 < η i) →
        ∃ (u : Stage {a} univ) (b : Repair s u Q L Z α β ε η),
          EqOn u.chart s.chart S ∧ b.label = p ∧ Gap u r := by
  obtain ⟨δ,hδ,physical⟩ := uniform_protected_physical_fixing_core a (show 0 < α/4 by positivity)
  refine ⟨δ,hδ,?_⟩
  intro s active
  obtain ⟨d,hd,pay⟩ := inverse_allowance s
  refine ⟨4*d,by positivity,?_⟩
  intro S closedS sS Q bd L Z hZ avoid r hr ε hε
  let A := L.image (fun p : S2 => s.chart p.val)
  let K := s.chart '' S
  have hK : IsClosed K := s.chart.isClosedMap _ closedS
  have inK : K ⊆ interior s.carrier := by
    rw [← chart_solid s,← s.chart.image_interior,interior_closedBall (0:E) one_ne_zero]
    exact image_mono sS
  let good (t : Stage {a} univ) := EqOn t.chart s.chart S
  have factory (T : Finset E) (tile : (T : Set E) ⊆ euclideanTile) (ρ : ℝ) (hρ : 0 < ρ) :
      ∃ (t : Stage {a} univ) (_m : Move s t A (α/4)), good t ∧ ∀ q ∈ T, infDist q t.carrier < ρ := by
    obtain ⟨t,m,fix,hit⟩ := physical s A T K hK inK tile (fun q hq => active q (tile hq)) ρ hρ
    refine ⟨t,m,?_,hit⟩
    intro x hx
    rw [m.chart]
    exact fix (mem_image_of_mem s.chart hx)
  obtain ⟨p,repair⟩ := repair_of_factory_with s Q bd L Z hZ avoid good
    (fun D => ∀ q ∈ euclideanTile, infDist q D < r) hα (show 0 < 4*d by positivity) (le_refl _)
    (reserve_next_gap_with s A Q bd good factory hr)
    (fun t m y => by
      simpa only [mul_div_cancel_left₀ d (by norm_num : (4:ℝ) ≠ 0)] using pay m y) ε hε
  refine ⟨p,?_⟩
  intro η hη
  obtain ⟨u,b,fixed,eq,gap⟩ := repair η hη
  exact ⟨u,b,fun x hx => (b.corrected.solidChart (ball_subset_closedBall (sS hx))).trans
    (fixed hx),eq,gap⟩

/-- The finite protected core at each step is strengthened to an arbitrary
preassigned closed subset of the open source ball. Every output belongs
to one dependent actual chain and already pays the next access threshold. -/
theorem build_with_cores {a : E} (seed : Stage {a} univ) (Q : ℕ → Finset E)
    (bd : ∀ n, (Q n : Set E) ⊆ range e) (Z : ℕ → Set E) (closed : ∀ n, IsClosed (Z n))
    (sep : ∀ n, Disjoint (Q n : Set E) (Z n))
    (S : ℕ → Set E) (closedS : ∀ n, IsClosed (S n)) (inS : ∀ n, S n ⊆ ball (0:E) 1)
    (α r : ℕ → ℝ) (hα : ∀ n, 0 < α n) (hr : ∀ n, 0 < r n)
    (ε η : (n : ℕ) → ↥(Q n) → ℝ) (hε : ∀ n i, 0 < ε n i) (hη : ∀ n i, 0 < η n i) :
    ∃ C : Chain seed Q Z α r ε η, ∀ n, EqOn (C.stage (n+1)).chart (C.stage n).chart (S n) := by
  classical
  choose δ positive renew using fun n => uniform_core_renewal a (hα n)
  obtain ⟨start,κ,pre,active⟩ := prepare seed (positive 0)
  let X (n : ℕ) := {t : Stage {a} univ // Gap t (δ n)} × Finset S2
  have advance (n : ℕ) (v : X n) : ∃ w : X (n+1), ∃ β > 0,
      ∃ b : Repair v.1.val w.1.val (Q n) v.2 (Z n) (α n) β (ε n) (η n),
        w.2 = Finset.univ.image b.label ∧ Gap w.1.val (r n) ∧
        EqOn w.1.val.chart v.1.val.chart (S n) := by
    obtain ⟨β,hβ,go⟩ := renew n v.1.val v.1.property
    obtain ⟨p,hp⟩ := go (S n) (closedS n) (inS n) (Q n) (bd n) v.2 (Z n) (closed n) (sep n)
      (min (δ (n+1)) (r n)) (lt_min (positive _) (hr n)) (ε n) (hε n)
    obtain ⟨w,b,held,eq,g⟩ := hp (η n) (hη n)
    have ok : Gap w (δ (n+1)) := fun q hq => (g q hq).trans_le (min_le_left ..)
    refine ⟨(⟨w,ok⟩,Finset.univ.image p),β,hβ,b,?_,fun q hq => (g q hq).trans_le (min_le_right ..),held⟩
    rw [eq]
  let v : (n : ℕ) → X n := fun n =>
    Nat.rec (motive := X) (⟨start,active⟩,∅) (fun k prev => (advance k prev).choose) n
  have info (n : ℕ) : ∃ β > 0, ∃ b : Repair (v n).1.val (v (n+1)).1.val (Q n) (v n).2 (Z n)
      (α n) β (ε n) (η n), (v (n+1)).2 = Finset.univ.image b.label ∧
      Gap (v (n+1)).1.val (r n) ∧ EqOn (v (n+1)).1.val.chart (v n).1.val.chart (S n) :=
    (advance n (v n)).choose_spec
  choose β hβ b old gap held using info
  exact ⟨⟨fun n => (v n).1.val,κ,pre,β,hβ,fun n => (v n).2,rfl,b,old,gap⟩,held⟩

end RauzyN4.BingInteriorCoreSchedule
