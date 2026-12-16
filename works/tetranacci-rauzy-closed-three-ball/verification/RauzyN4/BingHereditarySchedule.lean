import RauzyN4.BingPairedRenewal

noncomputable section
open Set Metric Topology Filter TopologicalSpace

namespace RauzyN4.BingHereditarySchedule
open BingOriginalSphereRetraction BingActualPairedStage BingProtectedPhysicalMoves
open BingProtectedForwardScale BingPairedRenewal R148ActualEuclideanBoundarySphere

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2000000

/-- All stages, actual forward and inverse bills, and protected source
labels used by a single infinite construction. A just-used label keeps
its physical location for the *next* move; it can subsequently move again. -/
structure Chain {a : E} (seed : Stage {a} univ) (Q : ℕ → Finset E) (Z : ℕ → Set E)
    (α r : ℕ → ℝ) (ε η : (n : ℕ) → ↥(Q n) → ℝ) where
  stage : ℕ → Stage {a} univ
  initialCap : ℝ
  initial : Move seed (stage 0) ∅ initialCap
  β : ℕ → ℝ
  positive : ∀ n, 0 < β n
  previous : ℕ → Finset S2
  first_empty : previous 0 = ∅
  step : ∀ n, Repair (stage n) (stage (n+1)) (Q n) (previous n) (Z n) (α n) (β n) (ε n) (η n)
  last_labels : ∀ n, previous (n+1) = Finset.univ.image (step n).label
  globalGap : ∀ n, Gap (stage (n+1)) (r n)

/-- A one-step lookahead on a chart-independent physical scale. The genuine
output at stage n must serve the next whole-tile threshold and the current
paired finite list simultaneously. There is no future inverse modulus
hidden in the choice of a current tolerance. -/
theorem build {a : E} (seed : Stage {a} univ) (Q : ℕ → Finset E)
    (bd : ∀ n, (Q n : Set E) ⊆ range e) (Z : ℕ → Set E) (closed : ∀ n, IsClosed (Z n))
    (sep : ∀ n, Disjoint (Q n : Set E) (Z n))
    (α r : ℕ → ℝ) (hα : ∀ n, 0 < α n) (hr : ∀ n, 0 < r n)
    (ε η : (n : ℕ) → ↥(Q n) → ℝ) (hε : ∀ n i, 0 < ε n i) (hη : ∀ n i, 0 < η n i) :
    Nonempty (Chain seed Q Z α r ε η) := by
  classical
  choose d positive renew using fun n => uniform_forward_renewal a (hα n)
  obtain ⟨start,κ,pre,active⟩ := prepare seed (positive 0)
  let X (n : ℕ) := {t : Stage {a} univ // Gap t (d n)} × Finset S2
  have advance (n : ℕ) (v : X n) : ∃ w : X (n+1), ∃ β > 0,
      ∃ b : Repair v.1.val w.1.val (Q n) v.2 (Z n) (α n) β (ε n) (η n),
        w.2 = Finset.univ.image b.label ∧ Gap w.1.val (r n) := by
    obtain ⟨β,hβ,go⟩ := renew n v.1.val v.1.property
    obtain ⟨p,hp⟩ := go (Q n) (bd n) v.2 (Z n) (closed n) (sep n)
      (min (d (n+1)) (r n)) (lt_min (positive _) (hr n)) (ε n) (hε n)
    obtain ⟨w,b,eq,g⟩ := hp (η n) (hη n)
    have ok : Gap w (d (n+1)) := fun q hq => (g q hq).trans_le (min_le_left ..)
    refine ⟨(⟨w,ok⟩,Finset.univ.image p),β,hβ,b,?_,fun q hq => (g q hq).trans_le (min_le_right ..)⟩
    rw [eq]
  let v : (n : ℕ) → X n := fun n =>
    Nat.rec (motive := X) (⟨start,active⟩,∅) (fun k prev => (advance k prev).choose) n
  have info (n : ℕ) : ∃ β > 0, ∃ b : Repair (v n).1.val (v (n+1)).1.val (Q n) (v n).2 (Z n)
      (α n) β (ε n) (η n), (v (n+1)).2 = Finset.univ.image b.label ∧ Gap (v (n+1)).1.val (r n) :=
    (advance n (v n)).choose_spec
  choose β hβ b old gap using info
  exact ⟨⟨fun n => (v n).1.val,κ,pre,β,hβ,fun n => (v n).2,rfl,b,old,gap⟩⟩

theorem Chain.inherits_label {a : E} {seed : Stage {a} univ} {Q Z α r ε η}
    (C : Chain seed Q Z α r ε η) (n : ℕ) (i : ↥(Q n)) :
    (C.stage (n+2)).chart ((C.step n).label i).val =
      (C.stage (n+1)).chart ((C.step n).label i).val := by
  apply (C.step (n+1)).keeps_forward
  rw [C.last_labels n]
  exact Finset.mem_image_of_mem _ (Finset.mem_univ i)

theorem Chain.inherits_pair {a : E} {seed : Stage {a} univ} {Q Z α r ε η}
    (C : Chain seed Q Z α r ε η) (n : ℕ) (i : ↥(Q n))
    (bd : Z (n+1) ⊆ range e) (hi : i.val ∈ Z (n+1)) :
    (C.stage (n+2)).chart ((C.step n).label i).val = (C.stage (n+1)).chart ((C.step n).label i).val ∧
    (C.stage (n+2)).chart.symm i.val = (C.stage (n+1)).chart.symm i.val ∧
    dist i.val ((C.stage (n+2)).chart ((C.step n).label i).val) < ε n i ∧
    dist ((C.stage (n+2)).chart.symm i.val) ((C.step n).label i).val < η n i := by
  have f := C.inherits_label n i
  have h := (C.step (n+1)).keeps_inverse bd hi
  exact ⟨f,h,f ▸ ((C.step n).meets i).1,h ▸ ((C.step n).meets i).2⟩

/-- Each basis test with an interior point has hits arbitrarily late; the
carrier at every sufficiently late level meets that same open set. -/
theorem Chain.eventually_hits {a : E} {seed : Stage {a} univ} {Q Z α r ε η}
    (C : Chain seed Q Z α r ε η) (lim : Tendsto r atTop (𝓝 0)) {O : Set E}
    (op : IsOpen O) (non : (O ∩ euclideanTile).Nonempty) :
    ∀ᶠ n in atTop, (O ∩ (C.stage (n+1)).carrier).Nonempty := by
  obtain ⟨q,hqO,hq⟩ := non
  obtain ⟨d,hd,hb⟩ := Metric.mem_nhds_iff.mp (op.mem_nhds hqO)
  filter_upwards [lim.eventually (gt_mem_nhds hd)] with n hn
  have ne : (C.stage (n+1)).carrier.Nonempty := ⟨a,interior_subset ((C.stage (n+1)).core (mem_singleton a))⟩
  obtain ⟨x,hx,distx⟩ := (infDist_lt_iff ne).mp ((C.globalGap n q hq).trans hn)
  exact ⟨x,hb (mem_ball.mpr ((dist_comm x q).trans_lt distx)),hx⟩

end RauzyN4.BingHereditarySchedule
