import RauzyN4.BingProtectedForwardScale
import RauzyN4.BingSimultaneousLabelRepair

noncomputable section
open Set Metric Topology Filter TopologicalSpace

namespace RauzyN4.BingPairedRenewal
open BingOriginalSphereRetraction BingActualPairedStage BingProtectedPhysicalMoves
open BingProtectedForwardScale BingSimultaneousLabelRepair R148ActualEuclideanBoundarySphere

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1800000

/-- Evidence for one move of the same pair of charts. Old source labels and
old original boundary locations are protected separately. The actual
physical map and its actual postcorrection are retained. -/
structure Repair {a : E} (s u : Stage {a} univ) (Q : Finset E) (L : Finset S2) (Z : Set E)
    (α β : ℝ) (ε η : ↥Q → ℝ) where
  middle : Stage {a} univ
  cap : ℝ
  move : Move s middle (L.image (fun p : S2 => s.chart p.val)) cap
  source : E ≃ₜ E
  corrected : SourceCorrection middle u source Z
  label : ↥Q → S2
  distinct : Function.Injective label
  forward : ∀ x, dist (u.chart x) (s.chart x) < α
  inverse : ∀ y, dist (u.chart.symm y) (s.chart.symm y) < β
  meets : ∀ i, dist i.val (u.chart (label i).val) < ε i ∧
    dist (u.chart.symm i.val) (label i).val < η i

theorem Repair.nested {a : E} {s u : Stage {a} univ} {Q : Finset E} {L Z α β ε η}
    (b : Repair s u Q L Z α β ε η) : s.carrier ⊆ u.carrier :=
  b.corrected.carrier.symm ▸ b.move.nested

theorem Repair.keeps_forward {a : E} {s u : Stage {a} univ} {Q : Finset E} {L Z α β ε η}
    (b : Repair s u Q L Z α β ε η) (p : S2) (hp : p ∈ L) : u.chart p.val = s.chart p.val := by
  rw [b.corrected.solidChart (sphere_subset_closedBall p.property),b.move.chart]
  exact b.move.protectedPoints (Finset.mem_image_of_mem _ hp)

theorem Repair.keeps_inverse {a : E} {s u : Stage {a} univ} {Q : Finset E} {L Z α β ε η}
    (b : Repair s u Q L Z α β ε η) (bd : Z ⊆ range e) :
    EqOn u.chart.symm s.chart.symm Z := fun _ hz =>
  (b.corrected.protectedInverse hz).trans (b.move.inverse_boundary (bd hz))

/-- Assemble a common-label repair using the physical factory that also
paid the next whole-tile gap. No label depends on the inverse requests. -/
theorem repair_of_factory_with {a : E} (s : Stage {a} univ) (Q : Finset E)
    (bd : (Q : Set E) ⊆ range e) (L : Finset S2) (Z : Set E) (hZ : IsClosed Z)
    (avoid : Disjoint (Q : Set E) Z) (good : Stage {a} univ → Prop) (target : Set E → Prop) {κ α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (cap : κ ≤ α/4)
    (visit : ∀ ζ > 0, ∃ (t : Stage {a} univ) (_m : Move s t (L.image (fun p : S2 => s.chart p.val)) κ),
      good t ∧ target t.carrier ∧ ∀ q ∈ Q, infDist q t.carrier < ζ)
    (pay : ∀ (t : Stage {a} univ) (_m : Move s t (L.image (fun p : S2 => s.chart p.val)) κ),
      ∀ y, dist (t.chart.symm y) (s.chart.symm y) < β/4)
    (ε : ↥Q → ℝ) (hε : ∀ i, 0 < ε i) :
    ∃ p : ↥Q → S2, ∀ (η : ↥Q → ℝ), (∀ i, 0 < η i) →
      ∃ (u : Stage {a} univ) (b : Repair s u Q L Z α β ε η), good b.middle ∧ b.label = p ∧ target u.carrier := by
  classical
  let F := L.image (fun p : S2 => s.chart p.val)
  let A (t : Stage {a} univ) : Prop := Nonempty (Move s t F κ) ∧ good t ∧ target t.carrier
  obtain ⟨t,p,hA,_,inj,_,finish⟩ :=
    finite_common_labels_of_protected_physical_visits s Q bd Z hZ avoid hα hβ ε hε A (by
      intro ζ hζ
      obtain ⟨t,m,gold,gap,hits⟩ := visit ζ hζ
      refine ⟨t,⟨⟨m⟩,gold,gap⟩,m.nested,?_,pay t m,hits⟩
      intro x
      rw [m.chart]
      exact (m.small (s.chart x)).trans_le cap)
  obtain ⟨⟨m⟩,gold,gap⟩ := hA
  refine ⟨p,?_⟩
  intro η hη
  obtain ⟨u,J,corr,fw,iv,hit⟩ := finish η hη
  refine ⟨u,⟨t,κ,m,J,corr,p,inj,fw,iv,hit⟩,gold,rfl,?_⟩
  rw [corr.carrier]
  exact gap

theorem repair_of_factory {a : E} (s : Stage {a} univ) (Q : Finset E)
    (bd : (Q : Set E) ⊆ range e) (L : Finset S2) (Z : Set E) (hZ : IsClosed Z)
    (avoid : Disjoint (Q : Set E) Z) (target : Set E → Prop) {κ α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (cap : κ ≤ α/4)
    (visit : ∀ ζ > 0, ∃ (t : Stage {a} univ) (_m : Move s t (L.image (fun p : S2 => s.chart p.val)) κ),
      target t.carrier ∧ ∀ q ∈ Q, infDist q t.carrier < ζ)
    (pay : ∀ (t : Stage {a} univ) (_m : Move s t (L.image (fun p : S2 => s.chart p.val)) κ),
      ∀ y, dist (t.chart.symm y) (s.chart.symm y) < β/4)
    (ε : ↥Q → ℝ) (hε : ∀ i, 0 < ε i) :
    ∃ p : ↥Q → S2, ∀ (η : ↥Q → ℝ), (∀ i, 0 < η i) →
      ∃ (u : Stage {a} univ) (b : Repair s u Q L Z α β ε η), b.label = p ∧ target u.carrier := by
  obtain ⟨p,finish⟩ := repair_of_factory_with s Q bd L Z hZ avoid (fun _ => True) target hα hβ cap
    (fun ζ hζ => by obtain ⟨t,m,ht,hit⟩ := visit ζ hζ; exact ⟨t,m,trivial,ht,hit⟩) pay ε hε
  refine ⟨p,?_⟩
  intro η hη
  obtain ⟨u,b,_,he,ht⟩ := finish η hη
  exact ⟨u,b,he,ht⟩

/-- An unrestricted preparatory step from *any* original stage. It can
make the whole original tile as close as the subsequent schedule asks. -/
theorem prepare {a : E} (s : Stage {a} univ) {r : ℝ} (hr : 0 < r) :
    ∃ (u : Stage {a} univ) (κ : ℝ) (_m : Move s u ∅ κ), Gap u r := by
  have ha := s.inside (interior_subset (s.core (mem_singleton a)))
  obtain ⟨κ,_,go⟩ := global_protected_physical ha
  obtain ⟨u,m,g,_⟩ := reserve_next_gap s ∅ ∅ (by simp) (go s ∅) hr 1 zero_lt_one
  exact ⟨u,κ,m,g⟩

/-- The physical scale is chosen before any future chart or finite test.
The resulting inverse bill is finite for this incoming chart and independent
of both batches, the requested errors and their cardinalities. -/
theorem uniform_forward_renewal (a : E)
    {α : ℝ} (hα : 0 < α) :
    ∃ δ > 0, ∀ (s : Stage {a} univ), Gap s δ → ∃ β > 0,
      ∀ (Q : Finset E), (Q : Set E) ⊆ range e → ∀ (L : Finset S2) (Z : Set E),
      IsClosed Z → Disjoint (Q : Set E) Z → ∀ r > 0,
      ∀ (ε : ↥Q → ℝ), (∀ i, 0 < ε i) → ∃ p : ↥Q → S2, ∀ η : ↥Q → ℝ, (∀ i, 0 < η i) →
        ∃ (u : Stage {a} univ) (b : Repair s u Q L Z α β ε η), b.label = p ∧ Gap u r := by
  obtain ⟨δ,hδ,go⟩ := uniform_protected_physical a (show 0 < α/4 by positivity)
  refine ⟨δ,hδ,?_⟩
  intro s active
  obtain ⟨b,hb,pay⟩ := inverse_allowance s
  refine ⟨4*b,by positivity,?_⟩
  intro Q bd L Z hZ avoid r hr ε hε
  apply repair_of_factory s Q bd L Z hZ avoid (fun D => ∀ q ∈ euclideanTile, infDist q D < r) hα (show 0 < 4*b by positivity) (le_refl _)
    (reserve_next_gap s _ Q bd (fun T hT => go s _ T hT (fun q hq => active q (hT hq))) hr) _ ε hε
  intro t m y
  simpa only [mul_div_cancel_left₀ b (by norm_num : (4:ℝ) ≠ 0)] using pay m y

/-- A predeclared inverse bill is valid uniformly on a neighborhood of a
reference inverse chart. This is the two-directional lookahead used before
choosing the first actual output in a multi-step experiment. -/
theorem uniform_reference_renewal {a : E} (ref : Stage {a} univ)
    {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    ∃ δ > 0, ∀ (s : Stage {a} univ), Gap s δ →
      (∀ y ∈ euclideanTile, dist (s.chart.symm y) (ref.chart.symm y) < β/32) →
      ∀ (Q : Finset E), (Q : Set E) ⊆ range e → ∀ (L : Finset S2) (Z : Set E),
      IsClosed Z → Disjoint (Q : Set E) Z → ∀ r > 0,
      ∀ (ε : ↥Q → ℝ), (∀ i, 0 < ε i) → ∃ p : ↥Q → S2, ∀ η : ↥Q → ℝ, (∀ i, 0 < η i) →
        ∃ (u : Stage {a} univ) (b : Repair s u Q L Z α β ε η), b.label = p ∧ Gap u r := by
  obtain ⟨κ,hκ,cap,pay⟩ := reference_inverse_scale ref hα hβ
  obtain ⟨δ,hδ,go⟩ := uniform_protected_physical a hκ
  refine ⟨δ,hδ,?_⟩
  intro s active near Q bd L Z hZ avoid r hr ε hε
  exact repair_of_factory s Q bd L Z hZ avoid (fun D => ∀ q ∈ euclideanTile, infDist q D < r) hα hβ cap
    (reserve_next_gap s _ Q bd (fun T hT => go s _ T hT (fun q hq => active q (hT hq))) hr)
    (fun t m => pay s t m near) ε hε

end RauzyN4.BingPairedRenewal
