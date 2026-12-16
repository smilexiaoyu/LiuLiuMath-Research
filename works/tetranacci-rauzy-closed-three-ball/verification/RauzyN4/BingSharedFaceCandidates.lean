import RauzyN4.BingInheritedChartConstant

/-! Candidate constructors for one physical pair of adjacent cells. The
index conversion preserves the actual ambient extension, including its
values off the common face. -/
noncomputable section
open Set Metric Topology
namespace RauzyN4.BingSharedFaceCandidates
open BingRadialSuccessor (E)
open BingClosedCellSuccessor (BoundaryMatching)
open BingInheritedChart
open BingActualFixedWordThreeColor R148ActualEuclideanBoundarySphere
set_option autoImplicit false
set_option Elab.async false

def cellCost (H : E ≃ₜ E) (C : Bool → Set E) : ℝ :=
  max (max (diam (C false)) (diam (C true)))
      (max (diam (H.symm '' C false)) (diam (H.symm '' C true)))

theorem cellCost_lt_iff (H : E ≃ₜ E) (C : Bool → Set E) (ε : ℝ) :
    cellCost H C < ε ↔ ∀ i, diam (C i) < ε ∧ diam (H.symm '' C i) < ε := by
  simp only [cellCost,max_lt_iff]
  constructor
  · rintro ⟨⟨a,b⟩,c,d⟩ i
    cases i
    · exact ⟨a,c⟩
    · exact ⟨b,d⟩
  · intro h
    exact ⟨⟨(h false).1,(h true).1⟩,(h false).2,(h true).2⟩

def firstBudget (H : E ≃ₜ E) : ℝ :=
  max (diam euclideanTile) (diam (H.symm '' euclideanTile)) + 1

theorem firstBudget_pos (H : E ≃ₜ E) : 0 < firstBudget H := by
  dsimp [firstBudget]
  linarith [le_max_left (diam euclideanTile) (diam (H.symm '' euclideanTile)),
    Metric.diam_nonneg (s := euclideanTile)]

theorem fits_firstBudget (H : E ≃ₜ E) {C : Bool → Set E} (hin : ∀ i, C i ⊆ euclideanInside) :
    cellCost H C < firstBudget H := by
  apply (cellCost_lt_iff _ _ _).2
  intro i
  have hsub : C i ⊆ euclideanTile := (hin i).trans (by
    rw [euclideanInside_eq_interior]
    exact interior_subset)
  have f := Metric.diam_mono hsub euclideanTile_isCompact.isBounded
  have v := Metric.diam_mono (image_mono (f := H.symm) hsub)
    (euclideanTile_isCompact.image H.symm.continuous).isBounded
  dsimp [firstBudget]
  constructor
  · linarith [le_max_left (diam euclideanTile) (diam (H.symm '' euclideanTile))]
  · linarith [le_max_right (diam euclideanTile) (diam (H.symm '' euclideanTile))]

def rimRoot (T : ℕ → Set E) (H : Chart (T 0)) (C : Bool → Set E) :
    Node T ↥(T 0 ∩ (C false ∩ C true)) :=
  ⟨0,H,fun j => j.val,fun j => j.property.1⟩

def rimCandidate {T : ℕ → Set E} {κ : Type*} (u : Node T κ) {C : Bool → Set E}
    {k : ℕ} (m : BoundaryMatching C (T u.index) (T k)) (hk : u.index < k)
    (hin : ∀ i, C i ⊆ euclideanInside) (labels : ∀ j, u.label j ∈ C false ∩ C true)
    {ε : ℝ} (fit : cellCost u.chart.map C < ε) : Candidate u ε euclideanInsideᶜ where
  nextIndex := k
  later := hk
  count := 2
  cell := C ∘ finTwoEquiv
  matching := finMatching m
  mesh i := ((cellCost_lt_iff _ _ _).1 fit (finTwoEquiv i)).1
  inverseMesh i := ((cellCost_lt_iff _ _ _).1 fit (finTwoEquiv i)).2
  buffer_clear := compl_subset_compl.mpr (interior_subset.trans (iUnion_subset fun i => hin (finTwoEquiv i)))
  labelCell _ := finTwoEquiv.symm false
  label_frontier j := by
    simp only [Function.comp_apply,Equiv.apply_symm_apply]
    exact BingClosedCellSuccessor.shared_subset_frontier m (by decide : false ≠ true) (labels j)

/-- Reindex the extension already selected by the Candidate. Its ambient
map is definitionally the one used by Candidate.next. -/
def rimMotion {C : Bool → Set E} {S T : Set E} (m : BoundaryMatching C S T) : CellMotion m :=
  let g := cellMotion (finMatching m)
  { ambient := g.ambient
    target := g.target
    cells := fun i => by simpa only [Function.comp_apply,Equiv.apply_symm_apply] using g.cells (finTwoEquiv.symm i)
    cell_pl := fun i => by simpa only [Function.comp_apply,Equiv.apply_symm_apply] using g.cell_pl (finTwoEquiv.symm i)
    skeleton := fun i => by
      have h := g.skeleton (finTwoEquiv.symm i)
      change EqOn g.ambient (m.boundary (finTwoEquiv (finTwoEquiv.symm i)))
        (frontier (C (finTwoEquiv (finTwoEquiv.symm i)))) at h
      simpa only [Equiv.apply_symm_apply] using h
    traces := fun i => by simpa only [Function.comp_apply,Equiv.apply_symm_apply] using g.traces (finTwoEquiv.symm i)
    exterior := by
      have h := g.exterior
      change EqOn g.ambient id (interior (⋃ j : Fin 2, C (finTwoEquiv j)))ᶜ at h
      rwa [finTwoEquiv.surjective.iUnion_comp] at h
    exterior_inv := by
      have h := g.exterior_inv
      change EqOn g.ambient.symm id (interior (⋃ j : Fin 2, C (finTwoEquiv j)))ᶜ at h
      rwa [finTwoEquiv.surjective.iUnion_comp] at h }

section Steps
variable {T : ℕ → Set E} {κ : Type*} {u : Node T κ} {C : Bool → Set E}
    {k : ℕ} (m : BoundaryMatching C (T u.index) (T k)) (hk : u.index < k)
    (hin : ∀ i, C i ⊆ euclideanInside) (labels : ∀ j, u.label j ∈ C false ∩ C true)
    {ε : ℝ} (fit : cellCost u.chart.map C < ε)

theorem rimCandidate_label (j : κ) :
    (rimCandidate u m hk hin labels fit).next.label j = m.boundary false (u.label j) := by
  change m.boundary (finTwoEquiv (finTwoEquiv.symm false)) (u.label j) = _
  rw [Equiv.apply_symm_apply]

theorem rimCandidate_cost_retained :
    cellCost (rimCandidate u m hk hin labels fit).next.chart.map C = cellCost u.chart.map C := by
  let g := rimMotion m
  change cellCost (u.chart.advance g).map C = _
  simp only [cellCost,u.chart.advance_cell_pullback g]

/-- A witness has exactly these two physical cells, up to reindexing. -/
def UsesCells {δ : ℝ} {P : Set E} (c : Candidate u δ P) (C : Bool → Set E) : Prop :=
  ∃ e : Fin c.count ≃ Bool, ∀ i, c.cell i = C (e i)

include m hk hin labels in
theorem prescribed_budget_iff {δ : ℝ} :
    (∃ c : Candidate u δ euclideanInsideᶜ, c.next.index = k ∧ UsesCells c C) ↔
      cellCost u.chart.map C < δ := by
  constructor
  · rintro ⟨c,_,e,he⟩
    apply (cellCost_lt_iff _ _ _).2
    intro i
    have hcell : c.cell (e.symm i) = C i := (he _).trans (congrArg C (e.apply_symm_apply i))
    exact ⟨hcell ▸ c.mesh (e.symm i),hcell ▸ c.inverseMesh (e.symm i)⟩
  · intro paid
    exact ⟨rimCandidate u m hk hin labels paid,rfl,finTwoEquiv,fun _ => rfl⟩

end Steps
end RauzyN4.BingSharedFaceCandidates
