import RauzyN4.PlanarOriginalFixedReference

/-! Initial whole-face containment at every actual cut of a labeled target. -/
noncomputable section
open Set Topology
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear
namespace RauzyN4.R148ScheduledInitialFace
open PlanarMesh PlanarOriginalFixedReference PlanarOriginalWallLevels
open BingLiteralPLFrameRealization BingPhysicalColouredTileTransport

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

private theorem ports_on_graph (U : MeshPatch E3) : U.ports ⊆ U.graph := by
  rintro _ ⟨i,b,rfl⟩
  have hb : portParam b ∈ Icc (0:ℝ) 1 := by cases b <;> norm_num [portParam]
  exact mem_iUnion.mpr ⟨i,(U.X.arc_pl i).bijOn.mapsTo hb⟩

private theorem graph_meets_rim (U : MeshPatch E3) (c : U.C) :
    U.X.disk c ∩ U.graph ⊆ U.rim c := by
  rintro x ⟨hc,hg⟩
  obtain ⟨i,hi⟩ := mem_iUnion.mp hg
  obtain ⟨v,hv⟩ := U.used i
  have hr : x ∈ U.rim v := by
    rw [MeshPatch.rim,U.X.rim v]
    exact mem_iUnion.mpr ⟨⟨i,hv⟩,hi⟩
  by_cases h : c=v
  · exact h.symm ▸ hr
  · exact U.X.disk_inter c v h ⟨hc,U.rim_disk v hr⟩

/-- Membership of one off-rim point in a cell union forces its entire
disk into that union. This holds with arbitrary shared-edge valence. -/
theorem contains_disk (U : MeshPatch E3) (c : U.C) {B : Set E3} (cells : FromCells U B)
    {x : E3} (hx : x ∈ U.X.disk c) (off : x ∉ U.rim c) (hb : x ∈ B) :
    U.X.disk c ⊆ B := by
  obtain ⟨cs,es,vs,ports,hB⟩ := cells
  rw [hB] at hb ⊢
  rcases hb with ((hc|he)|hv)
  · obtain ⟨v,hv⟩ := mem_iUnion.mp hc
    have same : c=v.val := by
      by_contra h
      exact off (U.X.disk_inter c v.val h ⟨hx,hv⟩)
    intro y hy
    exact Or.inl (Or.inl (mem_iUnion.mpr ⟨v,same ▸ hy⟩))
  · obtain ⟨i,hi⟩ := mem_iUnion.mp he
    exact (off (graph_meets_rim U c ⟨hx,mem_iUnion.mpr ⟨i.val,hi⟩⟩)).elim
  · exact (off (graph_meets_rim U c ⟨hx,ports_on_graph U (ports hv)⟩)).elim

/-- The protected initial cells cover the unchanged physical carrier. -/
theorem within_initial (d : ℕ) (U : MeshPatch E3) (car : U.carrier=(A d).carrier)
    (old : ∀ B ∈ kept d, FromCells U B) (c : U.C) :
    ∃ o : WallFace g d 0, U.X.disk c ⊆ (A d).closedFace 0 o := by
  obtain ⟨x,hx⟩ := (U.X.chart_pl c).isConnected_sdiff_image_stdSimplexBoundary.nonempty
  have disk : x ∈ U.X.disk c := hx.1
  have off : x ∉ U.rim c := hx.2
  have initial : x ∈ (T d).carrier :=
    (first_carrier d).symm.subset (car.subset (subset_iUnion U.X.disk c disk))
  obtain ⟨o,ho⟩ := mem_iUnion.mp initial
  exact ⟨o,contains_disk U c (old _ (first_face_kept d o)) disk off ((first_disk d o).subset ho)⟩

/-- The parent needed by the signed regional census is obtained for the
actual disk of this very edit, for every allowed target and edit number. -/
theorem cut_within (d : ℕ) {F : Type} [Fintype F] {q : F → (ℝ × ℝ) → E3} {m : ℕ}
    (B : ChartGridTarget (A d) q (kept d) m) (k : ℕ) (hk : k < B.plan.steps) :
    ∃ o : WallFace g d 0, (B.plan.stage k).X.disk (B.plan.cut k hk).c ⊆ (A d).closedFace 0 o := by
  apply within_initial d _ (B.plan.carrier k) _ (B.plan.cut k hk).c
  intro L hL
  exact B.plan.old k hk L (B.labels.symm ▸ hL)

/-- Renaming charts retains the identical edit sequence and all its labels. -/
def reindex {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [Fintype F] [Fintype G] {A : SurfaceLevels E} {q : F → (ℝ × ℝ) → E}
    {labels : Set (Set E)} {m : ℕ} (e : G ≃ F) (B : ChartGridTarget A q labels m) :
    ChartGridTarget A (fun u => q (e u)) labels m where
  plan := B.plan
  labels := B.labels
  edits := B.edits.trans (congrArg (fun n => n*(m*m-1)) (Fintype.card_congr e).symm)
  grid := fun u => B.grid (e u)
  box := by
    intro c
    obtain ⟨f,i,j,h⟩ := B.box c
    exact ⟨e.symm f,i,j,by simpa using h⟩

end RauzyN4.R148ScheduledInitialFace
