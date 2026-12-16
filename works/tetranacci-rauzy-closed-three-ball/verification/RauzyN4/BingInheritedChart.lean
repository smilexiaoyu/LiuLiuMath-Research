import RauzyN4.BingFiniteGeometricHistory

/-! A cell surgery is selected with its relative data still attached.
Composition uses that very motion. Cell, trace and skeleton pullbacks can
then be read in the new chart, without a second choice of chart. -/
noncomputable section

open Set Metric Topology
open DifferentialGeometry.Topology.PiecewiseLinear

namespace RauzyN4.BingInheritedChart

open BingRadialSuccessor (E A)
open BingClosedCellSuccessor (BoundaryMatching)
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 3000000

structure CellMotion {ι : Type*} {C : ι → Set E} {S T : Set E}
    (m : BoundaryMatching C S T) where
  ambient : E ≃ₜ E
  target : ambient '' S = T
  cells : ∀ i, ambient '' C i = C i
  cell_pl : ∀ i, IsPLHomeomorphOn ambient (C i) (C i)
  skeleton : ∀ i, EqOn ambient (m.boundary i) (frontier (C i))
  traces : ∀ i, ambient '' (S ∩ C i) = T ∩ C i
  exterior : EqOn ambient id (interior (⋃ i, C i))ᶜ
  exterior_inv : EqOn ambient.symm id (interior (⋃ i, C i))ᶜ

/-- Select an ambient extension of the actual boundary matching. All the
pointwise skeleton and support data come from the same extension. -/
def cellMotion {ι : Type*} [Finite ι] {C : ι → Set E} {S T : Set E}
    (m : BoundaryMatching C S T) : CellMotion m :=
  let h := BingClosedCellSuccessor.exists_ambient_matching m
  let p := h.choose_spec
  ⟨h.choose,p.1,p.2.1,p.2.2.1,p.2.2.2.1,p.2.2.2.2.1,p.2.2.2.2.2.1,p.2.2.2.2.2.2⟩

structure Chart (S : Set E) where
  map : E ≃ₜ E
  image : map '' A = S

def Chart.advance {ι : Type*} {C : ι → Set E} {S T : Set E}
    {m : BoundaryMatching C S T} (H : Chart S) (g : CellMotion m) : Chart T :=
  ⟨H.map.trans g.ambient, by
    change (g.ambient ∘ H.map) '' A = T
    rw [Set.image_comp, H.image, g.target]⟩

private theorem cellMotion_pullback {ι : Type*} {C : ι → Set E} {S T : Set E}
    {m : BoundaryMatching C S T} (g : CellMotion m) (H : Chart S)
    {X Y : Set E} (he : g.ambient '' X = Y) :
    (H.advance g).map.symm '' Y = H.map.symm '' X := by
  change (H.map.symm ∘ g.ambient.symm) '' Y = H.map.symm '' X
  rw [Set.image_comp, ← he]
  have hcancel : g.ambient.symm '' (g.ambient '' X) = X := by
    ext x
    constructor
    · rintro ⟨_,⟨y,hy,rfl⟩,rfl⟩
      rw [g.ambient.symm_apply_apply]
      exact hy
    · intro hx
      exact ⟨g.ambient x,⟨x,hx,rfl⟩,g.ambient.symm_apply_apply x⟩
  exact congrArg (Set.image H.map.symm) hcancel

theorem Chart.advance_cell_pullback {ι : Type*} {C : ι → Set E} {S T : Set E}
    {m : BoundaryMatching C S T} (H : Chart S) (g : CellMotion m) (i : ι) :
    (H.advance g).map.symm '' C i = H.map.symm '' C i :=
  cellMotion_pullback g H (g.cells i)

theorem Chart.advance_trace_pullback {ι : Type*} {C : ι → Set E} {S T : Set E}
    {m : BoundaryMatching C S T} (H : Chart S) (g : CellMotion m) (i : ι) :
    (H.advance g).map.symm '' (T ∩ C i) = H.map.symm '' (S ∩ C i) :=
  cellMotion_pullback g H (g.traces i)

theorem Chart.advance_skeleton_pullback {ι : Type*} {C : ι → Set E} {S T : Set E}
    {m : BoundaryMatching C S T} (H : Chart S) (g : CellMotion m)
    {i : ι} {x : E} (hx : x ∈ frontier (C i)) :
    (H.advance g).map.symm (m.boundary i x) = H.map.symm x := by
  change H.map.symm (g.ambient.symm (m.boundary i x)) = H.map.symm x
  rw [← g.skeleton i hx, g.ambient.symm_apply_apply]

theorem Chart.advance_buffer {ι : Type*} {C : ι → Set E} {S T : Set E}
    {m : BoundaryMatching C S T} (H : Chart S) (g : CellMotion m)
    {B : Set E} (hB : B ⊆ (interior (⋃ i, C i))ᶜ) :
    EqOn (H.advance g).map H.map (H.map ⁻¹' B) ∧
      EqOn (H.advance g).map.symm H.map.symm B := by
  exact ⟨fun _ hx => g.exterior (hB hx),
    fun _ hx => congrArg H.map.symm (g.exterior_inv (hB hx))⟩

/-- The two whole-space budgets apply to the actual chart produced by
composition, with bounds on each cell and its old pullback. -/
theorem Chart.advance_budget {ι : Type*} {C : ι → Set E} {S T : Set E}
    {m : BoundaryMatching C S T} (H : Chart S) (g : CellMotion m)
    {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ)
    (hmesh : ∀ i, diam (C i) < ε) (hpull : ∀ i, diam (H.map.symm '' C i) < δ) :
    (∀ x, dist ((H.advance g).map x) (H.map x) < ε) ∧
      (∀ y, dist ((H.advance g).map.symm y) (H.map.symm y) < δ) := by
  constructor
  · intro x
    change dist (g.ambient (H.map x)) (H.map x) < ε
    by_cases hx : H.map x ∈ ⋃ i, C i
    · obtain ⟨i,hi⟩ := mem_iUnion.mp hx
      exact (dist_le_diam_of_mem (m.ball i).isPolyhedron.isCompact.isBounded
        ((g.cells i).subset (mem_image_of_mem g.ambient hi)) hi).trans_lt (hmesh i)
    · rw [g.exterior (show H.map x ∈ (interior (⋃ i, C i))ᶜ from
        fun p => hx (interior_subset p)),id_eq,dist_self]
      exact hε
  · intro y
    change dist (H.map.symm (g.ambient.symm y)) (H.map.symm y) < δ
    by_cases hy : y ∈ ⋃ i, C i
    · obtain ⟨i,hi⟩ := mem_iUnion.mp hy
      obtain ⟨z,hz,he⟩ := (g.cells i).symm.subset hi
      have hg : g.ambient.symm y ∈ C i := by rw [← he,g.ambient.symm_apply_apply]; exact hz
      exact (dist_le_diam_of_mem
        ((m.ball i).isPolyhedron.isCompact.image H.map.symm.continuous).isBounded
        (mem_image_of_mem H.map.symm hg) (mem_image_of_mem H.map.symm hi)).trans_lt (hpull i)
    · rw [g.exterior_inv (show y ∈ (interior (⋃ i, C i))ᶜ from
        fun p => hy (interior_subset p)),id_eq,dist_self]
      exact hδ

/-- Both relative motions are realized, through the literal first output
chart. The second inverse prepayment on these cells equals the first
chart's prepayment. The label may range over an entire model piece. -/
theorem two_cell_surgeries {ι κ : Type*} [Finite ι] {C : ι → Set E}
    {S₀ S₁ S₂ : Set E} (H : Chart S₀)
    (m₀ : BoundaryMatching C S₀ S₁) (m₁ : BoundaryMatching C S₁ S₂)
    (label : κ → ι) (x₀ x₁ x₂ : κ → E)
    (hs₀ : ∀ j, x₀ j ∈ frontier (C (label j)))
    (hs₁ : ∀ j, x₁ j ∈ frontier (C (label j)))
    (hm₀ : ∀ j, m₀.boundary (label j) (x₀ j) = x₁ j)
    (hm₁ : ∀ j, m₁.boundary (label j) (x₁ j) = x₂ j)
    {ε₀ ε₁ : ℝ} (hε₀ : 0 < ε₀) (hε₁ : 0 < ε₁)
    (hmesh : ∀ i, diam (C i) < min ε₀ ε₁)
    (hpull : ∀ i, diam (H.map.symm '' C i) < min ε₀ ε₁) :
    let H₁ := H.advance (cellMotion m₀)
    let H₂ := H₁.advance (cellMotion m₁)
    ((∀ x, dist (H₁.map x) (H.map x) < ε₀) ∧
      (∀ x, dist (H₁.map.symm x) (H.map.symm x) < ε₀)) ∧
    ((∀ x, dist (H₂.map x) (H₁.map x) < ε₁) ∧
      (∀ x, dist (H₂.map.symm x) (H₁.map.symm x) < ε₁)) ∧
    (∀ i, H₁.map.symm '' (S₁ ∩ C i) = H.map.symm '' (S₀ ∩ C i) ∧
      H₂.map.symm '' (S₂ ∩ C i) = H.map.symm '' (S₀ ∩ C i)) ∧
    (∀ j, H₁.map.symm (x₁ j) = H.map.symm (x₀ j) ∧
      H₂.map.symm (x₂ j) = H.map.symm (x₀ j)) ∧
    EqOn H₂.map.symm H.map.symm (interior (⋃ i, C i))ᶜ := by
  dsimp only
  let g₀ := cellMotion m₀
  let g₁ := cellMotion m₁
  let H₁ := H.advance g₀
  let H₂ := H₁.advance g₁
  have hlabel₀ j : H₁.map.symm (x₁ j) = H.map.symm (x₀ j) := by
    rw [← hm₀ j]
    exact H.advance_skeleton_pullback g₀ (hs₀ j)
  have hlabel₁ j : H₂.map.symm (x₂ j) = H₁.map.symm (x₁ j) := by
    rw [← hm₁ j]
    exact H₁.advance_skeleton_pullback g₁ (hs₁ j)
  refine ⟨H.advance_budget g₀ hε₀ hε₀
    (fun i => (hmesh i).trans_le (min_le_left _ _))
    (fun i => (hpull i).trans_le (min_le_left _ _)),
    H₁.advance_budget g₁ hε₁ hε₁
      (fun i => (hmesh i).trans_le (min_le_right _ _)) ?_,
    fun i => ⟨H.advance_trace_pullback g₀ i,
      (H₁.advance_trace_pullback g₁ i).trans (H.advance_trace_pullback g₀ i)⟩,
    fun j => ⟨hlabel₀ j, (hlabel₁ j).trans (hlabel₀ j)⟩,
    (H₁.advance_buffer g₁ Subset.rfl).2.trans (H.advance_buffer g₀ Subset.rfl).2⟩
  intro i
  change diam ((H.advance g₀).map.symm '' C i) < ε₁
  rw [H.advance_cell_pullback g₀]
  exact (hpull i).trans_le (min_le_right _ _)

end RauzyN4.BingInheritedChart
