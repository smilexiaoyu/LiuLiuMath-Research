import RauzyN4.FrozenHandleReconstructionGoal

/-! The two actual end components and their exact prism traces. All component
coverage and clopenness are proved from the accepted literal cut; they are not
new hypotheses in the reconstruction theorem. -/

noncomputable section
open Set Topology
open scoped ContinuousMap
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear

namespace RauzyN4.ActualCutComponentPair

open ExteriorHandlePi1
set_option autoImplicit false
set_option Elab.async false

local instance closedCellTopology (n : ℕ) : TopologicalSpace (ClosedCell n) := by
  unfold ClosedCell
  infer_instance

local instance closedCellCoeOut (n : ℕ) :
    CoeOut (ClosedCell n) (EuclideanSpace ℝ (Fin n)) := by
  unfold ClosedCell
  exact ⟨Subtype.val⟩

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E]
variable {N : Geometry.SimplicialComplex ℝ E} [Finite N.faces]
variable {D U : Set E} {r : (Fin 3 → ℝ) → E}

theorem simplexPrismHomeomorph_one_apply
    {B : Set E} {f : (Fin 3 → ℝ) × ℝ → E}
    (hf : IsPLHomeomorphOn f (stdSimplex ℝ (Fin 3) ×ˢ Icc (-1 : ℝ) 1) B)
    (z : CoreBall) :
    (simplexPrismHomeomorph hf (1, z) : E) =
      f ((simplexClosedCellHomeomorph.symm
        (closedCellBallHomeomorph.symm z) : Fin 3 → ℝ), 1) := by
  change f (_, ((iccHomeoI (-1 : ℝ) 1 (by norm_num)).symm 1 : ℝ)) = _
  rw [iccHomeoI_symm_apply_coe]
  norm_num
  rfl

theorem component_subset_cut
    (d : InteriorCompressionGoal.ActualInteriorCompressionData N D U r)
    (c : ConnectedComponents d.cut.space) :
    (connectedComponentComplex d.cut c).space ⊆ d.cut.space := by
  intro x hx
  exact (iUnion_connectedComponentComplex_space d.cut).subset (mem_iUnion.mpr ⟨c, hx⟩)

theorem component_isClosed
    (d : InteriorCompressionGoal.ActualInteriorCompressionData N D U r)
    (c : ConnectedComponents d.cut.space) :
    IsClosed (connectedComponentComplex d.cut c).space := by
  letI : Finite d.cut.faces := d.finite_faces.to_subtype
  letI : Finite (connectedComponentComplex d.cut c).faces :=
    (connectedComponentComplex_faces_finite d.cut c).to_subtype
  exact (isPolyhedron_space _).isClosed

/-- Actual lower and upper caps supply components accounting for every point
of the cut. The selected components may coincide. -/
theorem exists_actual_end_components
    (hNc : IsConnected N.space)
    (d : InteriorCompressionGoal.ActualInteriorCompressionData N D U r) :
    ∃ c₀ c₁ : ConnectedComponents d.cut.space,
      (∀ z : CoreBall, (simplexPrismHomeomorph d.prism_homeomorph (0, z) : E) ∈
        (connectedComponentComplex d.cut c₀).space) ∧
      (∀ z : CoreBall, (simplexPrismHomeomorph d.prism_homeomorph (1, z) : E) ∈
        (connectedComponentComplex d.cut c₁).space) ∧
      ∀ c : ConnectedComponents d.cut.space, c = c₀ ∨ c = c₁ := by
  letI : Finite d.cut.faces := d.finite_faces.to_subtype
  obtain ⟨c₀, c₁, h₀, h₁, hall⟩ :=
    InteriorCutComponents.exists_two_components_of_actual_prism d.cut hNc
      d.restoration.symm d.prism_homeomorph d.intersection_eq
  refine ⟨c₀, c₁, ?_, ?_, hall⟩
  · intro z
    rw [simplexPrismHomeomorph_zero_apply]
    let s := simplexClosedCellHomeomorph.symm (closedCellBallHomeomorph.symm z)
    exact h₀ ⟨(s.val, -1), ⟨s.property, rfl⟩, rfl⟩
  · intro z
    rw [simplexPrismHomeomorph_one_apply]
    let s := simplexClosedCellHomeomorph.symm (closedCellBallHomeomorph.symm z)
    exact h₁ ⟨(s.val, 1), ⟨s.property, rfl⟩, rfl⟩

/-- Any two distinct components containing the original end caps already
exhaust the cut; no third component is silently discarded. -/
theorem all_components_of_actual_caps
    (hNc : IsConnected N.space)
    (d : InteriorCompressionGoal.ActualInteriorCompressionData N D U r)
    (c₀ c₁ : ConnectedComponents d.cut.space)
    (h₀ : ∀ z : CoreBall, (simplexPrismHomeomorph d.prism_homeomorph (0, z) : E) ∈
      (connectedComponentComplex d.cut c₀).space)
    (h₁ : ∀ z : CoreBall, (simplexPrismHomeomorph d.prism_homeomorph (1, z) : E) ∈
      (connectedComponentComplex d.cut c₁).space) :
    ∀ c : ConnectedComponents d.cut.space, c = c₀ ∨ c = c₁ := by
  obtain ⟨a₀, a₁, ha₀, ha₁, hall⟩ := exists_actual_end_components hNc d
  let z : CoreBall := ⟨0, by simp⟩
  have heq₀ : a₀ = c₀ := by
    by_contra hne
    exact disjoint_left.mp (pairwise_disjoint_connectedComponentComplex_space d.cut hne)
      (ha₀ z) (h₀ z)
  have heq₁ : a₁ = c₁ := by
    by_contra hne
    exact disjoint_left.mp (pairwise_disjoint_connectedComponentComplex_space d.cut hne)
      (ha₁ z) (h₁ z)
  simpa only [heq₀, heq₁] using hall

theorem cut_eq_union_of_actual_caps
    (hNc : IsConnected N.space)
    (d : InteriorCompressionGoal.ActualInteriorCompressionData N D U r)
    (c₀ c₁ : ConnectedComponents d.cut.space)
    (h₀ : ∀ z : CoreBall, (simplexPrismHomeomorph d.prism_homeomorph (0, z) : E) ∈
      (connectedComponentComplex d.cut c₀).space)
    (h₁ : ∀ z : CoreBall, (simplexPrismHomeomorph d.prism_homeomorph (1, z) : E) ∈
      (connectedComponentComplex d.cut c₁).space) :
    d.cut.space = (connectedComponentComplex d.cut c₀).space ∪
      (connectedComponentComplex d.cut c₁).space := by
  apply Subset.antisymm
  · intro x hx
    have hx' := (iUnion_connectedComponentComplex_space d.cut).symm.subset hx
    obtain ⟨c, hc⟩ := mem_iUnion.mp hx'
    rcases all_components_of_actual_caps hNc d c₀ c₁ h₀ h₁ c with rfl | rfl
    · exact Or.inl hc
    · exact Or.inr hc
  · exact union_subset (component_subset_cut d c₀) (component_subset_cut d c₁)

theorem exact_component_cap_traces
    (d : InteriorCompressionGoal.ActualInteriorCompressionData N D U r)
    (c₀ c₁ : ConnectedComponents d.cut.space) (hne : c₀ ≠ c₁)
    (h₀ : ∀ z : CoreBall, (simplexPrismHomeomorph d.prism_homeomorph (0, z) : E) ∈
      (connectedComponentComplex d.cut c₀).space)
    (h₁ : ∀ z : CoreBall, (simplexPrismHomeomorph d.prism_homeomorph (1, z) : E) ∈
      (connectedComponentComplex d.cut c₁).space) :
    (∀ p : HandlePrism, (simplexPrismHomeomorph d.prism_homeomorph p : E) ∈
      (connectedComponentComplex d.cut c₀).space ↔ p.1 = 0) ∧
    (∀ p : HandlePrism, (simplexPrismHomeomorph d.prism_homeomorph p : E) ∈
      (connectedComponentComplex d.cut c₁).space ↔ p.1 = 1) := by
  have hdis := pairwise_disjoint_connectedComponentComplex_space d.cut hne
  constructor
  · intro p
    constructor
    · intro hp
      rcases (InteriorHandlePi1.simplexPrism_mem_cut_iff
        d.prism_homeomorph d.intersection_eq p).mp (component_subset_cut d c₀ hp) with ht | ht
      · exact ht
      · have heq : p = (1, p.2) := Prod.ext ht rfl
        exact False.elim (disjoint_left.mp hdis hp (heq.symm ▸ h₁ p.2))
    · intro ht
      have heq : p = (0, p.2) := Prod.ext ht rfl
      exact heq.symm ▸ h₀ p.2
  · intro p
    constructor
    · intro hp
      rcases (InteriorHandlePi1.simplexPrism_mem_cut_iff
        d.prism_homeomorph d.intersection_eq p).mp (component_subset_cut d c₁ hp) with ht | ht
      · have heq : p = (0, p.2) := Prod.ext ht rfl
        exact False.elim (disjoint_left.mp hdis (heq.symm ▸ h₀ p.2) hp)
      · exact ht
    · intro ht
      have heq : p = (1, p.2) := Prod.ext ht rfl
      exact heq.symm ▸ h₁ p.2

end RauzyN4.ActualCutComponentPair
