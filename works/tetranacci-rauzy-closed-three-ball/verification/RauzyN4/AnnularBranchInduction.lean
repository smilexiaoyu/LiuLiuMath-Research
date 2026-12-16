import RauzyN4.AnnularNormalStage
import RauzyN4.AnnularFiniteBranches
import RauzyN4.AnnularBranchRecount

/-!
Finite elimination on the actual rebuilt connected-component count.
Each iteration reconstructs the finite singular locus from the new
normal surface map.  The recount theorem compares that actual locus
with the literal surviving old components, so triangulation choices
cannot reset or conceal the strictly decreasing natural number.
-/

noncomputable section
open Set Topology Classical
open scoped ContinuousMap
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear

namespace RauzyN4.AnnularElimination

open AnnularNormalization AnnularFiniteBranches

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2800000

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

theorem exists_stage_branches
    (L : Geometry.SimplicialComplex ℝ E) [Finite L.faces]
    (hL : IsCombinatorialManifold 3 L) :
    letI := combinatorialChartedSpace L hL
    ∀ {Bd B W : Set L.space} {γ : C(Circle, L.space)} (S : Stage Bd B W γ),
      Nonempty (Data (Subtype.val '' doublePointSet (⇑S.map) S.map.domain)
        (Subtype.val '' Bd)) := by
  letI := combinatorialChartedSpace L hL
  intro Bd B W γ S
  have himage : (⇑S.map) '' S.map.domain ∩ Bd = range S.map.boundary := by
    rw [S.boundary_range_eq]
    ext y
    constructor
    · rintro ⟨⟨x, hx, rfl⟩, hxB⟩
      exact ⟨x, S.proper.subset ⟨hx, hxB⟩, rfl⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨⟨x, S.map.frontier_subset_domain hx, rfl⟩,
        (S.proper.symm.subset hx).2⟩
  exact exists_actual_finite_branches L hL S.map Bd S.locallyInjective himage S.normal

/-- The only local input here is a literal strict deletion of old
branches.  Actual component reconstruction and finite termination are
proved here, rather than supplied with the local surgery. -/
theorem exists_nonsingular_stage_preserving
    (L : Geometry.SimplicialComplex ℝ E) [Finite L.faces]
    (hL : IsCombinatorialManifold 3 L) :
    letI := combinatorialChartedSpace L hL
    ∀ {Bd B W : Set L.space} {γ : C(Circle, L.space)}
      (Q : Stage Bd B W γ → Prop),
      (∀ (S : Stage Bd B W γ), Q S → ∀
        (T : Data (Subtype.val '' doublePointSet (⇑S.map) S.map.domain)
          (Subtype.val '' Bd)),
        Nat.card T.Branch ≠ 0 →
        ∃ (S' : Stage Bd B W γ) (J : Finset T.Branch),
          Q S' ∧ J.card < Fintype.card T.Branch ∧
          doublePointSet (⇑S'.map) S'.map.domain =
            ⋃ c ∈ J, T.inCarrier L.space c) →
      ∀ S : Stage Bd B W γ, Q S →
        ∃ S' : Stage Bd B W γ, Q S' ∧ doublePointSet (⇑S'.map) S'.map.domain = ∅ := by
  letI := combinatorialChartedSpace L hL
  intro Bd B W γ Q hstep S₀ hS₀
  have aux : ∀ n : ℕ, ∀ (S : Stage Bd B W γ), Q S → ∀
      (T : Data (Subtype.val '' doublePointSet (⇑S.map) S.map.domain)
        (Subtype.val '' Bd)),
      Nat.card T.Branch = n →
      ∃ S' : Stage Bd B W γ, Q S' ∧ doublePointSet (⇑S'.map) S'.map.domain = ∅ := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro S hS T hn
      by_cases hz : Nat.card T.Branch = 0
      · refine ⟨S, hS, ?_⟩
        have hemp := T.space_eq_empty_of_branch_card_zero hz
        apply eq_empty_iff_forall_notMem.mpr
        intro y hy
        have hval : (y : E) ∈ (Subtype.val '' doublePointSet (⇑S.map) S.map.domain) :=
          ⟨y, hy, rfl⟩
        rw [hemp] at hval
        exact hval
      · obtain ⟨S', J, hS', hJ, hnew⟩ := hstep S hS T hz
        obtain ⟨T'⟩ := exists_stage_branches L hL S'
        have hSK : Subtype.val '' doublePointSet (⇑S.map) S.map.domain ⊆ L.space := by
          rintro y ⟨x, hx, rfl⟩
          exact x.property
        have hnewAmbient : Subtype.val '' doublePointSet (⇑S'.map) S'.map.domain =
            ⋃ c ∈ J, T.carrier c := by
          rw [hnew, image_iUnion]
          simp only [image_iUnion, T.image_inCarrier hSK]
        have hcount : Nat.card T'.Branch < Nat.card T.Branch :=
          T.branch_card_lt_of_eq_strict_subfamily T' J hnewAmbient hJ
        exact ih (Nat.card T'.Branch) (hn ▸ hcount) S' hS' T' rfl
  obtain ⟨T₀⟩ := exists_stage_branches L hL S₀
  exact aux (Nat.card T₀.Branch) S₀ hS₀ T₀ rfl

/-- The unmarked specialization keeps the complete geometric stage
invariants while requiring no additional invariant. -/
theorem exists_nonsingular_stage_of_strict_deletion
    (L : Geometry.SimplicialComplex ℝ E) [Finite L.faces]
    (hL : IsCombinatorialManifold 3 L) :
    letI := combinatorialChartedSpace L hL
    ∀ {Bd B W : Set L.space} {γ : C(Circle, L.space)},
      (∀ (S : Stage Bd B W γ)
        (T : Data (Subtype.val '' doublePointSet (⇑S.map) S.map.domain)
          (Subtype.val '' Bd)),
        Nat.card T.Branch ≠ 0 →
        ∃ (S' : Stage Bd B W γ) (J : Finset T.Branch),
          J.card < Fintype.card T.Branch ∧
          doublePointSet (⇑S'.map) S'.map.domain =
            ⋃ c ∈ J, T.inCarrier L.space c) →
      ∀ S : Stage Bd B W γ,
        ∃ S' : Stage Bd B W γ, doublePointSet (⇑S'.map) S'.map.domain = ∅ := by
  letI := combinatorialChartedSpace L hL
  intro Bd B W γ hstep S
  obtain ⟨S', _, hzero⟩ := exists_nonsingular_stage_preserving L hL
    (fun _ : Stage Bd B W γ => True) (by
      intro T _ U hU
      obtain ⟨T', J, hJ, hnew⟩ := hstep T U hU
      exact ⟨T', J, True.intro, hJ, hnew⟩) S True.intro
  exact ⟨S', hzero⟩

end RauzyN4.AnnularElimination
