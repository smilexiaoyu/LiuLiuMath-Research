import RauzyN4.FrozenExteriorSaturationGoal
import RauzyN4.ExteriorBoundaryComplexity
import RauzyN4.ExteriorQuotientKernelTrace

/-! Finite actual exterior compression in one fixed original ambient set.

The terminal core is constructed by well-founded descent, rather than being
supplied as an extra premise. Every step is the actual exterior two-handle
and every group map below is the literal inclusion at the original point.
-/

noncomputable section
open Set Topology Classical
open scoped ContinuousMap
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear

namespace RauzyN4.ExteriorSaturationCertified

open ExteriorSaturationGoal
set_option autoImplicit false
set_option Elab.async false

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {U : Set E}

/-- Package the actual enlarged complex without changing its carrier. -/
def handleCore (C : CoreIn U) (e : EssentialExteriorDisk C)
    (d : ExteriorHandleGoal.ActualExteriorHandleData C.complex
      e.disk U e.parametrization) : CoreIn U where
  complex := d.complex
  finite_faces := d.finite_faces
  manifold := d.manifold
  connected := by rw [d.union_eq]; exact d.connected
  inside := by rw [d.union_eq]; exact d.union_inside

theorem actual_step_strict (hdim : Module.finrank ℝ E = 3)
    {next current : CoreIn U} (h : ActualExteriorStep next current) :
    cost next < cost current := by
  obtain ⟨e, d, hnext⟩ := h
  have hlt := ExteriorBoundaryComplexity.actual_exterior_boundary_complexity_strict
    current.complex current.manifold hdim e.disk U e.parametrization d
    e.component e.rim e.essential
  simpa only [cost, hnext] using hlt

theorem actual_steps_wellFounded (hdim : Module.finrank ℝ E = 3) :
    WellFounded (ActualExteriorStep (U := U)) := by
  apply Subrelation.wf (r := fun A B : CoreIn U => cost A < cost B) ?_
    (measure (cost (U := U))).wf
  intro A B h
  exact actual_step_strict hdim h

theorem actual_step_mono {next current : CoreIn U}
    (h : ActualExteriorStep next current) : current.carrier ⊆ next.carrier := by
  obtain ⟨e, d, hnext⟩ := h
  intro x hx
  change x ∈ next.complex.space
  rw [hnext, d.union_eq]
  exact Or.inl hx

theorem actual_trace_mono {A B : CoreIn U} {n : ℕ}
    (h : ActualExteriorTrace A B n) : A.carrier ⊆ B.carrier := by
  induction h with
  | refl C => exact Subset.rfl
  | cons hs ht ih => exact (actual_step_mono hs).trans ih

theorem actual_trace_length_add_final_le_initial
    (hdim : Module.finrank ℝ E = 3) {A B : CoreIn U} {n : ℕ}
    (h : ActualExteriorTrace A B n) : n + cost B ≤ cost A := by
  induction h with
  | refl C => simp
  | cons hs ht ih =>
    have hs' := actual_step_strict hdim hs
    omega

/-- Any essential exterior disk produces a genuine next state in this U. -/
theorem exists_actual_step (hU : IsOpen U) (hdim : Module.finrank ℝ E = 3)
    (C : CoreIn U) (e : EssentialExteriorDisk C) :
    ∃ R : CoreIn U, ActualExteriorStep R C := by
  obtain ⟨d⟩ := ExteriorHandleCertified.actual_exterior_handle
    C.complex C.manifold C.connected hdim e.component e.disk U
    e.parametrization e.homeomorph e.intersection e.rim hU e.inside C.inside
  exact ⟨handleCore C e d, e, d, rfl⟩

/-- Construct a finite actual trace ending with no essential exterior disk.
The alternative is resolved at every state by classical choice; the genuine
boundary cost, not an assigned step counter, proves termination. -/
theorem exists_terminal (hU : IsOpen U) (hdim : Module.finrank ℝ E = 3)
    (C : CoreIn U) :
    ∃ (n : ℕ) (R : CoreIn U), ActualExteriorTrace C R n ∧ ExteriorSaturated R := by
  apply (actual_steps_wellFounded (U := U) hdim).induction C
  intro A ih
  by_cases hsat : ExteriorSaturated A
  · exact ⟨0, A, ActualExteriorTrace.refl A, hsat⟩
  · have he : Nonempty (EssentialExteriorDisk A) := by
      simpa only [ExteriorSaturated, not_not] using hsat
    obtain ⟨e⟩ := he
    obtain ⟨B, hBA⟩ := exists_actual_step hU hdim A e
    obtain ⟨n, R, htrace, hterminal⟩ := ih B hBA
    exact ⟨n + 1, R, ActualExteriorTrace.cons hBA htrace, hterminal⟩

/-- Composition of the actual inclusions, at the same original basepoint. -/
theorem inclusion_map_comp {X Y Z : Set E}
    (hXY : X ⊆ Y) (hYZ : Y ⊆ Z) (b : X) :
    (FundamentalGroup.map (ContinuousMap.inclusion hYZ) (Set.inclusion hXY b)).comp
      (FundamentalGroup.map (ContinuousMap.inclusion hXY) b) =
      FundamentalGroup.map (ContinuousMap.inclusion (hXY.trans hYZ)) b := by
  ext g
  induction g using Path.Homotopic.Quotient.ind with
  | mk p => rfl

theorem actual_step_surjective {next current : CoreIn U}
    (h : ActualExteriorStep next current) (b : current.carrier) :
    Function.Surjective (FundamentalGroup.map
      (ContinuousMap.inclusion (actual_step_mono h)) b) := by
  obtain ⟨e, d, hnext⟩ := h
  have hspace : next.carrier = current.carrier ∪ d.ball := by
    change next.complex.space = current.complex.space ∪ d.ball
    rw [hnext, d.union_eq]
  have transport : ∀ (Y : Set E), Y = current.carrier ∪ d.ball →
      ∀ hsub : current.carrier ⊆ Y,
        Function.Surjective (FundamentalGroup.map (ContinuousMap.inclusion hsub) b) := by
    intro Y hY hsub
    subst Y
    exact d.surjective b
  exact transport next.carrier hspace _

/-- The whole finite trace remains a quotient via the literal inclusion. -/
theorem actual_trace_surjective {A B : CoreIn U} {n : ℕ}
    (h : ActualExteriorTrace A B n) (b : A.carrier) :
    Function.Surjective (FundamentalGroup.map
      (ContinuousMap.inclusion (actual_trace_mono h)) b) := by
  induction h with
  | refl C =>
    intro g
    refine ⟨g, ?_⟩
    induction g using Path.Homotopic.Quotient.ind with
    | mk p => rfl
  | @cons A B C n hs ht ih =>
    have hAB := actual_step_mono hs
    have hBC := actual_trace_mono ht
    have hs' := actual_step_surjective hs b
    have ht' := ih (Set.inclusion hAB b)
    have hcomp := inclusion_map_comp hAB hBC b
    rw [← hcomp]
    exact ht'.comp hs'

/-- The independent strict-descent goal, with no added hypotheses. -/
theorem original_complexity_goal : FrozenExteriorComplexityGoal (E := E) := by
  intro N instN hN hdim D U r d c hboundary hnon
  exact ExteriorBoundaryComplexity.actual_exterior_boundary_complexity_strict
    N hN hdim D U r d c hboundary hnon

/-- The independently frozen finite saturation theorem, including actual
source maps, the unchanged ambient image, and the exact remaining kernel. -/
theorem actual_exterior_saturation : FrozenExteriorSaturationGoal (E := E) := by
  intro U hU hdim C
  obtain ⟨n, R, htrace, hterminal⟩ := exists_terminal hU hdim C
  let hCR : C.carrier ⊆ R.carrier := actual_trace_mono htrace
  refine ⟨n, R, hCR, htrace, hterminal,
    actual_trace_length_add_final_le_initial hdim htrace, ?_⟩
  intro b
  dsimp only
  let q := FundamentalGroup.map (ContinuousMap.inclusion hCR) b
  let α := FundamentalGroup.map (ContinuousMap.inclusion C.inside) b
  let β := FundamentalGroup.map (ContinuousMap.inclusion R.inside)
    (Set.inclusion hCR b)
  have hq : Function.Surjective q := actual_trace_surjective htrace b
  have hcomm : β.comp q = α := inclusion_map_comp hCR R.inside b
  exact ⟨hq, hcomm,
    ExteriorQuotientKernelTrace.range_eq_of_surjective_square q α β hq hcomm,
    ExteriorQuotientKernelTrace.ker_eq_image_of_surjective_square q α β hq hcomm,
    ExteriorQuotientKernelTrace.isPerfect_kernel_of_surjective_square q α β hq hcomm⟩

/-- A generating original core stays generating after the actual trace. -/
theorem actual_trace_preserves_generation {A B : CoreIn U} {n : ℕ}
    (h : ActualExteriorTrace A B n) (b : A.carrier)
    (hgen : Function.Surjective (FundamentalGroup.map
      (ContinuousMap.inclusion A.inside) b)) :
    Function.Surjective (FundamentalGroup.map (ContinuousMap.inclusion B.inside)
      (Set.inclusion (actual_trace_mono h) b)) := by
  intro z
  obtain ⟨g, hg⟩ := hgen z
  refine ⟨FundamentalGroup.map
    (ContinuousMap.inclusion (actual_trace_mono h)) b g, ?_⟩
  exact (DFunLike.congr_fun
    (inclusion_map_comp (actual_trace_mono h) B.inside b) g).trans hg

end RauzyN4.ExteriorSaturationCertified
