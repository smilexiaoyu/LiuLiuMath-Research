import RauzyN4.OriginalRootPunctureFiniteStageRealizationConsequences

/-! One original compact carrier, one avoiding coface cover, and one subdivision
threshold for every generator of finitely many entire source stages. The
common target is constructed before passing to homology. No nesting of covers
is inferred from a numerical depth bound. -/
noncomputable section
open Set CategoryTheory AlgebraicTopology ContinuousMap Module
open DifferentialGeometry.Topology
namespace RauzyN4.PunctureGeometry.UniformStage
set_option autoImplicit false
set_option maxHeartbeats 10000000
variable {r : Fin 12} {x : rootContact r}
variable {J : Type} [Finite J] (ns : J → ℕ)

abbrev FamilyGenerator := (j : J) × StageGenerator r x (ns j)

def familyDegree (g : FamilyGenerator (r := r) (x := x) ns) : ℕ :=
  generatorDegree g.2

def familyRealization (g : FamilyGenerator (r := r) (x := x) ns) :
    (integralSingularChains (Puncture r x)).X (familyDegree ns g) :=
  realizedGenerator g.2

abbrev CommonStageData (floor : ℕ) :=
  UniformSmallFamily (familyDegree (r := r) (x := x) ns) (familyRealization ns) floor

def commonStageData (floor : ℕ) : CommonStageData (r := r) (x := x) ns floor :=
  uniformSmallFamily (familyDegree ns) (familyRealization ns) floor

variable {ns} {floor : ℕ}

def CommonStageData.atStage (E : CommonStageData (r := r) (x := x) ns floor)
    (j : J) : StageData r x (ns j) floor where
  carrier := E.carrier
  compact := E.compact
  carried g := E.carried ⟨j,g⟩
  coverData := E.coverData
  depth_ge := E.depth_ge
  threshold := E.threshold
  small k hk g := E.small k hk ⟨j,g⟩

abbrev commonTargetDepth (E : CommonStageData (r := r) (x := x) ns floor) : ℕ :=
  E.coverData.HitDepth

def commonTransition0 (E : CommonStageData (r := r) (x := x) ns floor)
    (k : ℕ) (j : J) : HitC0 r x (ns j) →ₗ[ℤ] HitC0 r x (commonTargetDepth E) :=
  transition0 (E.atStage j) k

def commonTransition1 (E : CommonStageData (r := r) (x := x) ns floor)
    (k : ℕ) (j : J) : HitC1 r x (ns j) →ₗ[ℤ] HitC1 r x (commonTargetDepth E) :=
  transition1 (E.atStage j) k

def commonTransition2 (E : CommonStageData (r := r) (x := x) ns floor)
    (k : ℕ) (j : J) : HitC2 r x (ns j) →ₗ[ℤ] HitC2 r x (commonTargetDepth E) :=
  transition2 (E.atStage j) k

theorem commonTransition_d1 (E : CommonStageData (r := r) (x := x) ns floor)
    (k : ℕ) (hk : E.threshold ≤ k) (j : J) (c : HitC1 r x (ns j)) :
    DowkerOne.d1 (HitRelation r x (commonTargetDepth E)) (commonTransition1 E k j c) =
      commonTransition0 E k j (DowkerOne.d1 (HitRelation r x (ns j)) c) :=
  transition_d1 (E.atStage j) k hk c

theorem commonTransition_d2 (E : CommonStageData (r := r) (x := x) ns floor)
    (k : ℕ) (hk : E.threshold ≤ k) (j : J) (c : HitC2 r x (ns j)) :
    DowkerOne.d2 (HitRelation r x (commonTargetDepth E)) (commonTransition2 E k j c) =
      commonTransition1 E k j (DowkerOne.d2 (HitRelation r x (ns j)) c) :=
  transition_d2 (E.atStage j) k hk c

def commonTransitionH1 (E : CommonStageData (r := r) (x := x) ns floor)
    (k : ℕ) (hk : E.threshold ≤ k) (j : J) :
    hitSimplicialH1 r x (ns j) →ₗ[ℤ] hitSimplicialH1 r x (commonTargetDepth E) :=
  transitionH1 (E.atStage j) k hk

theorem commonTransition_realization (E : CommonStageData (r := r) (x := x) ns floor)
    (k : ℕ) (hk : E.threshold ≤ k) (j : J) :
    (hitNerveToSingularH1 r x (commonTargetDepth E)).comp (commonTransitionH1 E k hk j) =
      hitNerveToSingularH1 r x (ns j) :=
  transitionH1_realization_square (E.atStage j) k hk

theorem commonTargetDepth_ge (E : CommonStageData (r := r) (x := x) ns floor) :
    floor ≤ commonTargetDepth E := by
  have h := E.depth_ge
  change floor ≤ 16 * E.coverData.depth
  omega

/-- Finite empty families are allowed. The same chosen coverage and threshold
serve all the sources, not merely finitely many selected homology classes. -/
theorem simultaneous_stage_data_exists (r : Fin 12) (x : rootContact r)
    {J : Type} [Finite J] (ns : J → ℕ) (lower : ℕ) :
    ∃ E : CommonStageData (r := r) (x := x) ns lower,
      lower ≤ commonTargetDepth E ∧
      ∀ j, (hitNerveToSingularH1 r x (commonTargetDepth E)).comp
        (commonTransitionH1 E E.threshold le_rfl j) = hitNerveToSingularH1 r x (ns j) := by
  let E := commonStageData (r := r) (x := x) ns lower
  exact ⟨E,commonTargetDepth_ge E,fun j => commonTransition_realization E E.threshold le_rfl j⟩

end RauzyN4.PunctureGeometry.UniformStage
