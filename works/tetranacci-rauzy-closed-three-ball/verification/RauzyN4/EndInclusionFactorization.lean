import RauzyN4.CompletionEndCapture

/-! Literal factorization of the original subset inclusion through the
selected open end. Product-end reduction requires an explicitly supplied
actual product homeomorphism; its existence is NOT proved here. -/
noncomputable section
open Set Topology Classical
open scoped ContinuousMap
namespace RauzyN4.EndInclusionFactorization
open CompletionGluing DifferentialGeometry.Topology
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2000000
universe u v
variable {E : Type u} [TopologicalSpace E] {A U : Set E}

def localInclusion (hAU : A ⊆ U) : C(↥A, ↥U) :=
  ⟨Set.inclusion hAU, continuous_inclusion _⟩

def endInclusion (c : Completion ↥U) (V : Set c.Carrier) :
    C(↥(c.inclusion ⁻¹' V), ↥U) :=
  ⟨Subtype.val, continuous_subtype_val⟩

def liftToEnd (hAU : A ⊆ U) (c : Completion ↥U) (V : Set c.Carrier)
    (hV : ∀ a : ↥A, c.inclusion (Set.inclusion hAU a) ∈ V) :
    C(↥A, ↥(c.inclusion ⁻¹' V)) :=
  ⟨fun a => ⟨Set.inclusion hAU a, hV a⟩,
    (continuous_inclusion hAU).subtype_mk _⟩

theorem liftToEnd_pointwise (hAU : A ⊆ U) (c : Completion ↥U) (V : Set c.Carrier)
    (hV : ∀ a : ↥A, c.inclusion (Set.inclusion hAU a) ∈ V) (a : ↥A) :
    ((liftToEnd hAU c V hV a).val : E) = a.val := rfl

theorem actual_inclusion_factorization (hAU : A ⊆ U) (c : Completion ↥U)
    (V : Set c.Carrier) (hV : ∀ a : ↥A, c.inclusion (Set.inclusion hAU a) ∈ V) :
    (endInclusion c V).comp (liftToEnd hAU c V hV) = localInclusion hAU := rfl

theorem actual_pi1_factorization (hAU : A ⊆ U) (c : Completion ↥U)
    (V : Set c.Carrier) (hV : ∀ a : ↥A, c.inclusion (Set.inclusion hAU a) ∈ V)
    (a : ↥A) :
    (FundamentalGroup.map (endInclusion c V) (liftToEnd hAU c V hV a)).comp
      (FundamentalGroup.map (liftToEnd hAU c V hV) a) =
      FundamentalGroup.map (localInclusion hAU) a := by
  ext g
  induction g using Path.Homotopic.Quotient.ind with
  | mk p => rfl

/-- The first factor is the actual end-coordinate projection, not an arbitrary
group homomorphism with the right codomain. The final map is the SAME original
subset inclusion at the SAME original basepoint. -/
theorem product_end_pi1_factorization (hAU : A ⊆ U) (c : Completion ↥U)
    (V : Set c.Carrier) (hV : ∀ a : ↥A, c.inclusion (Set.inclusion hAU a) ∈ V)
    {S : Type v} [TopologicalSpace S]
    (e : ↥(c.inclusion ⁻¹' V) ≃ₜ (ℝ × S)) (a : ↥A) :
    ∃ ψ : FundamentalGroup S (e (liftToEnd hAU c V hV a)).2 →*
        FundamentalGroup ↥U (Set.inclusion hAU a),
      ψ.comp (FundamentalGroup.map
        (ContinuousMap.snd.comp ((⟨e, e.continuous⟩ : C(_, ℝ × S)).comp
          (liftToEnd hAU c V hV))) a) =
        FundamentalGroup.map (localInclusion hAU) a := by
  let z := liftToEnd hAU c V hV a
  let E₁ := fundamentalGroupMulEquivOfHomotopyEquiv e.toHomotopyEquiv z (e z) rfl
  let E₂ := fundamentalGroupProdRightEquivOfSimplyConnected (e z).1 (e z).2
  let H := E₁.trans E₂
  let φ := H.toMonoidHom.comp (FundamentalGroup.map (liftToEnd hAU c V hV) a)
  let ψ := (FundamentalGroup.map (endInclusion c V) z).comp H.symm.toMonoidHom
  have hE₁ (g : FundamentalGroup ↥(c.inclusion ⁻¹' V) z) :
      E₁ g = FundamentalGroup.map (⟨e, e.continuous⟩ : C(_, ℝ × S)) z g := by
    change FundamentalGroup.mapOfEq (⟨e, e.continuous⟩ : C(_, ℝ × S)) rfl g = _
    rw [FundamentalGroup.mapOfEq_apply, Path.Homotopic.Quotient.cast_rfl_rfl]
    rfl
  have hφ : φ = FundamentalGroup.map
      (ContinuousMap.snd.comp ((⟨e, e.continuous⟩ : C(_, ℝ × S)).comp
        (liftToEnd hAU c V hV))) a := by
    ext g
    change E₂ (E₁ (FundamentalGroup.map (liftToEnd hAU c V hV) a g)) = _
    rw [hE₁]
    induction g using Path.Homotopic.Quotient.ind with
    | mk p => rfl
  refine ⟨ψ, ?_⟩
  rw [← hφ]
  ext g
  change FundamentalGroup.map (endInclusion c V) z
    (H.symm (H (FundamentalGroup.map (liftToEnd hAU c V hV) a g))) = _
  rw [H.symm_apply_apply]
  exact congrArg (fun f => f g) (actual_pi1_factorization hAU c V hV a)

end RauzyN4.EndInclusionFactorization
