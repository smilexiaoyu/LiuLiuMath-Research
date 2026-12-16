import RauzyN4.BingLocalComplementSecondHomology
import RauzyN4.BingOpenSetLocalHomologySphereNullity
import RauzyN4.BingLocalComponentFundamentalGroup
import DifferentialGeometry.Topology.Homotopy.SphereFilling
import DifferentialGeometry.Topology.FundamentalGroup.Sphere
import Mathlib.Tactic

/-!
Research integration candidate, pending completion and native validation of
the independent local-complement homology producer and all its dependencies.
This module is not part of the current B14 48-module scope.

Only the original sphere embedding and its original small-circle filling
condition are inputs.  Local H2 vanishing, local pi-one vanishing, the
covering lift, sphere nullhomotopy, and the full closed-three-ball extension
are produced by the actual theorems imported above.  Every extension fixes
the complete original sphere boundary parameter.
-/

noncomputable section

open Set Topology Metric
open DifferentialGeometry.Topology
open scoped ContinuousMap

namespace RauzyN4.BingOriginalSmallSphereFilling

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2400000

/-- One radius, chosen before all centers, local components and sphere maps,
fills every sphere in a small local component inside its corresponding
larger local component, by an actual closed Euclidean three-ball map. -/
theorem exists_uniform_local_component_ball_sphere_filling
    (e : C(↥(sphere (0 : EuclideanSpace ℝ (Fin 3)) 1), EuclideanSpace ℝ (Fin 3)))
    (he : IsEmbedding e)
    (hfill : BingCircleControl.SmallCircleFilling (range e)ᶜ)
    {epsilon : ℝ} (hepsilon : 0 < epsilon) :
    ∃ delta : ℝ, 0 < delta ∧ delta ≤ epsilon ∧
      ∀ c x : EuclideanSpace ℝ (Fin 3),
        ∀ gamma : C(↥(sphere (0 : EuclideanSpace ℝ (Fin 3)) 1), EuclideanSpace ℝ (Fin 3)),
          range gamma ⊆ connectedComponentIn ((range e)ᶜ ∩ ball c delta) x →
            ∃ F : C(↥(closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1), EuclideanSpace ℝ (Fin 3)),
              F.comp (ContinuousMap.inclusion sphere_subset_closedBall) = gamma ∧
              range F ⊆ connectedComponentIn ((range e)ᶜ ∩ ball c epsilon) x := by
  classical
  letI : SimplyConnectedSpace ↥(sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    sphereTwoSimplyConnectedSpace
  let z₀ : ↥(sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) := Classical.choice inferInstance
  obtain ⟨r₀, hr₀, hH₂⟩ :=
    BingLocalComplementSecondHomology.exists_uniform_radius_component_second_homology_subsingleton
      e he
  let eta : ℝ := min epsilon (r₀ / 2)
  have heta : 0 < eta := lt_min hepsilon (half_pos hr₀)
  have hetaE : eta ≤ epsilon := min_le_left _ _
  have hetaR : eta < r₀ := lt_of_le_of_lt (min_le_right _ _) (by linarith)
  obtain ⟨delta, hde, hd, hπ₁⟩ :=
    BingLocalComponentFundamentalGroup.exists_uniform_component_ball_fundamentalGroup_map_eq_one
      hfill heta
  have hdR : delta < r₀ := hde.trans_lt hetaR
  refine ⟨delta, hd, hde.trans hetaE, ?_⟩
  intro c x gamma hgamma
  let U : Set (EuclideanSpace ℝ (Fin 3)) := (range e)ᶜ
  let T₀ : Set (EuclideanSpace ℝ (Fin 3)) := connectedComponentIn (U ∩ ball c delta) x
  let T₁ : Set (EuclideanSpace ℝ (Fin 3)) := connectedComponentIn (U ∩ ball c eta) x
  have hx₀ : x ∈ U ∩ ball c delta :=
    connectedComponentIn_nonempty_iff.mp ⟨gamma z₀, hgamma (mem_range_self z₀)⟩
  have hx₁ : x ∈ U ∩ ball c eta := ⟨hx₀.1, lt_of_lt_of_le hx₀.2 hde⟩
  have hUo : IsOpen U := (isCompact_range e.continuous).isClosed.isOpen_compl
  have hT₀o : IsOpen T₀ := (hUo.inter isOpen_ball).connectedComponentIn
  have hT₁o : IsOpen T₁ := (hUo.inter isOpen_ball).connectedComponentIn
  have hT₀c : IsConnected T₀ := isConnected_connectedComponentIn_iff.mpr hx₀
  have hT₁c : IsConnected T₁ := isConnected_connectedComponentIn_iff.mpr hx₁
  have hT : T₀ ⊆ T₁ := connectedComponentIn_mono x
    (fun _ hy => ⟨hy.1, lt_of_lt_of_le hy.2 hde⟩)
  let gamma₀ : C(↥(sphere (0 : EuclideanSpace ℝ (Fin 3)) 1), T₀) :=
    ⟨fun z => ⟨gamma z, hgamma ⟨z, rfl⟩⟩, gamma.continuous.subtype_mk _⟩
  let b : T₀ := gamma₀ z₀
  letI : Subsingleton (integralSingularHomology 2 T₀) := hH₂ delta hd hdR c x hx₀
  have hπ : ∀ g : FundamentalGroup T₀ b,
      FundamentalGroup.map (⟨Set.inclusion hT, continuous_inclusion hT⟩ : C(T₀, T₁)) b g = 1 := by
    intro g
    exact hπ₁ c x b g
  have hn :
      ((⟨Set.inclusion hT, continuous_inclusion hT⟩ : C(T₀, T₁)).comp gamma₀).Nullhomotopic :=
    BingOpenSetLocalHomologySphereNullity.nullhomotopic_inclusion_of_homology_two_eq_zero_and_fundamentalGroup_map_eq_one
      hT₀o hT₁o hT₀c hT₁c hT b (fun _ => Subsingleton.elim _ _) hπ gamma₀
  obtain ⟨D, hDtrace⟩ := exists_continuous_closedBall_of_nullhomotopic
    (E := EuclideanSpace ℝ (Fin 3)) hn
  let v₁ : C(T₁, EuclideanSpace ℝ (Fin 3)) := ⟨Subtype.val, continuous_subtype_val⟩
  refine ⟨v₁.comp D, ?_, ?_⟩
  · apply ContinuousMap.ext
    intro z
    exact congrArg
      (fun f : C(↥(sphere (0 : EuclideanSpace ℝ (Fin 3)) 1), T₁) => (f z : EuclideanSpace ℝ (Fin 3)))
      hDtrace
  · rintro y ⟨z, rfl⟩
    exact (connectedComponentIn_mono x
      (show U ∩ ball c eta ⊆ U ∩ ball c epsilon from
        fun _ hy => ⟨hy.1, lt_of_lt_of_le hy.2 hetaE⟩)) (D z).property

/-- The same radius works before every global complementary component and
every ambient center.  The entire three-ball stays in that original side
and in the specified larger ball. -/
theorem exists_uniform_component_ball_sphere_filling
    (e : C(↥(sphere (0 : EuclideanSpace ℝ (Fin 3)) 1), EuclideanSpace ℝ (Fin 3)))
    (he : IsEmbedding e)
    (hfill : BingCircleControl.SmallCircleFilling (range e)ᶜ)
    {epsilon : ℝ} (hepsilon : 0 < epsilon) :
    ∃ delta : ℝ, 0 < delta ∧ delta ≤ epsilon ∧
      ∀ c a : EuclideanSpace ℝ (Fin 3),
        ∀ gamma : C(↥(sphere (0 : EuclideanSpace ℝ (Fin 3)) 1), EuclideanSpace ℝ (Fin 3)),
          range gamma ⊆ connectedComponentIn (range e)ᶜ a ∩ ball c delta →
            ∃ F : C(↥(closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1), EuclideanSpace ℝ (Fin 3)),
              F.comp (ContinuousMap.inclusion sphere_subset_closedBall) = gamma ∧
              range F ⊆ connectedComponentIn (range e)ᶜ a ∩ ball c epsilon := by
  classical
  letI : SimplyConnectedSpace ↥(sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    sphereTwoSimplyConnectedSpace
  let z₀ : ↥(sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) := Classical.choice inferInstance
  obtain ⟨delta, hd, hde, hlocal⟩ :=
    exists_uniform_local_component_ball_sphere_filling e he hfill hepsilon
  refine ⟨delta, hd, hde, ?_⟩
  intro c a gamma hgamma
  have hgammaBall : range gamma ⊆ (range e)ᶜ ∩ ball c delta :=
    fun y hy => ⟨connectedComponentIn_subset _ _ (hgamma hy).1, (hgamma hy).2⟩
  have hgammaLocal : range gamma ⊆
      connectedComponentIn ((range e)ᶜ ∩ ball c delta) (gamma z₀) :=
    (isPreconnected_range gamma.continuous).subset_connectedComponentIn
      (mem_range_self z₀) hgammaBall
  obtain ⟨F, htrace, hFlocal⟩ := hlocal c (gamma z₀) gamma hgammaLocal
  refine ⟨F, htrace, ?_⟩
  have hlocalSide : connectedComponentIn ((range e)ᶜ ∩ ball c epsilon) (gamma z₀) ⊆
      connectedComponentIn (range e)ᶜ a :=
    (connectedComponentIn_mono (gamma z₀) inter_subset_left).trans
      (connectedComponentIn_eq (hgamma (mem_range_self z₀)).1).symm.subset
  intro y hy
  exact ⟨hlocalSide (hFlocal hy), (connectedComponentIn_subset _ _ (hFlocal hy)).2⟩

/-- The original one-dimensional ULC hypothesis produces the literal
two-dimensional ULC filling clause: every sufficiently small original
two-sphere map extends over the full closed three-ball, with strict image
diameter control and exact complete boundary equality. -/
theorem small_sphere_filling_of_original_circle_filling
    (e : C(↥(sphere (0 : EuclideanSpace ℝ (Fin 3)) 1), EuclideanSpace ℝ (Fin 3)))
    (he : IsEmbedding e)
    (hfill : BingCircleControl.SmallCircleFilling (range e)ᶜ) :
    ∀ epsilon : ℝ, 0 < epsilon →
      ∃ delta : ℝ, 0 < delta ∧ delta ≤ epsilon ∧
        ∀ gamma : C(↥(sphere (0 : EuclideanSpace ℝ (Fin 3)) 1), EuclideanSpace ℝ (Fin 3)),
          range gamma ⊆ (range e)ᶜ → Metric.diam (range gamma) < delta →
            ∃ F : C(↥(closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1), EuclideanSpace ℝ (Fin 3)),
              F.comp (ContinuousMap.inclusion sphere_subset_closedBall) = gamma ∧
              range F ⊆ (range e)ᶜ ∧ Metric.diam (range F) < epsilon := by
  classical
  letI : SimplyConnectedSpace ↥(sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    sphereTwoSimplyConnectedSpace
  let z₀ : ↥(sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) := Classical.choice inferInstance
  intro epsilon hepsilon
  obtain ⟨delta, hd, hde, hfillSphere⟩ :=
    exists_uniform_component_ball_sphere_filling e he hfill
      (by positivity : 0 < epsilon / 4)
  refine ⟨delta, hd, by linarith, ?_⟩
  intro gamma hgamma hdiam
  let a : EuclideanSpace ℝ (Fin 3) := gamma z₀
  have hgammaSide : range gamma ⊆ connectedComponentIn (range e)ᶜ a :=
    (isPreconnected_range gamma.continuous).subset_connectedComponentIn
      (mem_range_self z₀) hgamma
  have hgammaBall : range gamma ⊆ connectedComponentIn (range e)ᶜ a ∩ ball a delta := by
    intro y hy
    refine ⟨hgammaSide hy, ?_⟩
    exact (Metric.dist_le_diam_of_mem (isCompact_range gamma.continuous).isBounded
      hy (mem_range_self z₀)).trans_lt hdiam
  obtain ⟨F, htrace, hF⟩ := hfillSphere a a gamma hgammaBall
  refine ⟨F, htrace, (fun y hy => connectedComponentIn_subset _ _ (hF hy).1), ?_⟩
  have hbound : range F ⊆ closedBall a (epsilon / 4) :=
    fun y hy => ball_subset_closedBall (hF hy).2
  have hdiamF := Metric.diam_le_of_subset_closedBall
    (by positivity : 0 ≤ epsilon / 4) hbound
  linarith

end RauzyN4.BingOriginalSmallSphereFilling
