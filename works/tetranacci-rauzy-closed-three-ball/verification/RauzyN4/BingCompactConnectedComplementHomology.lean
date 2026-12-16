import DifferentialGeometry.External.CanonicalTopology.Topology.Homology.ManifoldFundamentalClass
import DifferentialGeometry.External.CanonicalTopology.Topology.Homology.SphereHomologyVanishing
import DifferentialGeometry.Topology.FundamentalGroup.Sphere
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Tactic

/-!
Independent research continuation, 2026-11-17. NOT NATIVE VERIFIED.

The complement of an arbitrary actual compact connected subset of the
standard three-sphere has zero integral second singular homology. This is
proved from the actual relative homology sequence and local top-homology
restriction theorems. No Alexander-duality certificate, complement homology
hypothesis, local flatness, or polyhedral structure on the compactum is used.

For a general compact simply connected smooth manifold, each local top class
has a unique absolute lift. Those lifts of a fixed relative class vary
locally constantly over the compactum: a zero local difference restricts to
zero on a real compact neighborhood. Connectedness makes the absolute lift
constant, and actual local-restriction detection then identifies the whole
relative class with that absolute class. The pair exact sequence finishes.
-/

noncomputable section
open Set Topology CategoryTheory
open DifferentialGeometry.Topology
open scoped ContinuousMap Manifold

namespace RauzyN4.BingCompactConnectedComplementHomology

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2400000

universe u

private def restrict
    {X : Type u} [TopologicalSpace X] (n : ℕ)
    {K L : Set X} (hLK : L ⊆ K) :
    integralRelativeHomology n Kᶜ →ₗ[ℤ] integralRelativeHomology n Lᶜ :=
  integralRelativeHomologyMap n (ContinuousMap.id X)
    (show Kᶜ ⊆ Lᶜ from compl_subset_compl.mpr hLK)

private theorem restrict_comp
    {X : Type u} [TopologicalSpace X] (n : ℕ)
    {K L M : Set X} (hLK : L ⊆ K) (hML : M ⊆ L)
    (a : integralRelativeHomology n Kᶜ) :
    restrict n hML (restrict n hLK a) = restrict n (hML.trans hLK) a :=
  (LinearMap.congr_fun (integralRelativeHomologyMap_comp n
    (ContinuousMap.id X) (ContinuousMap.id X)
    (show Kᶜ ⊆ Lᶜ from compl_subset_compl.mpr hLK)
    (show Lᶜ ⊆ Mᶜ from compl_subset_compl.mpr hML)) a).symm

private theorem restrict_absolute
    {X : Type u} [TopologicalSpace X] (n : ℕ)
    {K L : Set X} (hLK : L ⊆ K) (a : integralSingularHomology n X) :
    restrict n hLK (integralAbsoluteToRelative n Kᶜ a) =
      integralAbsoluteToRelative n Lᶜ a := by
  have h := LinearMap.congr_fun (integralAbsoluteToRelative_natural n
    (ContinuousMap.id X) (show Kᶜ ⊆ Lᶜ from compl_subset_compl.mpr hLK)) a
  simpa only [restrict, integralSingularHomologyMap_id, LinearMap.comp_apply,
    LinearMap.id_apply] using h.symm

/-- Every actual relative top-dimensional class supported on a compact
connected set is the restriction of one actual absolute class. The absolute
class is constructed from its local value, rather than supplied as a witness. -/
theorem surjective_absoluteToRelative_of_compact_connected
    {E X : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace X] [T2Space X]
    [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) 1 X]
    [CompactSpace X] [SimplyConnectedSpace X]
    (K : Set X) (hK : IsCompact K) (hKc : IsConnected K) :
    Function.Surjective (integralAbsoluteToRelative (Module.finrank ℝ E) Kᶜ) := by
  classical
  let n := Module.finrank ℝ E
  letI : LocallyCompactSpace X := ChartedSpace.locallyCompactSpace E X
  letI : PreconnectedSpace K := isPreconnected_iff_preconnectedSpace.mp hKc.isPreconnected
  have hpoint (x : X) : Function.Bijective (integralAbsoluteToRelative n ({x}ᶜ : Set X)) :=
    integralAbsoluteToRelative_bijective_of_simplyConnected (E := E) x
  intro a
  have hlift (x : K) : ∃ c : integralSingularHomology n X,
      integralAbsoluteToRelative n ({x.val}ᶜ : Set X) c =
        restrict n (singleton_subset_iff.mpr x.property) a :=
    (hpoint x).2 _
  choose c hc using hlift
  have hlocally : IsLocallyConstant c := by
    apply (IsLocallyConstant.iff_exists_open c).mpr
    intro x
    let b := a - integralAbsoluteToRelative n Kᶜ (c x)
    have hbx : restrict n (singleton_subset_iff.mpr x.property) b = 0 := by
      dsimp only [b]
      rw [map_sub, restrict_absolute, hc x, sub_self]
    obtain ⟨L, _hLc, hxL, _hLuniv, hbL⟩ :=
      exists_compact_neighborhood_relative_restriction_eq_zero
        n K univ x x.property isOpen_univ (mem_univ x) b hbx
    let O : Set K := Subtype.val ⁻¹' interior L
    refine ⟨O, isOpen_interior.preimage continuous_subtype_val, hxL, ?_⟩
    intro y hy
    have hyKL : y.val ∈ K ∩ L := ⟨y.property, interior_subset hy⟩
    have hby : restrict n (singleton_subset_iff.mpr y.property) b = 0 := by
      have hcomp := restrict_comp n (inter_subset_left : K ∩ L ⊆ K)
        (singleton_subset_iff.mpr hyKL) b
      have hbL' : restrict n (inter_subset_left : K ∩ L ⊆ K) b = 0 := hbL
      rw [hbL', map_zero] at hcomp
      exact hcomp.symm
    apply (hpoint y).1
    rw [hc y]
    apply sub_eq_zero.mp
    simpa only [b, map_sub, restrict_absolute] using hby
  obtain ⟨p, hp⟩ := hKc.nonempty
  let pK : K := ⟨p, hp⟩
  refine ⟨c pK, ?_⟩
  apply integralRelativeHomology_eq_of_local_restrictions (E := E) n le_rfl K hK
  intro x hx
  change restrict n (singleton_subset_iff.mpr hx)
      (integralAbsoluteToRelative n Kᶜ (c pK)) =
    restrict n (singleton_subset_iff.mpr hx) a
  rw [restrict_absolute, hlocally.apply_eq_of_preconnectedSpace pK ⟨x, hx⟩]
  exact hc ⟨x, hx⟩

/-- Pair exactness turns the constructed absolute lift of every relative
top class into actual complement homology vanishing. -/
theorem complement_homology_subsingleton_of_compact_connected
    {E X : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace X] [T2Space X]
    [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) 1 X]
    [CompactSpace X] [SimplyConnectedSpace X]
    (n : ℕ) (hdim : Module.finrank ℝ E = n + 1)
    (hambient : Subsingleton (integralSingularHomology n X))
    (K : Set X) (hK : IsCompact K) (hKc : IsConnected K) :
    Subsingleton (integralSingularHomology n ↥(Kᶜ)) := by
  have hsurj : Function.Surjective (integralAbsoluteToRelative (n + 1) Kᶜ) := by
    exact Eq.mp
      (congrArg (fun m : ℕ => Function.Surjective (integralAbsoluteToRelative m Kᶜ)) hdim)
      (surjective_absoluteToRelative_of_compact_connected (E := E) K hK hKc)
  have hzero (a : integralSingularHomology n ↥(Kᶜ)) : a = 0 := by
    obtain ⟨b, hb⟩ := (integralRelative_exact_subspace n Kᶜ a).mp (hambient.elim _ _)
    obtain ⟨c, hc⟩ := hsurj b
    have hbzero : integralRelativeConnecting n Kᶜ b = 0 :=
      (integralRelative_exact_relative n Kᶜ b).mpr ⟨c, hc⟩
    exact hb.symm.trans hbzero
  exact ⟨fun a b => (hzero a).trans (hzero b).symm⟩

/-- The actual complement of every compact connected subset of the
standard three-sphere has zero integral second singular homology. There
is no manifold, polyhedron, or local-connectivity requirement on K. -/
theorem sphere3_complement_second_homology_subsingleton
    (K : Set ↥(Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))
    (hK : IsCompact K) (hKc : IsConnected K) :
    Subsingleton (integralSingularHomology 2 ↥(Kᶜ)) := by
  letI : SimplyConnectedSpace
      ↥(Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) := sphereThreeSimplyConnectedSpace
  exact complement_homology_subsingleton_of_compact_connected
    (E := EuclideanSpace ℝ (Fin 3)) 2 (by simp)
    (integralSphereHomology_subsingleton 3 2 (EuclideanSpace ℝ (Fin 4))
      (by simp) (by decide) (by decide)) K hK hKc

end RauzyN4.BingCompactConnectedComplementHomology
