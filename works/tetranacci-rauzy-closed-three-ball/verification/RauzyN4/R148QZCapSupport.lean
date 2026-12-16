import RauzyN4.R148QZCapBoundary
import RauzyN4.R148QZHomologyDirectedUnion
import DifferentialGeometry.External.CanonicalTopology.Topology.Homology.TwoSetSmallChains

/-! Support and signed boundary calculations for the genuine coefficient cap.
The input chains are integral orientation chains, while every output chain
and its actual inclusion range use the specified coefficient module D. -/
noncomputable section
open CategoryTheory Set
open DifferentialGeometry.Topology
open RauzyN4.R148QZCapChains RauzyN4.R148QZCapBoundary
open RauzyN4.R148QZHomologyDirectedUnion
namespace RauzyN4.R148QZCapSupport
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option backward.isDefEq.respectTransparency false
variable {X : Type} [TopologicalSpace X]

theorem coefficientCapProduct_mem_range (D : ModuleCat.{0} ℤ)
    (k m : ℕ) (φ : coefficientCochain D k X) (A : Set X)
    {c : (integralSingularChains X).X (k + m)}
    (hc : c ∈ integralSingularChainsIn (k + m) A) :
    coefficientCapProduct D k m φ c ∈ coefficientChainRange D m A := by
  rw [integralSingularChainsIn_eq_range] at hc
  obtain ⟨b, rfl⟩ := hc
  exact ⟨coefficientCapProduct D k m
    (φ.comp ((integralSingularChainMap (singularSubspaceInclusion A)).f k).hom) b,
    LinearMap.congr_fun (coefficientCapProduct_natural D k m (singularSubspaceInclusion A) φ) b⟩

theorem coefficientCapProduct_eq_zero_of_pullback_eq_zero (D : ModuleCat.{0} ℤ)
    (k m : ℕ) (φ : coefficientCochain D k X) (A : Set X)
    (hφ : φ.comp ((integralSingularChainMap (singularSubspaceInclusion A)).f k).hom = 0)
    {c : (integralSingularChains X).X (k + m)}
    (hc : c ∈ integralSingularChainsIn (k + m) A) :
    coefficientCapProduct D k m φ c = 0 := by
  rw [integralSingularChainsIn_eq_range] at hc
  obtain ⟨b, rfl⟩ := hc
  have h := LinearMap.congr_fun
    (coefficientCapProduct_natural D k m (singularSubspaceInclusion A) φ) b
  simpa only [LinearMap.comp_apply, hφ, map_zero, LinearMap.zero_apply] using h.symm

/-- An integer chain small for A,B yields an actual D-chain in A whenever
the D-valued cochain vanishes on B. -/
theorem coefficientCapProduct_mem_range_of_small (D : ModuleCat.{0} ℤ)
    (k m : ℕ) (φ : coefficientCochain D k X) (A B : Set X)
    (hφ : φ.comp ((integralSingularChainMap (singularSubspaceInclusion B)).f k).hom = 0)
    {c : (integralSingularChains X).X (k + m)}
    (hc : c ∈ integralSingularSmallChains (k + m) (twoSetCover A B)) :
    coefficientCapProduct D k m φ c ∈ coefficientChainRange D m A := by
  rw [integralSingularTwoSetSmallChains_eq, Submodule.mem_sup] at hc
  obtain ⟨a, ha, b, hb, rfl⟩ := hc
  rw [map_add, coefficientCapProduct_eq_zero_of_pullback_eq_zero D k m φ B hφ hb, add_zero]
  exact coefficientCapProduct_mem_range D k m φ A ha

/-- The sign is derived from the frozen chain boundary law. -/
theorem coefficientCapProduct_coboundary_of_boundary_carrier (D : ModuleCat.{0} ℤ)
    (k m : ℕ) (φ : coefficientCochain D k X) (A : Set X)
    (hφ : φ.comp ((integralSingularChainMap (singularSubspaceInclusion A)).f k).hom = 0)
    (c : (integralSingularChains X).X (k + m + 1))
    (hc : (integralSingularChains X).d (k + m + 1) (k + m) c ∈
      integralSingularChainsIn (k + m) A) :
    coefficientCapProduct D (k + 1) m (coefficientCoboundary D k (k + 1) φ)
        (((integralSingularChains X).XIsoOfEq
          (show k + m + 1 = (k + 1) + m by omega)).hom c) =
      (-1 : ℤ) ^ (k + 1) • (coefficientChains D X).d (m + 1) m
        (coefficientCapProduct D k (m + 1) φ c) := by
  have h := LinearMap.congr_fun (coefficientCapProduct_boundary D k m φ) c
  simp only [LinearMap.comp_apply, LinearMap.add_apply] at h
  have heval := map_zsmul
    (LinearMap.applyₗ (R := ℤ) (M₂ := (coefficientChains D X).X m) c)
    ((-1 : ℤ) ^ k) (((coefficientChains D X).d (m + 1) m).hom.comp
      (coefficientCapProduct D k (m + 1) φ))
  change ((-1 : ℤ) ^ k • (((coefficientChains D X).d (m + 1) m).hom.comp
    (coefficientCapProduct D k (m + 1) φ))) c =
      (-1 : ℤ) ^ k • (coefficientChains D X).d (m + 1) m
        (coefficientCapProduct D k (m + 1) φ c) at heval
  rw [coefficientCapProduct_eq_zero_of_pullback_eq_zero D k m φ A hφ hc] at h
  have hp := h.trans (congrArg (fun z =>
    coefficientCapProduct D (k + 1) m (coefficientCoboundary D k (k + 1) φ)
      (((integralSingularChains X).XIsoOfEq
        (show k + m + 1 = (k + 1) + m by omega)).hom c) + z) heval)
  rw [pow_succ, mul_neg_one, neg_zsmul]
  exact eq_neg_of_add_eq_zero_left hp.symm

theorem coefficientCapProduct_boundary_eq_zero_of_boundary_carrier (D : ModuleCat.{0} ℤ)
    (k m : ℕ) (φ : coefficientCochain D k X) (A : Set X)
    (hφ : φ.comp ((integralSingularChainMap (singularSubspaceInclusion A)).f k).hom = 0)
    (hdφ : coefficientCoboundary D k (k + 1) φ = 0)
    (c : (integralSingularChains X).X (k + m + 1))
    (hc : (integralSingularChains X).d (k + m + 1) (k + m) c ∈
      integralSingularChainsIn (k + m) A) :
    (coefficientChains D X).d (m + 1) m (coefficientCapProduct D k (m + 1) φ c) = 0 := by
  have h := coefficientCapProduct_coboundary_of_boundary_carrier D k m φ A hφ c hc
  rw [hdφ, map_zero, LinearMap.zero_apply] at h
  rcases Nat.even_or_odd (k + 1) with hk | hk
  · simpa only [hk.neg_one_pow, one_zsmul] using h.symm
  · simpa only [hk.neg_one_pow, neg_one_zsmul, neg_eq_zero] using h.symm

theorem coefficientCap_sum_boundary_eq_zero (D : ModuleCat.{0} ℤ)
    (k m : ℕ) (φ ψ : coefficientCochain D k X) (A B : Set X)
    (hφ : φ.comp ((integralSingularChainMap (singularSubspaceInclusion A)).f k).hom = 0)
    (hψ : ψ.comp ((integralSingularChainMap (singularSubspaceInclusion B)).f k).hom = 0)
    (hd : coefficientCoboundary D k (k + 1) (φ + ψ) = 0)
    (c : (integralSingularChains X).X (k + m + 1))
    (hc : (integralSingularChains X).d (k + m + 1) (k + m) c ∈
      integralSingularChainsIn (k + m) (A ∩ B)) :
    (coefficientChains D X).d (m + 1) m (coefficientCapProduct D k (m + 1) φ c) +
      (coefficientChains D X).d (m + 1) m (coefficientCapProduct D k (m + 1) ψ c) = 0 := by
  have hφc := coefficientCapProduct_coboundary_of_boundary_carrier D k m φ A hφ c
    (integralSingularChainsIn_mono (k + m) inter_subset_left hc)
  have hψc := coefficientCapProduct_coboundary_of_boundary_carrier D k m ψ B hψ c
    (integralSingularChainsIn_mono (k + m) inter_subset_right hc)
  have hsum := congrArg (fun L : coefficientCochain D (k + 1) X =>
    coefficientCapProduct D (k + 1) m L
      (((integralSingularChains X).XIsoOfEq
        (show k + m + 1 = (k + 1) + m by omega)).hom c)) hd
  have hdadd : coefficientCoboundary D k (k + 1) (φ + ψ) =
      coefficientCoboundary D k (k + 1) φ + coefficientCoboundary D k (k + 1) ψ := by
    ext b
    rfl
  rw [hdadd, map_add, LinearMap.add_apply, map_zero, LinearMap.zero_apply,
    hφc, hψc] at hsum
  rcases Nat.even_or_odd (k + 1) with hk | hk
  · simpa only [hk.neg_one_pow, one_zsmul] using hsum
  · have hn := congrArg Neg.neg hsum
    simpa only [hk.neg_one_pow, neg_one_zsmul, neg_neg, neg_add_rev, neg_zero, add_comm] using hn

end RauzyN4.R148QZCapSupport
