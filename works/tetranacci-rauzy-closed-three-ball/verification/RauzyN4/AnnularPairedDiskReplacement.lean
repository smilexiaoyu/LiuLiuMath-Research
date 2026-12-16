import RauzyN4.AnnularEssentialLoop
import RauzyN4.AnnularInnermostDisk

/-!
An actual disk-bounding sheet of a paired closed branch produces the
other actual disk and a boundary-matching PL replacement map inside
the same annulus.  Non-nullity of the specified late image rules out
the essential/inessential mixed case.  The construction does not yet
claim that pasting or pushing the replacement has removed a branch.
-/
noncomputable section
open Set Topology Classical
open scoped ContinuousMap unitInterval
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear

namespace RauzyN4.AnnularPairedDiskReplacement

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2800000

local notation "Plane" => EuclideanSpace ℝ (Fin 2)

variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
  {X : Type*} [TopologicalSpace X]

/-- Both disks and the actual frontier-matching replacement map are
inside the original annulus.  Only the first source disk is supplied;
the second one is forced by the actual pairing and late non-nullity. -/
theorem exists_actual_paired_disk_replacement
    {A C₀ C₁ Q : Set Plane} {Γ : Set Y} {h : (Fin 3 → ℝ) × ℝ → Plane}
    (hh : IsPLHomeomorphOn h (stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1) A)
    (f : Plane → Y) (k : C(A, X))
    (hfactor : ∀ (x y : A), f (x : Plane) = f (y : Plane) → k x = k y)
    (hlate : ¬ (AnnularEssentialLoop.levelMap hh k 1).Nullhomotopic)
    (hC₁ : IsPLSphere 1 C₁)
    (hC₁inside : C₁ ⊆ interior A)
    (hC₁relative : C₁ ⊆ A \ (h '' (stdSimplexBoundary 2 ×ˢ {(0 : ℝ)}) ∪
      h '' (stdSimplexBoundary 2 ×ˢ {(1 : ℝ)})))
    (hf₀ : IsPLHomeomorphOn f C₀ Γ) (hf₁ : IsPLHomeomorphOn f C₁ Γ)
    (hQ : IsPLBall 2 Q) (hQA : Q ⊆ A) (hQfront : frontier Q = C₀) :
    ∃ (R : Set Plane) (G : Plane → Plane),
      IsPLBall 2 R ∧ R ⊆ interior A ∧ frontier R = C₁ ∧
      IsPLHomeomorphOn G R Q ∧ EqOn f (f ∘ G) (frontier R) := by
  have hC₀Q : C₀ ⊆ Q := hQfront.symm.subset.trans hQ.isPolyhedron.isClosed.frontier_subset
  have hC₀A : C₀ ⊆ A := hC₀Q.trans hQA
  have hC₁A : C₁ ⊆ A := hC₁inside.trans interior_subset
  let g : Plane → Plane := Function.invFunOn f C₀ ∘ f
  have hg : IsPLHomeomorphOn g C₁ C₀ := hf₁.trans hf₀.symm
  have hfg : ∀ x ∈ C₁, f (g x) = f x :=
    fun x hx => hf₀.bijOn.invOn_invFunOn.2 (hf₁.bijOn.mapsTo hx)
  let e : C₁ ≃ₜ C₀ := hg.homeomorph
  have he : ∀ x : C₁, k ⟨(e x : Plane), hC₀A (e x).property⟩ =
      k ⟨(x : Plane), (hC₁relative x.property).1⟩ := by
    intro x
    apply hfactor
    exact hfg x x.property
  obtain ⟨q, hq⟩ := hQ
  have hbound₀ : ∃ (D : Set Plane) (r : (Fin 3 → ℝ) → Plane),
      IsPLHomeomorphOn r (stdSimplex ℝ (Fin 3)) D ∧ D ⊆ A ∧
        r '' stdSimplexBoundary 2 = C₀ :=
    ⟨Q, q, hq, hQA, hq.image_stdSimplexBoundary.trans hQfront⟩
  obtain ⟨R, r, hr, hRA, hrb⟩ :=
    AnnularEssentialLoop.paired_circle_bounds_disk_of_one_bounds hh k hlate hC₁
      hC₀A hC₁relative e he hbound₀
  have hR : IsPLBall 2 R := ⟨r, hr⟩
  have hRfront : frontier R = C₁ := hr.image_stdSimplexBoundary.symm.trans hrb
  have hRinside : R ⊆ interior A := by
    intro x hx
    by_cases hxb : x ∈ frontier R
    · exact hC₁inside (hRfront.subset hxb)
    · exact interior_mono hRA ((mem_interior_iff_notMem_frontier hx).mpr hxb)
  have hgfront : IsPLHomeomorphOn g (frontier R) (frontier Q) := by
    rw [hRfront, hQfront]
    exact hg
  obtain ⟨G, hG, hGg⟩ := exists_isPLHomeomorphOn_of_frontier hR ⟨q, hq⟩ hgfront
  refine ⟨R, G, hR, hRinside, hRfront, hG, ?_⟩
  intro x hx
  change f x = f (G x)
  exact (hfg x (hRfront.subset hx)).symm.trans (congrArg f (hGg hx).symm)

end RauzyN4.AnnularPairedDiskReplacement
