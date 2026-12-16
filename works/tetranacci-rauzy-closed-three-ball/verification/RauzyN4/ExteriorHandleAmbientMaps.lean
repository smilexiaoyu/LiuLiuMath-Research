import RauzyN4.ExteriorHandlePi1

/-! Candidate only: this source has not yet been compiled or accepted.

Consequences for the actual ambient inclusion after one exterior handle.
All topological maps are literal inclusions of the original subsets and retain
the same original basepoint. The algebraic helpers identify the remaining
kernel; they do not assume that the new ambient map is injective.
-/

noncomputable section

open Set
open scoped ContinuousMap
open DifferentialGeometry.Topology
open DifferentialGeometry.Topology.PiecewiseLinear

namespace RauzyN4.ExteriorHandleAmbientMaps

universe u v w

set_option autoImplicit false

section Algebra

variable {G : Type u} {H : Type v} {K : Type w}
  [Group G] [Group H] [Group K]

/-- Surjectivity of the original composite pays surjectivity of the second
map, without requiring injectivity or a chosen section of either map. -/
theorem surjective_second_of_surjective_comp
    (i : G →* H) (j : H →* K) (h : Function.Surjective (j.comp i)) :
    Function.Surjective j := by
  intro z
  obtain ⟨x, hx⟩ := h z
  exact ⟨i x, hx⟩

/-- Under an actual surjective first map, the new kernel is exactly the image
of the original composite kernel. -/
theorem ker_eq_map_ker_comp_of_surjective
    (i : G →* H) (j : H →* K) (hi : Function.Surjective i) :
    MonoidHom.ker j = (MonoidHom.ker (j.comp i)).map i := by
  ext y
  constructor
  · intro hy
    obtain ⟨x, rfl⟩ := hi y
    exact ⟨x, hy, rfl⟩
  · rintro ⟨x, hx, rfl⟩
    exact hx

/-- The second map is injective exactly when the first map has already killed
the entire original composite kernel. No injectivity premise is introduced. -/
theorem injective_iff_ker_comp_eq_of_surjective
    (i : G →* H) (j : H →* K) (hi : Function.Surjective i) :
    Function.Injective j ↔ MonoidHom.ker (j.comp i) = MonoidHom.ker i := by
  constructor
  · intro hj
    ext x
    constructor
    · intro hx
      apply MonoidHom.mem_ker.mpr
      exact hj ((MonoidHom.mem_ker.mp hx).trans (map_one j).symm)
    · intro hx
      change j (i x) = 1
      rw [MonoidHom.mem_ker.mp hx, map_one]
  · intro hker
    intro y z hyz
    obtain ⟨a, rfl⟩ := hi y
    obtain ⟨b, rfl⟩ := hi z
    have hab : i (a * b⁻¹) = 1 := by
      apply MonoidHom.mem_ker.mp
      rw [← hker]
      apply MonoidHom.mem_ker.mpr
      change j (i (a * b⁻¹)) = 1
      simp only [map_mul, map_inv, hyz, mul_inv_cancel]
    exact mul_inv_eq_one.mp (by simpa only [map_mul, map_inv] using hab)

end Algebra

section ActualSubsets

variable {Y : Type*} [TopologicalSpace Y] {N B U : Set Y}

/-- Enlargement inside U preserves generation of the original ambient
fundamental group at the same original basepoint. No handle-specific premise
is needed for this implication. -/
theorem surjective_ambient_inclusion_of_surjective_original
    (hNU : N ⊆ U) (hBU : B ⊆ U) (b : N)
    (horiginal : Function.Surjective (FundamentalGroup.map
      (⟨Set.inclusion hNU, continuous_inclusion _⟩ : C(N, U)) b)) :
    Function.Surjective (FundamentalGroup.map
      (⟨Set.inclusion (union_subset hNU hBU), continuous_inclusion _⟩ :
        C(↥(N ∪ B), U)) ⟨b, Or.inl b.property⟩) := by
  let i := FundamentalGroup.map
    (⟨Set.inclusion (subset_union_left : N ⊆ N ∪ B), continuous_inclusion _⟩ :
      C(N, ↥(N ∪ B))) b
  let j := FundamentalGroup.map
    (⟨Set.inclusion (union_subset hNU hBU), continuous_inclusion _⟩ :
      C(↥(N ∪ B), U)) ⟨b, Or.inl b.property⟩
  let original := FundamentalGroup.map
    (⟨Set.inclusion hNU, continuous_inclusion _⟩ : C(N, U)) b
  have hcomp : j.comp i = original :=
    ExteriorHandleCellAttachment.actual_inclusion_comp hNU hBU b
  change Function.Surjective j
  apply surjective_second_of_surjective_comp i j
  rw [hcomp]
  exact horiginal

end ActualSubsets

section ActualThickening

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  {N B W U : Set E} {f : (Fin 3 → ℝ) × ℝ → E}
  [PathConnectedSpace N]

/-- The kernel remaining after the actual thickening is exactly the image
of the original N -> U kernel under the actual N -> N union B map. -/
theorem ker_ambient_inclusion_eq_image_original_kernel
    (hf : IsPLHomeomorphOn f (stdSimplex ℝ (Fin 3) ×ˢ Icc (-1 : ℝ) 1) B)
    (hBN : B ∩ N = W)
    (hW : W = f '' (stdSimplexBoundary 2 ×ˢ Icc (-1 : ℝ) 1))
    (hN : IsClosed N) (hB : IsClosed B)
    (hNU : N ⊆ U) (hBU : B ⊆ U) (b : N) :
    MonoidHom.ker (FundamentalGroup.map
      (⟨Set.inclusion (union_subset hNU hBU), continuous_inclusion _⟩ :
        C(↥(N ∪ B), U)) ⟨b, Or.inl b.property⟩) =
      (MonoidHom.ker (FundamentalGroup.map
        (⟨Set.inclusion hNU, continuous_inclusion _⟩ : C(N, U)) b)).map
        (FundamentalGroup.map
          (⟨Set.inclusion (subset_union_left : N ⊆ N ∪ B), continuous_inclusion _⟩ :
            C(N, ↥(N ∪ B))) b) := by
  let i := FundamentalGroup.map
    (⟨Set.inclusion (subset_union_left : N ⊆ N ∪ B), continuous_inclusion _⟩ :
      C(N, ↥(N ∪ B))) b
  let j := FundamentalGroup.map
    (⟨Set.inclusion (union_subset hNU hBU), continuous_inclusion _⟩ :
      C(↥(N ∪ B), U)) ⟨b, Or.inl b.property⟩
  let original := FundamentalGroup.map
    (⟨Set.inclusion hNU, continuous_inclusion _⟩ : C(N, U)) b
  have hi : Function.Surjective i :=
    ExteriorHandlePi1.surjective_actual_thickening_inclusion hf hBN hW hN hB b
  have hcomp : j.comp i = original :=
    ExteriorHandleCellAttachment.actual_inclusion_comp hNU hBU b
  change MonoidHom.ker j = (MonoidHom.ker original).map i
  rw [← hcomp]
  exact ker_eq_map_ker_comp_of_surjective i j hi

/-- Every actual cap meridian killed by this handle already belonged to the
original N -> U kernel, since the whole handle stays inside U. -/
theorem cap_meridian_mem_original_kernel
    (hf : IsPLHomeomorphOn f (stdSimplex ℝ (Fin 3) ×ˢ Icc (-1 : ℝ) 1) B)
    (hBN : B ∩ N = W)
    (hW : W = f '' (stdSimplexBoundary 2 ×ˢ Icc (-1 : ℝ) 1))
    (hN : IsClosed N) (hB : IsClosed B)
    (hNU : N ⊆ U) (hBU : B ⊆ U)
    (b : N) (q : Path b (ExteriorHandlePi1.thickeningCapBoundaryLoop hf hBN hW hN 0)) :
    loopRepresentativeAlong q
      (⟨ExteriorHandlePi1.thickeningCapBoundaryLoop hf hBN hW hN, rfl⟩ :
        basedCircleLoop (ExteriorHandlePi1.thickeningCapBoundaryLoop hf hBN hW hN 0)) ∈
      MonoidHom.ker (FundamentalGroup.map
        (⟨Set.inclusion hNU, continuous_inclusion _⟩ : C(N, U)) b) := by
  let i := FundamentalGroup.map
    (⟨Set.inclusion (subset_union_left : N ⊆ N ∪ B), continuous_inclusion _⟩ :
      C(N, ↥(N ∪ B))) b
  let j := FundamentalGroup.map
    (⟨Set.inclusion (union_subset hNU hBU), continuous_inclusion _⟩ :
      C(↥(N ∪ B), U)) ⟨b, Or.inl b.property⟩
  let original := FundamentalGroup.map
    (⟨Set.inclusion hNU, continuous_inclusion _⟩ : C(N, U)) b
  let γ : FundamentalGroup N b := loopRepresentativeAlong q
    (⟨ExteriorHandlePi1.thickeningCapBoundaryLoop hf hBN hW hN, rfl⟩ :
      basedCircleLoop (ExteriorHandlePi1.thickeningCapBoundaryLoop hf hBN hW hN 0))
  have hcomp : j.comp i = original :=
    ExteriorHandleCellAttachment.actual_inclusion_comp hNU hBU b
  have hker : MonoidHom.ker i = Subgroup.normalClosure ({γ} : Set (FundamentalGroup N b)) :=
    ExteriorHandlePi1.ker_actual_thickening_inclusion_eq_normalClosure_meridian
      hf hBN hW hN hB b q
  have hγ : γ ∈ MonoidHom.ker i := by
    rw [hker]
    exact Subgroup.subset_normalClosure (Set.mem_singleton γ)
  change γ ∈ MonoidHom.ker original
  apply MonoidHom.mem_ker.mpr
  calc
    original γ = (j.comp i) γ := (DFunLike.congr_fun hcomp γ).symm
    _ = 1 := by
      change j (i γ) = 1
      rw [MonoidHom.mem_ker.mp hγ, map_one]

/-- One actual exterior handle makes the ambient inclusion injective exactly
when its actual meridian normally generates the ENTIRE original kernel.
This is an equivalence, not a claim that the right-hand condition holds. -/
theorem ambient_inclusion_injective_iff_original_kernel_eq_meridian
    (hf : IsPLHomeomorphOn f (stdSimplex ℝ (Fin 3) ×ˢ Icc (-1 : ℝ) 1) B)
    (hBN : B ∩ N = W)
    (hW : W = f '' (stdSimplexBoundary 2 ×ˢ Icc (-1 : ℝ) 1))
    (hN : IsClosed N) (hB : IsClosed B)
    (hNU : N ⊆ U) (hBU : B ⊆ U)
    (b : N) (q : Path b (ExteriorHandlePi1.thickeningCapBoundaryLoop hf hBN hW hN 0)) :
    Function.Injective (FundamentalGroup.map
      (⟨Set.inclusion (union_subset hNU hBU), continuous_inclusion _⟩ :
        C(↥(N ∪ B), U)) ⟨b, Or.inl b.property⟩) ↔
      MonoidHom.ker (FundamentalGroup.map
        (⟨Set.inclusion hNU, continuous_inclusion _⟩ : C(N, U)) b) =
        Subgroup.normalClosure
          ({loopRepresentativeAlong q
            (⟨ExteriorHandlePi1.thickeningCapBoundaryLoop hf hBN hW hN, rfl⟩ :
              basedCircleLoop (ExteriorHandlePi1.thickeningCapBoundaryLoop hf hBN hW hN 0))} :
            Set (FundamentalGroup N b)) := by
  let i := FundamentalGroup.map
    (⟨Set.inclusion (subset_union_left : N ⊆ N ∪ B), continuous_inclusion _⟩ :
      C(N, ↥(N ∪ B))) b
  let j := FundamentalGroup.map
    (⟨Set.inclusion (union_subset hNU hBU), continuous_inclusion _⟩ :
      C(↥(N ∪ B), U)) ⟨b, Or.inl b.property⟩
  let original := FundamentalGroup.map
    (⟨Set.inclusion hNU, continuous_inclusion _⟩ : C(N, U)) b
  have hi : Function.Surjective i :=
    ExteriorHandlePi1.surjective_actual_thickening_inclusion hf hBN hW hN hB b
  have hcomp : j.comp i = original :=
    ExteriorHandleCellAttachment.actual_inclusion_comp hNU hBU b
  have h := injective_iff_ker_comp_eq_of_surjective i j hi
  rw [hcomp, ExteriorHandlePi1.ker_actual_thickening_inclusion_eq_normalClosure_meridian
    hf hBN hW hN hB b q] at h
  exact h

end ActualThickening

end RauzyN4.ExteriorHandleAmbientMaps
