import DifferentialGeometry.Topology.PiecewiseLinear.BallDensity
import DifferentialGeometry.Topology.PiecewiseLinear.SphericalDiskComplement
import DifferentialGeometry.Topology.PiecewiseLinear.PLCellOnBoundary

/-! A finite cover of a PL sphere by actual PL disks has the registered
lower-dimensional overlaps as its intrinsic face boundaries. The proof
pays density after deleting finite PL arcs; no rim identification is an input. -/
noncomputable section
open Set
open DifferentialGeometry.Topology.PiecewiseLinear

namespace RauzyN4.BingFiniteFaceBoundaryRecognition

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 3000000

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {ι κ : Type*} [Fintype ι]

theorem closure_complement_eq_other_faces
    {S : Set E} (D : ι → Set E) (hD : ∀ i, IsPLBall 2 (D i))
    (hcover : S = ⋃ i, D i) (edges : ι → Finset κ) (A : ι → κ → Set E)
    (hA : ∀ i a, a ∈ edges i → IsPLBall 1 (A i a))
    (hAD : ∀ i a, a ∈ edges i → A i a ⊆ D i)
    (hthin : ∀ i j, i ≠ j → D i ∩ D j ⊆ ⋃ a ∈ edges i, A i a) (i : ι) :
    closure (S \ D i) = ⋃ j ∈ {j | j ≠ i}, D j := by
  classical
  have hsub (j : ι) : D j ⊆ S := by
    rw [hcover]
    exact subset_iUnion D j
  have hc : IsClosed (⋃ j ∈ {j | j ≠ i}, D j) :=
    (Set.toFinite {j : ι | j ≠ i}).isClosed_biUnion fun j _ => (hD j).isPolyhedron.isClosed
  apply Subset.antisymm
  · apply closure_minimal _ hc
    rintro x ⟨hxS,hxi⟩
    obtain ⟨j,hxj⟩ := mem_iUnion.mp (hcover ▸ hxS)
    have hji : j ≠ i := by intro h; subst j; exact hxi hxj
    exact mem_iUnion₂.mpr ⟨j,hji,hxj⟩
  · intro x hx
    obtain ⟨j,hji,hxj⟩ := mem_iUnion₂.mp hx
    have hn : j ≠ i := hji
    have hdense : closure (D j \ D i) = D j :=
      (hD j).closure_sdiff_eq_of_inter_subset_iUnion (edges j) (A j) (fun _ => 1)
        (hA j) (hAD j) (fun _ _ => by norm_num) (hthin j i hn)
    exact closure_mono (sdiff_subset_sdiff_left (hsub j)) (hdense.symm ▸ hxj)

theorem image_boundary_eq_inter_other_faces
    {S : Set E} (hS : IsPLSphere 2 S) (D : ι → Set E)
    (hD : ∀ i, IsPLBall 2 (D i)) (hcover : S = ⋃ i, D i)
    (edges : ι → Finset κ) (A : ι → κ → Set E)
    (hA : ∀ i a, a ∈ edges i → IsPLBall 1 (A i a))
    (hAD : ∀ i a, a ∈ edges i → A i a ⊆ D i)
    (hthin : ∀ i j, i ≠ j → D i ∩ D j ⊆ ⋃ a ∈ edges i, A i a)
    (i : ι) {q : (Fin 3 → ℝ) → E}
    (hq : IsPLHomeomorphOn q (stdSimplex ℝ (Fin 3)) (D i)) :
    q '' stdSimplexBoundary 2 = D i ∩ ⋃ j ∈ {j | j ≠ i}, D j := by
  classical
  have hDS : D i ⊆ S := by rw [hcover]; exact subset_iUnion D i
  rw [← hS.inter_closure_sdiff_eq_image_stdSimplexBoundary hq hDS,
    closure_complement_eq_other_faces D hD hcover edges A hA hAD hthin i]

theorem exists_parameterization_with_exact_boundary
    {S : Set E} (hS : IsPLSphere 2 S) (D : ι → Set E)
    (hD : ∀ i, IsPLBall 2 (D i)) (hcover : S = ⋃ i, D i)
    (edges : ι → Finset κ) (A : ι → κ → Set E)
    (hA : ∀ i a, a ∈ edges i → IsPLBall 1 (A i a))
    (hAD : ∀ i a, a ∈ edges i → A i a ⊆ D i)
    (hthin : ∀ i j, i ≠ j → D i ∩ D j ⊆ ⋃ a ∈ edges i, A i a) (i : ι) :
    ∃ q : (Fin 3 → ℝ) → E, IsPLHomeomorphOn q (stdSimplex ℝ (Fin 3)) (D i) ∧
      q '' stdSimplexBoundary 2 = D i ∩ ⋃ j ∈ {j | j ≠ i}, D j := by
  classical
  obtain ⟨q,hq⟩ := hD i
  exact ⟨q,hq,image_boundary_eq_inter_other_faces hS D hD hcover edges A hA hAD hthin i hq⟩

theorem physical_isPLCellOn
    {S : Set (EuclideanSpace ℝ (Fin 3))} (hS : IsPLSphere 2 S)
    (D : ι → Set (EuclideanSpace ℝ (Fin 3)))
    (hD : ∀ i, IsPLBall 2 (D i)) (hcover : S = ⋃ i, D i)
    (edges : ι → Finset κ) (A : ι → κ → Set (EuclideanSpace ℝ (Fin 3)))
    (hA : ∀ i a, a ∈ edges i → IsPLBall 1 (A i a))
    (hAD : ∀ i a, a ∈ edges i → A i a ⊆ D i)
    (hthin : ∀ i j, i ≠ j → D i ∩ D j ⊆ ⋃ a ∈ edges i, A i a) (i : ι) :
    IsPLCellOn 2 (D i) (D i ∩ ⋃ j ∈ {j | j ≠ i}, D j) := by
  classical
  obtain ⟨q,hq,hbd⟩ := exists_parameterization_with_exact_boundary
    hS D hD hcover edges A hA hAD hthin i
  rw [← hbd]
  exact isPLCellOn_id_of_isPLBall hq

end RauzyN4.BingFiniteFaceBoundaryRecognition
