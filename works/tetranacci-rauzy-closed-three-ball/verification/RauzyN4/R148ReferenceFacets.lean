import RauzyN4.R148ReferenceZonotope
import Mathlib.Data.Finset.Max
import Mathlib.LinearAlgebra.Pi
import Mathlib.Topology.Order.DenselyOrdered

/-! The twelve oriented faces of the chosen balanced reference zonotope.

Membership, interior, and frontier are characterized by the actual extended
coordinate differences. The frontier is exactly the union of the images of
the twelve source-cube faces t_i = 1, t_j = 0 with i ≠ j. All those images are
compact and convex. This file makes no identification with the actual Rauzy
boundary or with the projected-coordinate model in the written proof. -/
noncomputable section
open Set Topology
namespace RauzyN4.R148Reference
set_option autoImplicit false
set_option maxHeartbeats 6000000

/-- Extend the three Euclidean coordinates by a final zero coordinate. -/
def extendedCoordinates : E →ₗ[ℝ] Coefficients where
  toFun x := Fin.snoc (fun i : Fin 3 => x i) 0
  map_add' x y := by
    funext i
    cases i using Fin.lastCases with
    | last => simp only [Fin.snoc_last, Pi.add_apply, zero_add]
    | cast i => simp only [Fin.snoc_castSucc, Pi.add_apply, PiLp.add_apply]
  map_smul' c x := by
    funext i
    cases i using Fin.lastCases with
    | last => simp only [Fin.snoc_last, Pi.smul_apply, smul_zero]
    | cast i => simp only [Fin.snoc_castSucc, Pi.smul_apply, PiLp.smul_apply, RingHom.id_apply]

def d (x : E) (i : Fin 4) : ℝ := extendedCoordinates x i

@[simp] theorem d_castSucc (x : E) (i : Fin 3) : d x i.castSucc = x i := by
  change (Fin.snoc (fun j : Fin 3 => x j) 0 : Coefficients) i.castSucc = x i
  simp only [Fin.snoc_castSucc]

@[simp] theorem d_last (x : E) : d x 3 = 0 := by
  change (Fin.snoc (fun j : Fin 3 => x j) 0 : Coefficients) (Fin.last 3) = 0
  simp only [Fin.snoc_last]

@[simp] theorem d_L (t : Coefficients) (i : Fin 4) : d (L t) i = t i - t 3 := by
  cases i using Fin.lastCases with
  | last =>
    change d (L t) 3 = t 3 - t 3
    simp only [d_last, sub_self]
  | cast i =>
    rw [d_castSucc, L_apply]

/-- Every oriented coordinate difference is a genuine linear functional. -/
def difference (i j : Fin 4) : E →ₗ[ℝ] ℝ :=
  ((LinearMap.proj i : Coefficients →ₗ[ℝ] ℝ) - LinearMap.proj j).comp
    extendedCoordinates

@[simp] theorem difference_apply (i j : Fin 4) (x : E) :
    difference i j x = d x i - d x j := rfl

theorem difference_L (i j : Fin 4) (t : Coefficients) :
    difference i j (L t) = t i - t j := by
  rw [difference_apply, d_L, d_L]
  ring

theorem difference_continuous (i j : Fin 4) : Continuous (difference i j) :=
  (difference i j).continuous_of_finiteDimensional

theorem difference_surjective (i j : Fin 4) (hij : i ≠ j) :
    Function.Surjective (difference i j) := by
  intro r
  refine ⟨L (Pi.single i r : Coefficients), ?_⟩
  rw [difference_L]
  simp [Pi.single_apply, hij, hij.symm]

theorem difference_isOpenMap (i j : Fin 4) (hij : i ≠ j) :
    IsOpenMap (difference i j) :=
  (difference i j).isOpenMap_of_finiteDimensional (difference_surjective i j hij)

/-- The source coefficients can be reconstructed by subtracting a smallest
extended coordinate. No polyhedral approximation of Z is used. -/
theorem mem_Z_iff_differences (x : E) :
    x ∈ Z ↔ ∀ i j : Fin 4, d x i - d x j ≤ 1 := by
  constructor
  · rintro ⟨t, ht, rfl⟩ i j
    have hi : t i ≤ 1 := ht.2 i
    have hj : 0 ≤ t j := ht.1 j
    rw [d_L, d_L]
    linarith
  · intro hx
    obtain ⟨j, _, hj⟩ := Finset.exists_min_image
      (Finset.univ : Finset (Fin 4)) (d x) Finset.univ_nonempty
    let t : Coefficients := fun i => d x i - d x j
    refine ⟨t, ?_, ?_⟩
    · exact ⟨fun i => sub_nonneg.mpr (hj i (Finset.mem_univ i)), fun i => hx i j⟩
    · apply (EuclideanSpace.equiv (Fin 3) ℝ).injective
      funext i
      change t i.castSucc - t 3 = x i
      simp only [t, d_castSucc, d_last]
      ring

theorem differences_lt_isOpen :
    IsOpen {x : E | ∀ i j : Fin 4, d x i - d x j < 1} := by
  have he : {x : E | ∀ i j : Fin 4, d x i - d x j < 1} =
      ⋂ i : Fin 4, ⋂ j : Fin 4, {x : E | difference i j x < 1} := by
    ext x
    simp only [mem_setOf_eq, mem_iInter, difference_apply]
  rw [he]
  apply isOpen_iInter_of_finite
  intro i
  apply isOpen_iInter_of_finite
  intro j
  exact isOpen_lt (difference_continuous i j) continuous_const

/-- Strict inequalities characterize the whole interior. For distinct
indices the associated linear functional is open, so an interior point
cannot attain its upper bound on Z. -/
theorem mem_interior_Z_iff_differences_lt (x : E) :
    x ∈ interior Z ↔ ∀ i j : Fin 4, d x i - d x j < 1 := by
  constructor
  · intro hx i j
    by_cases hij : i = j
    · subst j
      simp
    · have hsub : Z ⊆ (difference i j) ⁻¹' Iic (1 : ℝ) := by
        intro y hy
        exact (mem_Z_iff_differences y).mp hy i j
      have hpre := (interior_mono hsub) hx
      have hreal :=
        (difference_isOpenMap i j hij).interior_preimage_subset_preimage_interior hpre
      simpa only [mem_preimage, interior_Iic, mem_Iio, difference_apply] using hreal
  · intro hx
    have hsub : {y : E | ∀ i j : Fin 4, d y i - d y j < 1} ⊆ Z := by
      intro y hy
      exact (mem_Z_iff_differences y).mpr (fun i j => (hy i j).le)
    exact (interior_maximal hsub differences_lt_isOpen) hx

/-- A point of Z is on the frontier precisely when one nontrivial
coordinate difference saturates its upper bound. -/
theorem mem_frontier_Z_iff_saturated (x : E) :
    x ∈ frontier Z ↔
      x ∈ Z ∧ ∃ i j : Fin 4, i ≠ j ∧ d x i - d x j = 1 := by
  rw [Z_closed.frontier_eq]
  constructor
  · rintro ⟨hZ, hn⟩
    have hnot : ¬ ∀ i j : Fin 4, d x i - d x j < 1 := by
      exact fun h => hn ((mem_interior_Z_iff_differences_lt x).mpr h)
    push_neg at hnot
    obtain ⟨i, j, hij⟩ := hnot
    have he : d x i - d x j = 1 :=
      le_antisymm ((mem_Z_iff_differences x).mp hZ i j) hij
    have hne : i ≠ j := by
      intro h
      subst j
      simp at he
    exact ⟨hZ, i, j, hne, he⟩
  · rintro ⟨hZ, i, j, _, he⟩
    refine ⟨hZ, ?_⟩
    intro hi
    have hlt := (mem_interior_Z_iff_differences_lt x).mp hi i j
    rw [he] at hlt
    exact (lt_irrefl (1 : ℝ)) hlt

/-- The source-cube set obtained by fixing one coefficient to 1 and another
to 0. The oriented reference face is its image under L. -/
def facetCube (i j : Fin 4) : Set Coefficients :=
  {t | t ∈ cube ∧ t i = 1 ∧ t j = 0}

def facet (i j : Fin 4) : Set E := L '' facetCube i j

theorem facetCube_compact (i j : Fin 4) : IsCompact (facetCube i j) := by
  have hi : IsClosed {t : Coefficients | t i = 1} :=
    isClosed_eq (continuous_apply i) continuous_const
  have hj : IsClosed {t : Coefficients | t j = 0} :=
    isClosed_eq (continuous_apply j) continuous_const
  exact cube_compact.inter_right (hi.inter hj)

theorem facetCube_convex (i j : Fin 4) : Convex ℝ (facetCube i j) := by
  have hi : Convex ℝ {t : Coefficients | t i = 1} := by
    intro t ht u hu a b _ha _hb hab
    change a * t i + b * u i = 1
    change t i = 1 at ht
    change u i = 1 at hu
    rw [ht,hu]
    simpa only [mul_one] using hab
  have hj : Convex ℝ {t : Coefficients | t j = 0} := by
    intro t ht u hu a b _ha _hb _hab
    change a * t j + b * u j = 0
    change t j = 0 at ht
    change u j = 0 at hu
    rw [ht,hu]
    ring
  exact (convex_Icc (0 : Coefficients) 1).inter (hi.inter hj)

theorem facet_compact (i j : Fin 4) : IsCompact (facet i j) :=
  (facetCube_compact i j).image L_continuous

theorem facet_closed (i j : Fin 4) : IsClosed (facet i j) :=
  (facet_compact i j).isClosed

theorem facet_convex (i j : Fin 4) : Convex ℝ (facet i j) :=
  (facetCube_convex i j).linear_image L

/-- Equality at the upper bound forces both source coefficients to be
extreme in every cube representation of the point. -/
theorem mem_facet_iff (x : E) (i j : Fin 4) :
    x ∈ facet i j ↔ x ∈ Z ∧ d x i - d x j = 1 := by
  constructor
  · rintro ⟨t, ht, rfl⟩
    refine ⟨⟨t, ht.1, rfl⟩, ?_⟩
    rw [d_L, d_L, ht.2.1, ht.2.2]
    ring
  · rintro ⟨⟨t, ht, rfl⟩, he⟩
    have hd : t i - t j = 1 := by
      rw [d_L, d_L] at he
      linarith
    have hi : t i = 1 := by
      have hi' : t i ≤ 1 := ht.2 i
      have hj' : 0 ≤ t j := ht.1 j
      linarith
    have hj : t j = 0 := by linarith
    exact ⟨t, ⟨ht, hi, hj⟩, rfl⟩

theorem facet_nonempty (i j : Fin 4) (hij : i ≠ j) : (facet i j).Nonempty := by
  let t : Coefficients := fun k => if k = i then 1 else 0
  have ht : t ∈ cube := by
    constructor
    · intro k
      dsimp [t]
      split_ifs <;> norm_num
    · intro k
      dsimp [t]
      split_ifs <;> norm_num
  refine ⟨L t, t, ⟨ht, ?_, ?_⟩, rfl⟩
  · simp [t]
  · simp [t, hij.symm]

theorem facet_subset_frontier (i j : Fin 4) (hij : i ≠ j) :
    facet i j ⊆ frontier Z := by
  intro x hx
  obtain ⟨hZ, he⟩ := (mem_facet_iff x i j).mp hx
  exact (mem_frontier_Z_iff_saturated x).mpr ⟨hZ, i, j, hij, he⟩

/-- These are precisely the twelve directed pairs of distinct generators. -/
abbrev FacetIndex := {p : Fin 4 × Fin 4 // p.1 ≠ p.2}

theorem facetIndex_card : Fintype.card FacetIndex = 12 := by decide

def labelledFacet (a : FacetIndex) : Set E := facet a.val.1 a.val.2

theorem labelledFacet_compact (a : FacetIndex) : IsCompact (labelledFacet a) :=
  facet_compact a.val.1 a.val.2

theorem labelledFacet_convex (a : FacetIndex) : Convex ℝ (labelledFacet a) :=
  facet_convex a.val.1 a.val.2

theorem labelledFacet_nonempty (a : FacetIndex) : (labelledFacet a).Nonempty :=
  facet_nonempty a.val.1 a.val.2 a.property

/-- An equality of entire sets, with all twelve compact convex faces. -/
theorem frontier_eq_iUnion_facets : frontier Z = ⋃ a : FacetIndex, labelledFacet a := by
  ext x
  constructor
  · intro hx
    obtain ⟨hZ, i, j, hij, he⟩ := (mem_frontier_Z_iff_saturated x).mp hx
    refine mem_iUnion.mpr ⟨⟨(i, j), hij⟩, ?_⟩
    exact (mem_facet_iff x i j).mpr ⟨hZ, he⟩
  · intro hx
    obtain ⟨a, ha⟩ := mem_iUnion.mp hx
    obtain ⟨hZ, he⟩ := (mem_facet_iff x a.val.1 a.val.2).mp ha
    exact (mem_frontier_Z_iff_saturated x).mpr
      ⟨hZ, a.val.1, a.val.2, a.property, he⟩

theorem frontier_eq_iUnion_oriented_facets :
    frontier Z = ⋃ i : Fin 4, ⋃ j : Fin 4, ⋃ _h : i ≠ j, facet i j := by
  ext x
  simp only [mem_iUnion]
  constructor
  · intro hx
    obtain ⟨hZ, i, j, hij, he⟩ := (mem_frontier_Z_iff_saturated x).mp hx
    exact ⟨i, j, hij, (mem_facet_iff x i j).mpr ⟨hZ, he⟩⟩
  · rintro ⟨i, j, hij, hx⟩
    exact facet_subset_frontier i j hij hx

end RauzyN4.R148Reference
